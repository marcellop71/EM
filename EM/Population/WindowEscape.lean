import EM.Population.MultiplierPowers
import EM.Population.PredecessorSieve
import EM.Population.QuadraticWindows

/-!
# Many earlier windows outside a power kernel at the prime selected now

Within any family of stages, group selected primes in [16^k,16^(k+1)).
Except for a set of finite reciprocal sum, every proper power kernel
modulo the selected prime misses more than 8^k earlier multipliers
of the same family and size block. We can further restrict these to
the last 8^k (k+1)^2 choices below the top of the block. Applied to
repeated least factors, this forces many earlier windows with a return
modulo r and a non-power modulo the selected prime.
-/

open Finset Mullin EuclidClasses MultiplierPowers PredecessorSieve
open QuadraticWindows (window window_spec)
open scoped Classical

noncomputable section
namespace WindowEscape

theorem many_triples {m n : ℕ} (hm : 4 ≤ m) (hn : m ≤ n + m/32) :
    (2+1)*m.choose 3 ≤ 2*2*n.choose 3 := by
  have hh (t : ℕ) : (t-2)*((t-1)*t) = 6*t.choose 3 := by
    simpa [Nat.descFactorial_succ,Nat.factorial] using
      Nat.descFactorial_eq_factorial_mul_choose t 3
  have he : 15^3*((m-2)*((m-1)*m)) ≤ 16^3*((n-2)*((n-1)*n)) := by
    calc
      _ = (15*(m-2))*((15*(m-1))*(15*m)) := by ring
      _ ≤ (16*(n-2))*((16*(n-1))*(16*n)) :=
        Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (by omega))
      _ = _ := by ring
  rw [hh,hh] at he
  omega

/-- Block of the prime chosen at i, irrespective of how long it took. -/
def block (i : ℕ) : ℕ := Nat.log 16 (seq (i+1))

/-- Each exponent must fail at many earlier stages within the family.
The same numerical cutoff is used for all the exponents. -/
def escapes (P : ℕ → Prop) (i : ℕ) : Prop :=
  ∀ d : ℕ, 0 < d → d < seq (i+1)-1 → ∃ T : Finset ℕ, 8^(block i) < T.card ∧
    ∀ j ∈ T, j < i ∧ P j ∧ block j = block i ∧
      (seq (j+1) : ZMod (seq (i+1)))^d ≠ 1

private theorem exponent (P : ℕ → Prop) :
    ∃ d : ℕ → ℕ, ∀ i, ¬escapes P i →
      (0 < d (seq (i+1)) ∧ d (seq (i+1)) < seq (i+1)-1) ∧
      ∀ T : Finset ℕ, (∀ j ∈ T, j < i ∧ P j ∧ block j = block i ∧
        (seq (j+1) : ZMod (seq (i+1)))^(d (seq (i+1))) ≠ 1) → T.card ≤ 8^(block i) := by
  have he (p : ℕ) : ∃ e : ℕ, ∀ i, seq (i+1) = p → ¬escapes P i →
      (0 < e ∧ e < seq (i+1)-1) ∧
      ∀ T : Finset ℕ, (∀ j ∈ T, j < i ∧ P j ∧ block j = block i ∧
        (seq (j+1) : ZMod (seq (i+1)))^e ≠ 1) → T.card ≤ 8^(block i) := by
    by_cases h : ∃ i, seq (i+1) = p ∧ ¬escapes P i
    · obtain ⟨i,rfl,hi⟩ := h
      unfold escapes at hi
      push Not at hi
      obtain ⟨e,he,he',hh⟩ := hi
      refine ⟨e,fun j hj _ => ?_⟩
      obtain rfl : j = i := Nat.succ.inj (seq_injective _ _ hj)
      refine ⟨⟨he,he'⟩,fun T hT => le_of_not_gt fun hlt => ?_⟩
      obtain ⟨x,hx,hx'⟩ := hh T hlt
      obtain ⟨ha,hb,hc,hd⟩ := hT x hx
      exact hd (hx' ha hb hc)
    exact ⟨0,fun i hi hn => False.elim (h ⟨i,hi,hn⟩)⟩
  choose d hd using he
  exact ⟨d,fun i => hd _ _ rfl⟩

/-- No bound on the indices in S. The exceptional set allows the failing
exponent and the earlier exceptions to vary freely with the endpoint. -/
theorem count (P : ℕ → Prop) (k : ℕ) (S : Finset ℕ)
    (hs : ∀ i ∈ S, P i ∧ ¬escapes P i ∧ block i = k) :
    S.card ≤ 64 * 8^k := by
  by_contra! h
  obtain ⟨d,hd⟩ := exponent P
  let m := 32*8^k
  have h8 : 0 < 8^k := by positivity
  have hm : 4 ≤ m := by unfold m; omega
  have hsize : 2*m ≤ S.card := by unfold m; omega
  have hb (i : ℕ) (hi : i ∈ S) : seq (i+1) < 16^(k+1) := by
    rw [← (hs i hi).2.2]
    exact Nat.lt_pow_succ_log_self (by decide : 1 < 16) _
  have hu : m^4 ≤ 48 * 2^2 * (16^(k+1))^3 := by
    apply dense_count .earlier d S hm (fun i hi =>
      ⟨(hd i (hs i hi).2.1).1,hb i hi⟩) hsize
    intro i hi T hT hcard hrel
    let U := T.filter fun j => (seq (j+1) : ZMod (seq (i+1)))^(d (seq (i+1))) = 1
    have hU : U ⊆ T := filter_subset _ _
    have hex : (T \ U).card ≤ 8^(block i) := by
      apply (hd i (hs i hi).2.1).2
      intro j hj
      obtain ⟨hj,hn⟩ := mem_sdiff.mp hj
      have hh := hs j (hT hj)
      exact ⟨hrel j hj,hh.1,hh.2.2.trans (hs i hi).2.2.symm,
        fun he => hn (mem_filter.mpr ⟨hj,he⟩)⟩
    rw [(hs i hi).2.2,card_sdiff_of_subset hU,hcard] at hex
    exact ⟨U,hU,many_triples hm (by unfold m at *; omega),fun _ hj => (mem_filter.mp hj).2⟩
  unfold m at hu
  rw [mul_pow,← pow_mul,Nat.mul_comm k 4,pow_mul,pow_succ 16 k,mul_pow,
    ← pow_mul 16 k 3,Nat.mul_comm k 3,pow_mul] at hu
  have : 0 < 4096^k := by positivity
  norm_num at hu
  omega

/-- A divergent family stays divergent under deletion of these stages. -/
theorem exceptions (P : ℕ → Prop) :
    Summable (fun i => if P i ∧ ¬escapes P i then (1:ℝ)/seq (i+1) else 0) := by
  apply summable_of_blocks
  intro k S hs
  rw [pow_succ]
  refine (count P k S ?_).trans (by ring_nf; exact le_rfl)
  intro i hi
  obtain ⟨⟨hp,hn⟩,hl,hu⟩ := hs i hi
  exact ⟨hp,hn,Nat.log_eq_of_pow_le_of_lt_pow hl hu⟩

/-- Count only stages with a multiplier below the top of the block.
They include every earlier hit of a prime in the block. -/
def slots (k i : ℕ) := (range i).filter fun j => seq (j+1) < 16^(k+1)

def width (k : ℕ) := 8^k * (k+1)^2

def group (k i : ℕ) := (slots k i).card / width k

def near (i h : ℕ) : Prop :=
  (slots (block i) i).card < (slots (block i) h).card + width (block i)

theorem slots_mono {i j : ℕ} (h : i ≤ j) (k : ℕ) : slots k i ⊆ slots k j :=
  filter_subset_filter _ (range_mono h)

theorem near_of_group {i j h : ℕ}
    (hg : group (block i) j = group (block i) i) (hj : j ≤ h) : near i h := by
  let k := block i
  have hw : 0 < width k := by unfold width; positivity
  have hu := Nat.lt_mul_div_succ (slots k i).card hw
  rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm (width k),← show group k i = (slots k i).card / width k from rfl,
    ← show group k j = group k i from hg] at hu
  exact hu.trans_le (Nat.add_le_add_right ((Nat.div_mul_le_self _ _).trans
    (card_le_card (slots_mono hj k))) _)

private theorem slots_bound (k i : ℕ) : (slots k i).card ≤ 16^(k+1) := by
  rw [← card_range (16^(k+1))]
  exact card_le_card_of_injOn (fun j => seq (j+1))
    (fun j hj => mem_range.mpr (mem_filter.mp hj).2)
    (fun _ _ _ _ h => Nat.succ.inj (seq_injective _ _ h))

/-- Keep only earlier witnesses in the same interval of slot counts. -/
def localTest (P : ℕ → Prop) (i : ℕ) : Prop :=
  escapes (fun j => P j ∧ group (block i) j = group (block i) i) i

section
variable (P : ℕ → Prop) (K : ℕ)
  (hc : ∀ k g : ℕ, ∀ S : Finset ℕ,
    (∀ i ∈ S, P i ∧ block i = k ∧ group k i = g) → S.card ≤ K * 8^k)
include hc

private theorem local_count (k : ℕ) (S : Finset ℕ)
    (hs : ∀ i ∈ S, P i ∧ block i = k) :
    S.card ≤ (16^(k+1) / width k + 1) * (K * 8^k) := by
  let B := range (16^(k+1) / width k + 1)
  have ht : Set.MapsTo (group k) (↑S) (↑B) := fun i _ =>
    mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (slots_bound k i)))
  rw [card_eq_sum_card_fiberwise ht]
  refine le_trans (sum_le_sum (g := fun _ => K * 8^k) ?_) (by simp [B])
  intro g _
  apply hc k g
  intro i hi
  obtain ⟨hi,hg⟩ := mem_filter.mp hi
  exact ⟨(hs i hi).1,(hs i hi).2,hg⟩

private def cost (K k : ℕ) : ℝ := (K:ℝ)*16 * (1 / ((k+1 : ℕ):ℝ)^2) + K * (1/2:ℝ)^k

private theorem local_weight (k : ℕ) (S : Finset ℕ)
    (hs : ∀ i ∈ S, P i ∧ block i = k) :
    ∑ i ∈ S, (1:ℝ)/seq (i+1) ≤ cost K k := by
  let n := 16^(k+1) / width k
  have hn : (n:ℝ) * (8^k * ((k+1 : ℕ):ℝ)^2) ≤ 16^k * 16 := by
    exact_mod_cast (show n * (8^k * (k+1)^2) ≤ 16^k*16 by
      rw [← pow_succ]
      exact Nat.div_mul_le_self _ _)
  have hc : (S.card:ℝ) ≤ ((n:ℝ)+1)*((K:ℝ)*8^k) := by exact_mod_cast local_count P K hc k S hs
  calc
    _ ≤ ∑ _i ∈ S, (1:ℝ)/16^k := by
      apply sum_le_sum
      intro i hi
      have hl := Nat.pow_log_le_self 16 (seq_nat_prime (i+1)).ne_zero
      rw [← (hs i hi).2]
      gcongr
      exact_mod_cast hl
    _ = S.card * ((1:ℝ)/16^k) := by simp
    _ ≤ ((n:ℝ)+1)*((K:ℝ)*8^k)*(1/16^k) := by gcongr
    _ ≤ cost K k := by
      unfold cost
      rw [show (1/2:ℝ) = 8/16 by norm_num,div_pow]
      field_simp
      linarith [mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg (α := ℝ) K)]

/-- A bound of K times 8^k per common block and slot group
suffices for a convergent reciprocal sum. -/
theorem summable_of_groups [DecidablePred P] :
    Summable (fun i => if P i then (1:ℝ)/seq (i+1) else 0) := by
  have hh : Summable (cost K) :=
    (((summable_nat_add_iff (f := fun n => 1/(n:ℝ)^2) 1).mpr
      (Real.summable_one_div_nat_pow.mpr (by decide))).mul_left ((K:ℝ)*16)).add
      ((summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_left (K:ℝ))
  apply summable_of_sum_le (c := ∑' k, cost K k)
  · intro i
    simp only [Pi.zero_apply]
    split <;> positivity
  intro S
  rw [← sum_filter]
  let T := S.filter fun i => P i
  have hm (i : ℕ) (hi : i ∈ T) : block i ∈ T.image block := mem_image_of_mem _ hi
  rw [← sum_fiberwise_of_maps_to hm]
  refine (sum_le_sum ?_).trans (hh.sum_le_tsum (T.image block) (fun _ _ => by
    unfold cost; positivity))
  intro k _
  apply local_weight P K hc
  intro i hi
  obtain ⟨hi,hk⟩ := mem_filter.mp hi
  exact ⟨(mem_filter.mp hi).2,hk⟩

end

/-- Even within the last 8^k (k+1)^2 slots, failures have a convergent
reciprocal sum. There is no bound on intervening larger multipliers. -/
theorem local_exceptions (P : ℕ → Prop) :
    Summable (fun i => if P i ∧ ¬localTest P i then (1:ℝ)/seq (i+1) else 0) := by
  apply summable_of_groups _ 64
  intro k g S hs
  apply count (fun j => P j ∧ group k j = g)
  intro i hi
  obtain ⟨⟨hp,hn⟩,hk,hg⟩ := hs i hi
  unfold localTest at hn
  rw [hk,hg] at hn
  exact ⟨⟨hp,hg⟩,hn,hk⟩

/-- Product of the actual multipliers on [j,i). -/
def segment (j i : ℕ) := window j (i-j)

theorem product {j i : ℕ} (hj : j ≤ i) : prod j * segment j i = prod i := by
  rw [segment,window_spec,Nat.add_sub_of_le hj]

theorem split {j i : ℕ} (hj : j < i) :
    segment j i = seq (j+1) * segment (j+1) i := by
  apply Nat.mul_left_cancel (show 0 < prod j by have := prod_ge_two j; omega)
  rw [product hj.le,← mul_assoc,← prod_succ,product hj]

private theorem at_selection (i : ℕ) : (prod i : ZMod (seq (i+1))) = -1 := by
  have he := (ZMod.natCast_eq_zero_iff _ _).mpr (QuadraticStep.seq_succ_dvd_euclid i)
  rwa [Nat.cast_add,Nat.cast_one,← eq_neg_iff_add_eq_zero] at he

theorem unit {j i : ℕ} (hj : j ≤ i) : (segment j i : ZMod (seq (i+1))) ≠ 0 := by
  let : Fact (seq (i+1)).Prime := ⟨seq_nat_prime _⟩
  have he := at_selection i
  rw [← product hj,Nat.cast_mul] at he
  intro hz
  rw [hz,mul_zero] at he
  exact one_ne_zero (neg_eq_zero.mp he.symm)

/-- The selected prime hits the earlier candidate exactly at a return. -/
theorem hit_iff {j i : ℕ} (hj : j ≤ i) :
    seq (i+1) ∣ prod j + 1 ↔ segment j i ≡ 1 [MOD seq (i+1)] := by
  let : Fact (seq (i+1)).Prime := ⟨seq_nat_prime _⟩
  have he := at_selection i
  rw [← product hj,Nat.cast_mul] at he
  rw [← ZMod.natCast_eq_zero_iff,Nat.cast_add,Nat.cast_one,← eq_neg_iff_add_eq_zero,
    ← ZMod.natCast_eq_natCast_iff,Nat.cast_one]
  constructor
  · intro h
    rw [h,neg_one_mul,neg_inj] at he
    exact he
  intro h
  rwa [h,mul_one] at he

theorem smaller {j i : ℕ} (hj : j < i) (h : segment j i ≡ 1 [MOD seq (i+1)]) :
    seq (j+1) < seq (i+1) := by
  refine lt_of_le_of_ne (guardian_min_candidate_factor
    (Nat.mem_primeFactors.mpr ⟨seq_nat_prime _,(hit_iff hj.le).mpr h,by omega⟩)) ?_
  exact fun he => hj.ne (Nat.succ.inj (seq_injective _ _ he))

/-- Every intervening hit is in a slot by greedy minimality. At a near
start there are strictly fewer than width k such slots below p. -/
theorem opportunities {i h : ℕ} (hh : h ≤ i) (hn : near i h) :
    let U := (Ico h i).filter fun t => seq (t+1) < seq (i+1)
    ((Ico h i).filter fun t => segment t i ≡ 1 [MOD seq (i+1)]) ⊆ U ∧
      U.card < width (block i) := by
  intro U
  constructor
  · intro j hj
    obtain ⟨hj,he⟩ := mem_filter.mp hj
    exact mem_filter.mpr ⟨hj,smaller (mem_Ico.mp hj).2 he⟩
  have sub : U ⊆ slots (block i) i \ slots (block i) h := by
    intro j hj
    obtain ⟨hj,he⟩ := mem_filter.mp hj
    obtain ⟨ha,hb⟩ := mem_Ico.mp hj
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_range.mpr hb,
      he.trans (Nat.lt_pow_succ_log_self (by decide : 1 < 16) _)⟩,
      fun hm => ha.not_gt (mem_range.mp (mem_filter.mp hm).1)⟩
  apply lt_of_le_of_lt (card_le_card sub)
  rw [card_sdiff_of_subset (slots_mono hh _)]
  have hw : 0 < width (block i) := by unfold width; positivity
  unfold near at hn
  omega

theorem fixed {b r j i : ℕ} (hj : j ≤ i)
    (hj' : (b*prod j+1).minFac = r) (hi : (b*prod i+1).minFac = r) :
    segment j i ≡ 1 [MOD r] := by
  have at_factor (n : ℕ) (h : (b*prod n+1).minFac = r) : (↑(b*prod n) : ZMod r) = -1 := by
    have hd : r ∣ b*prod n+1 := h ▸ Nat.minFac_dvd _
    rwa [← ZMod.natCast_eq_zero_iff,Nat.cast_add,Nat.cast_one,← eq_neg_iff_add_eq_zero] at hd
  have he := at_factor i hi
  rw [← product hj,← mul_assoc,Nat.cast_mul,at_factor j hj',neg_one_mul,neg_inj] at he
  rwa [← ZMod.natCast_eq_natCast_iff,Nat.cast_one]

/-- At least one of the two consecutive starts has a nontrivial d-th
power whenever their quotient does. -/
theorem separate {i j d : ℕ} (hj : j < i)
    (hne : (seq (j+1) : ZMod (seq (i+1)))^d ≠ 1) :
    (segment j i : ZMod (seq (i+1)))^d ≠ 1 ∨
    (segment (j+1) i : ZMod (seq (i+1)))^d ≠ 1 := by
  by_contra! hh
  have he := hh.1
  rw [split hj,Nat.cast_mul,mul_pow,hh.2,mul_one] at he
  exact hne he

/-- An earlier visit to the same least factor, with a window returning
to 1 modulo r but outside the r-th powers at the selected prime. -/
def returnAt (b r i h : ℕ) : Prop :=
  (b*prod h+1).minFac = r ∧ segment h i ≡ 1 [MOD r] ∧
  ¬seq (i+1) ∣ prod h+1 ∧
  ∀ x : ZMod (seq (i+1)), (segment h i : ZMod (seq (i+1))) ≠ x^r

def witness (b r i h : ℕ) : Prop := near i h ∧ returnAt b r i h

def starts (b r i : ℕ) : Finset ℕ := (range i).filter (witness b r i)

theorem return_of_power {b r i h : ℕ} (hi : repeatAt b r i) (hh : h ≤ i)
    (hf : (b*prod h+1).minFac = r) (hd : r ∣ seq (i+1)-1)
    (hn : (segment h i : ZMod (seq (i+1)))^((seq (i+1)-1)/r) ≠ 1) :
    h < i ∧ returnAt b r i h := by
  let : Fact (seq (i+1)).Prime := ⟨seq_nat_prime _⟩
  have he : ¬ seq (i+1) ∣ prod h+1 := by
    intro ht
    have hx := (hit_iff hh).mp ht
    rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_one] at hx
    exact hn (by rw [hx,one_pow])
  have hl : h < i := lt_of_le_of_ne hh (by
    rintro rfl
    exact he (QuadraticStep.seq_succ_dvd_euclid _))
  refine ⟨hl,hf,fixed hh hf hi.1,he,fun x hx => ?_⟩
  have hpos : 0 < seq (i+1)-1 := Nat.sub_pos_of_lt (seq_nat_prime _).one_lt
  have hx0 : x ≠ 0 := fun h0 => unit hh (hx.trans (by
    rw [h0,zero_pow (by rintro rfl; simp [hpos.ne'] at hd)]))
  apply hn
  rw [hx,← pow_mul,Nat.mul_div_cancel' hd,ZMod.pow_card_sub_one_eq_one hx0]

/-- Within any subfamily of repeats, more than 8^k earlier choices in
the block give such a start at j or j+1. -/
theorem pairs {P : ℕ → Prop} {b r i : ℕ} (hr : r.Prime) (hi : repeatAt b r i)
    (hp : ∀ j, P j → repeatAt b r j) (he : localTest P i) :
    ∃ T : Finset ℕ, 8^(block i) < T.card ∧
      ∀ j ∈ T, j < i ∧ P j ∧ block j = block i ∧
        (j ∈ starts b r i ∨ j+1 ∈ starts b r i) := by
  have hv := (seq_nat_prime (i+1)).one_lt
  have hd := (Nat.modEq_iff_dvd' hv.le).mp (failure_of_repeat hr hi).1.symm
  have hu : 0 < seq (i+1)-1 := by omega
  obtain ⟨T,ht,hT⟩ := he _ (Nat.div_pos (Nat.le_of_dvd hu hd) hr.pos)
    (Nat.div_lt_self hu hr.one_lt)
  refine ⟨T,ht,fun j hj => ?_⟩
  obtain ⟨hl,⟨hj',hg⟩,hk,hn⟩ := hT j hj
  refine ⟨hl,hj',hk,?_⟩
  rcases separate hl hn with h|h
  · have hx := return_of_power hi hl.le (hp j hj').1 hd h
    exact Or.inl (mem_filter.mpr ⟨mem_range.mpr hx.1,near_of_group hg le_rfl,hx.2⟩)
  · have hx := return_of_power hi hl (hp j hj').2 hd h
    exact Or.inr (mem_filter.mpr ⟨mem_range.mpr hx.1,near_of_group hg (Nat.le_succ j),hx.2⟩)

/-- The starts are counted without multiplicity. -/
theorem many {P : ℕ → Prop} {b r i : ℕ} (hr : r.Prime) (hi : repeatAt b r i)
    (hp : ∀ j, P j → repeatAt b r j) (he : localTest P i) :
    8^(block i) < 2*(starts b r i).card := by
  obtain ⟨T,ht,hT⟩ := pairs hr hi hp he
  let A := starts b r i
  have sub : T ⊆ A ∪ A.image Nat.pred := by
    intro j hj
    rcases (hT j hj).2.2.2 with h|h
    · exact mem_union_left _ h
    · exact mem_union_right _ (mem_image.mpr ⟨j+1,h,rfl⟩)
  refine ht.trans_le ((card_le_card sub).trans ((card_union_le _ _).trans ?_))
  rw [two_mul]
  exact Nat.add_le_add_left card_image_le _

/-- A stronger time cutoff than the elementary square cutoff follows
from the number of earlier starts. -/
theorem size {b r i : ℕ} (hm : 8^(block i) < 2*(starts b r i).card) :
    seq (i+1)^3 < (16*i)^4 := by
  have hc : (starts b r i).card ≤ i := (card_filter_le _ _).trans (card_range _).le
  have hx : seq (i+1) < 16^(block i + 1) := Nat.lt_pow_succ_log_self (by decide) _
  calc
    _ < (16^(block i + 1))^3 := Nat.pow_lt_pow_left hx (by decide)
    _ = (8 * 8^(block i))^4 := by
      rw [pow_succ 16 (block i), mul_pow, mul_pow, ← pow_mul 16 _ 3, Nat.mul_comm _ 3, pow_mul,
        ← pow_mul 8 _ 4, Nat.mul_comm _ 4, pow_mul]
      ring
    _ ≤ _ := Nat.pow_le_pow_left (by omega) _

/-- Count by prime, with the original stage as witness. -/
def byPrime (P : ℕ → Prop) (p : ℕ) : Prop := ∃ i, seq (i+1) = p ∧ P i

theorem transfer (P : ℕ → Prop)
    (hs : Summable (fun i => if P i then (1:ℝ)/seq (i+1) else 0)) :
    Summable (fun p => if byPrime P p then (1:ℝ)/p else 0) := by
  have hin : Function.Injective (fun i => seq (i+1)) :=
    fun _ _ he => Nat.succ.inj (seq_injective _ _ he)
  rw [← hin.summable_iff (fun p hp => ite_eq_right
    (show ¬byPrime P p from fun ⟨i,hi,_⟩ => hp ⟨i,hi⟩))]
  apply hs.congr
  intro i
  have he : byPrime P (seq (i+1)) ↔ P i := by
    refine ⟨?_,fun h => ⟨i,rfl,h⟩⟩
    rintro ⟨j,hj,h⟩
    exact hin hj ▸ h
  simp only [Function.comp_apply,he]

/-- The remaining case requires both many starts and sufficient delay. -/
def rich (b r i : ℕ) : Prop :=
  8^(block i) < 2*(starts b r i).card ∧ seq (i+1)^3 < (16*i)^4

/-- This includes arbitrarily late choices in any subfamily of repeats.
The exceptional part has finite unnormalized reciprocal sum. -/
theorem thin {P : ℕ → Prop} {b r : ℕ} (hr : r.Prime) (hp : ∀ i, P i → repeatAt b r i) :
    Summable (fun p => if byPrime (fun i => P i ∧ ¬rich b r i) p then (1:ℝ)/p else 0) := by
  apply transfer
  refine Summable.of_nonneg_of_le (fun _ => by split <;> positivity) (fun i => ?_) (local_exceptions P)
  by_cases h : P i ∧ ¬rich b r i
  · have hh : ¬localTest P i := by
      intro he
      have hm := many hr (hp i h.1) hp he
      exact h.2 ⟨hm,size hm⟩
    simp [h,hh]
  rw [ite_eq_right h]
  split <;> positivity

open Filter
open scoped Topology

theorem thin_limit {b r : ℕ} (hr : r.Prime) (D : ℕ → Prop) :
    Tendsto (mass (byPrime (fun i => (repeatAt b r i ∧ D i) ∧ ¬rich b r i))) atTop (𝓝 0) :=
  zero_of_summable (thin hr (fun _ h => h.1))

/-- The window restriction costs o(1) even for a fixed pair (b,r). -/
theorem loss {b r : ℕ} (hr : r.Prime) :
    Tendsto (fun x => mass (repeated b r) x -
      mass (byPrime (fun i => repeatAt b r i ∧ rich b r i)) x) atTop (𝓝 0) := by
  have ht := zero_of_summable (thin (b := b) hr (P := repeatAt b r) (fun _ h => h))
  refine ht.congr' (Eventually.of_forall fun x => ?_)
  dsimp only [mass]
  rw [← sub_div,← sum_sub_distrib]
  congr 1
  apply sum_congr rfl
  intro p _
  by_cases hp : repeated b r p
  · obtain ⟨i,rfl,hi⟩ := hp
    have hh (T : ℕ → Prop) :
        byPrime (fun j => repeatAt b r j ∧ T j) (seq (i+1)) ↔ T i := by
      refine ⟨?_,fun h => ⟨i,rfl,hi,h⟩⟩
      rintro ⟨j,hj,_,ht⟩
      exact Nat.succ.inj (seq_injective _ _ hj) ▸ ht
    have hp : repeated b r (seq (i+1)) := ⟨i,rfl,hi⟩
    rw [ite_eq_left hp,hh (fun i => ¬rich b r i),hh (rich b r)]
    split_ifs <;> simp_all
  have hh (T : ℕ → Prop) : ¬byPrime (fun j => repeatAt b r j ∧ T j) p :=
    fun ⟨j,hj,ht,_⟩ => hp ⟨j,hj,ht⟩
  rw [ite_eq_right hp,ite_eq_right (hh (fun i => ¬rich b r i)),ite_eq_right (hh (rich b r))]
  simp

/-- Under Weak Mullin, a permanent miss forces a *fixed* b at the
eventual least miss. Even counting only repeats satisfying the window
and delay estimates, its upper mass is at least 1/((r-1)(r-2)). -/
theorem concentration (hw : WeakMullin) (hn : ¬MullinConjecture) :
    ∃ r : ℕ, r ∈ MissingPrimes ∧ (∀ᶠ i in atTop, HeadDynamics.head i = r) ∧
      ∃ b ∈ Ico 2 r, ∀ c : ℝ, c < 1 / (((r:ℝ)-1)*(r-2)) →
        ∃ᶠ x in atTop, c < mass (byPrime (fun i => repeatAt b r i ∧ rich b r i)) x := by
  obtain ⟨r,hm,h3,hh,hl⟩ := repeat_lower hw hn
  have hpos : 0 < (r:ℝ)-2 := by
    have : (3:ℝ) ≤ r := by exact_mod_cast h3
    linarith
  have hne : (Ico 2 r).Nonempty := ⟨2,mem_Ico.mpr ⟨le_rfl,h3⟩⟩
  have hmax : ∃ b ∈ Ico 2 r, ∃ᶠ x in atTop,
      ∀ a ∈ Ico 2 r, mass (repeated a r) x ≤ mass (repeated b r) x := by
    rw [← frequently_exists_finset]
    exact (Eventually.of_forall fun x => exists_max_image _ (fun b =>
      mass (repeated b r) x) hne).frequently
  obtain ⟨b,hb,hb'⟩ := hmax
  refine ⟨r,hm,hh,b,hb,fun c hc => ?_⟩
  obtain ⟨d,hcd,hd⟩ := exists_between hc
  rw [← div_div] at hd
  have hs := hl _ ((lt_div_iff₀ hpos).mp hd)
  have he := (loss (b := b) hm.1).eventually_lt_const (sub_pos.mpr hcd)
  apply (hb'.and_eventually (hs.and he)).mono
  rintro x ⟨hx,hx',hx''⟩
  have hu := sum_le_sum hx
  rw [sum_const,nsmul_eq_mul,Nat.card_Ico,Nat.cast_sub hm.1.two_le,Nat.cast_ofNat] at hu
  have := lt_of_mul_lt_mul_right (show d*((r:ℝ)-2) < mass (repeated b r) x * (r-2) by
    rw [mul_comm (mass _ _)]
    exact hx'.trans_le hu) hpos.le
  linarith

end WindowEscape
