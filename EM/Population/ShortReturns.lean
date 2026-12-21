import EM.Population.WindowEscape

/-!
# Pairs of actual hits with bounded intervening product

The set of exceptional primes has finite reciprocal sum. Outside it,
one bound covers all pairs on the entire orbit and all size thresholds
for the intervening product. The prime need never be selected.
We also count starting hits by the product of the intervening
choices strictly larger than the tested prime.
-/

open Finset Mullin EuclidClasses WindowEscape
open scoped Classical

noncomputable section
namespace ShortReturns

variable {p u v k m X : ℕ} {S : Finset ℕ} {A : Finset (ℕ × ℕ)}

def pair (p m : ℕ) (z : ℕ × ℕ) : Prop :=
  z.1 < z.2 ∧ p ∣ prod z.1 + 1 ∧ p ∣ prod z.2 + 1 ∧ segment z.1 z.2 ≤ 2^m

theorem growth (u v : ℕ) : 2^(v-u) ≤ segment u v := by
  calc
    _ = ∏ _i ∈ range (v-u), (2:ℕ) := by rw [prod_const,card_range]
    _ ≤ _ := prod_le_prod fun i _ => (seq_nat_prime (u+i+1)).two_le

/-- Two hits force a divisor of a much smaller number when the
intervening product is small, irrespective of the initial product. -/
theorem shared (h : u < v) (hu : p ∣ prod u + 1) (hv : p ∣ prod v + 1) :
    p ∣ segment u v - 1 := by
  have hh := dvd_mul_of_dvd_left hu (segment u v)
  rw [add_mul,product h.le,one_mul] at hh
  have hs := growth u v
  have ht := Nat.one_le_pow (v-u) 2 (by decide)
  rw [show prod v + segment u v = prod v + 1 + (segment u v - 1) by omega] at hh
  exact (Nat.dvd_add_right hv).mp hh

private theorem scale (hp : p.Prime) (hl : 16^k ≤ p) : 2^(k+1) ≤ p := by
  by_cases hk : k = 0
  · simpa [hk] using hp.two_le
  refine le_trans ?_ hl
  rw [show (16:ℕ) = 2^4 by decide,← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by omega)

/-- For one pair, charge k+1 bits for each distinct prime. -/
theorem shared_count {z : ℕ × ℕ}
    (hs : ∀ p ∈ S, p.Prime ∧ 16^k ≤ p ∧ pair p m z) :
    (k+1)*S.card ≤ m := by
  by_cases h : S.Nonempty
  · obtain ⟨p,hp⟩ := h
    obtain ⟨hu,_,_,hm⟩ := (hs p hp).2.2
    have hg : 1 < segment z.1 z.2 :=
      (one_lt_pow₀ (by decide : 1 < (2:ℕ)) (by omega : z.2-z.1 ≠ 0)).trans_le (growth _ _)
    have hd : (∏ p ∈ S, p) ∣ segment z.1 z.2 - 1 := by
      apply prod_dvd_of_isRelPrime
      · exact fun p hp q hq hne => Nat.coprime_iff_isRelPrime.mp
          ((Nat.coprime_primes (hs p hp).1 (hs q hq).1).mpr hne)
      intro q hq
      obtain ⟨ht,hl,hr,_⟩ := (hs q hq).2.2
      exact shared ht hl hr
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    calc
      _ = ∏ _p ∈ S, 2^(k+1) := by rw [prod_const,pow_mul]
      _ ≤ ∏ p ∈ S, p := prod_le_prod fun p hp => scale (hs p hp).1 (hs p hp).2.1
      _ ≤ segment z.1 z.2 - 1 := Nat.le_of_dvd (by omega) hd
      _ ≤ _ := by omega
  simp [not_nonempty_iff_eq_empty.mp h]

private theorem selected_le (hp : p.Prime) (h : p ∣ prod u + 1) : seq (u+1) ≤ p :=
  guardian_min_candidate_factor (Nat.mem_primeFactors.mpr ⟨hp,h,by omega⟩)

/-- The first selected prime and the positive lag specify the pair
uniquely. This is the only use of greediness in the incidence bound. -/
theorem positions (ha : ∀ z ∈ A, ∃ p < X, p.Prime ∧ pair p m z) :
    A.card ≤ X*m := by
  have he : X*m = ((range X) ×ˢ (Ico 1 (m+1))).card := by simp
  rw [he]
  refine card_le_card_of_injOn (fun z => (seq (z.1+1),z.2-z.1)) ?_ ?_
  · intro z hz
    obtain ⟨p,hp,hr,ht,hu,_,hm⟩ := ha z hz
    have hh := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp ((growth _ _).trans hm)
    exact mem_product.mpr ⟨mem_range.mpr ((selected_le hr hu).trans_lt hp),mem_Ico.mpr
      ⟨Nat.sub_pos_of_lt ht,Nat.lt_succ_of_le hh⟩⟩
  rintro ⟨u,v⟩ hz ⟨a,b⟩ hw he
  have huv : u < v := by obtain ⟨_,_,_,h⟩ := ha _ hz; exact h.1
  have hab : a < b := by obtain ⟨_,_,_,h⟩ := ha _ hw; exact h.1
  have hua : u = a := Nat.succ.inj (seq_injective _ _ (Prod.mk.inj he).1)
  have hsub : v-u = b-a := (Prod.mk.inj he).2
  exact Prod.ext hua (show v = b by omega)

/-- For this estimate the index of the last hit can be arbitrarily
large. Each prime may supply its own collection of pairs. -/
theorem incidence (F : ℕ → Finset (ℕ × ℕ))
    (hs : ∀ p ∈ S, p.Prime ∧ 16^k ≤ p ∧ p < X ∧ ∀ z ∈ F p, pair p m z) :
    (k+1)*(∑ p ∈ S, (F p).card) ≤ X*m*m := by
  let A := S.biUnion F
  have hc : A.card ≤ X*m := by
    apply positions
    intro z hz
    obtain ⟨p,hp,hz⟩ := mem_biUnion.mp hz
    exact ⟨p,(hs p hp).2.2.1,(hs p hp).1,(hs p hp).2.2.2 z hz⟩
  have he : ∑ p ∈ S, (F p).card = ∑ z ∈ A, (S.filter fun p => z ∈ F p).card := by
    calc
      _ = ∑ p ∈ S, ∑ z ∈ A, if z ∈ F p then (1:ℕ) else 0 := by
        apply sum_congr rfl
        intro p hp
        rw [← sum_filter,show A.filter (fun z => z ∈ F p) = F p from
          Finset.ext fun z => ⟨fun h => (mem_filter.mp h).2,fun h =>
            mem_filter.mpr ⟨mem_biUnion.mpr ⟨p,hp,h⟩,h⟩⟩]
        simp
      _ = _ := by rw [sum_comm]; simp
  rw [he,mul_sum]
  calc
    _ ≤ ∑ _z ∈ A, m := by
      refine sum_le_sum fun z _ => shared_count (z := z) ?_
      intro p hp
      obtain ⟨hp,hz⟩ := mem_filter.mp hp
      exact ⟨(hs p hp).1,(hs p hp).2.1,(hs p hp).2.2.2 z hz⟩
    _ = A.card*m := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ hc

def excess (k m p : ℕ) : Prop :=
  ∃ A : Finset (ℕ × ℕ), (k+1)^2 * m^2 < A.card ∧ ∀ z ∈ A, pair p m z

def bad (k m : ℕ) := (range (16^(k+1))).filter fun p =>
  p.Prime ∧ 16^k ≤ p ∧ excess k m p

theorem bad_count (k : ℕ) (hm : 0 < m) :
    (k+1)^3 * (bad k m).card ≤ 16^(k+1) := by
  let S := bad k m
  have hw (p : ℕ) (hp : p ∈ S) := (mem_filter.mp hp).2.2.2
  unfold excess at hw
  choose! F hf ha using hw
  have hi := incidence (k := k) (X := 16^(k+1)) (m := m) (S := S) F (by
    intro p hp
    obtain ⟨hp',hr,hl,_⟩ := mem_filter.mp hp
    exact ⟨hr,hl,mem_range.mp hp',ha p hp⟩)
  apply Nat.le_of_mul_le_mul_right _ (show 0 < m^2 by positivity)
  calc
    _ = (k+1)*(∑ _p ∈ S, (k+1)^2*m^2) := by rw [sum_const,smul_eq_mul]; unfold S; ring
    _ ≤ (k+1)*(∑ p ∈ S, (F p).card) :=
      Nat.mul_le_mul_left _ (sum_le_sum fun p hp => (hf p hp).le)
    _ ≤ _ := by rwa [sq,← mul_assoc]

def excluded (k : ℕ) :=
  (range (4*(k+1))).biUnion fun s => bad k (2^(s+1))

theorem excluded_count (k : ℕ) : (k+1)^2 * (excluded k).card ≤ 4 * 16^(k+1) := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < k+1 by omega)
  rw [← mul_assoc,← pow_succ']
  calc
    _ ≤ (k+1)^3 * ∑ s ∈ range (4*(k+1)), (bad k (2^(s+1))).card :=
      Nat.mul_le_mul_left _ card_biUnion_le
    _ ≤ ∑ _s ∈ range (4*(k+1)), 16^(k+1) := by
      rw [mul_sum]
      exact sum_le_sum fun _ _ => bad_count _ (by positivity)
    _ = _ := by rw [sum_const,smul_eq_mul,card_range]; ring

def exceptional (p : ℕ) := p ∈ excluded (Nat.log 16 p)

theorem summable : Summable (fun p => if exceptional p then (1:ℝ)/p else 0) := by
  let f (k : ℕ) := 64 * (1/((k+1:ℕ):ℝ)^2)
  have hc : Summable f :=
    ((summable_nat_add_iff (f := fun n => 1/(n:ℝ)^2) 1).mpr
      (Real.summable_one_div_nat_pow.mpr (by decide))).mul_left 64
  apply summable_of_sum_le (c := ∑' k, f k)
  · intro p
    simp only [Pi.zero_apply]
    split <;> positivity
  intro S
  rw [← sum_filter]
  let T := S.filter exceptional
  have hm (p : ℕ) (hp : p ∈ T) : Nat.log 16 p ∈ T.image (Nat.log 16) := mem_image_of_mem _ hp
  rw [← sum_fiberwise_of_maps_to hm]
  refine (sum_le_sum ?_).trans (hc.sum_le_tsum (T.image (Nat.log 16)) (fun _ _ => by
    unfold f; positivity))
  intro k _
  let U := T.filter fun p => Nat.log 16 p = k
  have hu : U ⊆ excluded k := by
    intro p hp
    obtain ⟨hp,hk⟩ := mem_filter.mp hp
    rw [← hk]
    exact (mem_filter.mp hp).2
  calc
    _ ≤ ∑ _p ∈ U, (1:ℝ)/16^k := by
      apply sum_le_sum
      intro p hp
      by_cases h : p = 0
      · simp [h]
      have hh := Nat.pow_log_le_self 16 h
      rw [(mem_filter.mp hp).2] at hh
      gcongr
      exact_mod_cast hh
    _ = (U.card:ℝ)*(1/16^k) := by simp
    _ ≤ f k := by
      have hh : ((k+1:ℕ):ℝ)^2*U.card ≤ 4*16^(k+1) := by
        exact_mod_cast (Nat.mul_le_mul_left _ (card_le_card hu)).trans (excluded_count k)
      rw [pow_succ 16 k] at hh
      unfold f
      field_simp
      nlinarith only [hh]

private theorem trivial_bound (hp : p.Prime) (ha : ∀ z ∈ A, pair p m z) :
    A.card ≤ p^2 := by
  have he : p^2 = (Icc 1 p ×ˢ Icc 1 p).card := by simp [sq]
  rw [he]
  refine card_le_card_of_injOn (fun z => (seq (z.1+1),seq (z.2+1))) ?_ ?_
  · intro z hz
    obtain ⟨_,hu,hv,_⟩ := ha z hz
    exact mem_product.mpr ⟨mem_Icc.mpr ⟨(seq_nat_prime _).pos,selected_le hp hu⟩,
      mem_Icc.mpr ⟨(seq_nat_prime _).pos,selected_le hp hv⟩⟩
  intro z _ w _ h
  exact Prod.ext (Nat.succ.inj (seq_injective _ _ (Prod.mk.inj h).1))
    (Nat.succ.inj (seq_injective _ _ (Prod.mk.inj h).2))

/-- Uniform in the height m and in the choice of pairs, including
pairs that are not consecutive visits. No selection deadline. -/
theorem bound (hp : p.Prime) (he : ¬exceptional p) (ha : ∀ z ∈ A, pair p m z) :
    A.card ≤ 4*(Nat.log 16 p + 1)^2 * m^2 := by
  by_cases hh : p ≤ m
  · calc
      _ ≤ p^2 := trivial_bound hp ha
      _ ≤ m^2 := Nat.pow_le_pow_left hh 2
      _ ≤ _ := Nat.le_mul_of_pos_left _ (by positivity)
  by_cases hm : m = 0
  · have hc : A = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro z hz
      have h := ha z hz
      have ht := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp ((growth _ _).trans h.2.2.2)
      have := h.1
      omega
    simp [hc]
  let k := Nat.log 16 p
  let s := Nat.log 2 m
  have hl : 16^k ≤ p := Nat.pow_log_le_self _ hp.ne_zero
  have hu : p < 16^(k+1) := Nat.lt_pow_succ_log_self (by decide : 1 < 16) _
  have hs : s < 4*(k+1) := by
    apply Nat.log_lt_of_lt_pow hm
    rw [pow_mul]
    exact (lt_of_not_ge hh).trans hu
  have hm' : m < 2^(s+1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) _
  have hc : A.card ≤ (k+1)^2 * (2^(s+1))^2 := by
    by_contra! h
    apply he
    refine mem_biUnion.mpr ⟨s,mem_range.mpr hs,mem_filter.mpr
      ⟨mem_range.mpr hu,hp,hl,A,h,?_⟩⟩
    intro z hz
    obtain ⟨ht,hl,hr,hw⟩ := ha z hz
    exact ⟨ht,hl,hr,hw.trans (Nat.pow_le_pow_right (by decide) hm'.le)⟩
  refine hc.trans ?_
  calc
    _ ≤ (k+1)^2 * (2*m)^2 := by
      rw [pow_succ' 2 s]
      have ht : 2^s ≤ m := Nat.pow_log_le_self _ hm
      gcongr
    _ = _ := by unfold k; ring

private theorem concat {i j : ℕ} (hui : u ≤ i) (hij : i ≤ j) :
    segment u i * segment i j = segment u j := by
  apply Nat.mul_left_cancel (show 0 < prod u by have := prod_ge_two u; omega)
  rw [← mul_assoc,product hui,product hij,product (hui.trans hij)]

/-- Hits in the same interval of m bits of growth make a short pair. -/
private theorem bucket {i j : ℕ} (hm : 0 < m) (hui : u ≤ i) (hij : i < j)
    (he : Nat.log 2 (segment u i) / m = Nat.log 2 (segment u j) / m) :
    segment i j ≤ 2^m := by
  by_contra! h
  have hl : Nat.log 2 (segment u i) + m ≤ Nat.log 2 (segment u j) := by
    apply Nat.le_log_of_pow_le (by decide)
    rw [pow_add,← concat hui hij.le]
    have hh : 0 < segment u i := (by positivity : 0 < (2:ℕ)^(i-u)).trans_le (growth u i)
    exact Nat.mul_le_mul (Nat.pow_log_le_self _ hh.ne') h.le
  have hh : (Nat.log 2 (segment u i) + m) / m ≤ Nat.log 2 (segment u j) / m := Nat.div_le_div_right hl
  rw [Nat.add_div_right _ hm,he] at hh
  omega

private theorem prefix_le {j : ℕ} (hu : u ≤ j) (hv : j ≤ v) : segment u j ≤ segment u v := by
  rw [← concat hu hv]
  exact Nat.le_mul_of_pos_right _ ((by positivity : 0 < (2:ℕ)^(v-j)).trans_le (growth _ _))

/-- The same exceptional set works for every interval and every
positive bit length. In particular many hits force a large product
between the first and last, even if the prime is never selected. -/
theorem packing (hp : p.Prime) (he : ¬exceptional p) (hm : 0 < m)
    (hs : S ⊆ Icc u v) (hh : ∀ i ∈ S, p ∣ prod i + 1) :
    S.card ≤ Nat.log 2 (segment u v) / m + 1 + 4*(Nat.log 16 p + 1)^2 * m^2 := by
  let f (i : ℕ) := Nat.log 2 (segment u i) / m
  let T := S.filter fun i => ∃ j ∈ S, i < j ∧ f i = f j
  have ht : T ⊆ S := filter_subset _ _
  have hx (i : ℕ) (hi : i ∈ T) := (mem_filter.mp hi).2
  choose! g hg hl hf using hx
  let a (i : ℕ) := (i,g i)
  have hc : T.card ≤ 4*(Nat.log 16 p + 1)^2 * m^2 := by
    have hin : Function.Injective a := fun _ _ he => (Prod.mk.inj he).1
    rw [← card_image_of_injective T hin]
    refine bound hp he ?_
    intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    exact ⟨hl i hi,hh i (ht hi),hh _ (hg i hi),
      bucket hm (mem_Icc.mp (hs (ht hi))).1 (hl i hi) (hf i hi)⟩
  have hb : (S \ T).card ≤ Nat.log 2 (segment u v) / m + 1 := by
    rw [← card_range (Nat.log 2 (segment u v) / m + 1)]
    refine card_le_card_of_injOn f ?_ ?_
    · intro i hi
      obtain ⟨hu,hv⟩ := mem_Icc.mp (hs (mem_sdiff.mp hi).1)
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right
        (Nat.log_mono_right (prefix_le hu hv))))
    intro i hi j hj he
    obtain ⟨hi,hi'⟩ := mem_sdiff.mp hi
    obtain ⟨hj,hj'⟩ := mem_sdiff.mp hj
    rcases lt_trichotomy i j with hl|rfl|hl
    · exact False.elim (hi' (mem_filter.mpr ⟨hi,j,hj,hl,he⟩))
    · rfl
    exact False.elim (hj' (mem_filter.mpr ⟨hj,i,hi,hl,he.symm⟩))
  rw [card_sdiff_of_subset ht] at hb
  omega

/-- Optimizing the bit length gives a bound on the cube of the
number of hits after the first. There is no auxiliary threshold. -/
theorem cubic (hp : p.Prime) (he : ¬exceptional p)
    (hs : S ⊆ Icc u v) (hh : ∀ i ∈ S, p ∣ prod i + 1) :
    (S.card-1)^3 ≤ 72*(Nat.log 16 p + 1)^2 * (Nat.log 2 (segment u v))^2 := by
  let H := S.card - 1
  let L := Nat.log 2 (segment u v)
  let K := Nat.log 16 p + 1
  have hL : H ≤ L := by
    have hc := card_le_card hs
    rw [Nat.card_Icc] at hc
    exact (show H ≤ v-u by unfold H; omega).trans (Nat.le_log_of_pow_le (by decide) (growth _ _))
  change H^3 ≤ 72*K^2*L^2
  by_cases h : H = 0
  · simp [h]
  let m := 2*L/H + 1
  have hm : 0 < m := Nat.succ_pos _
  have hu : 2*L < m*H := (Nat.div_lt_iff_lt_mul (by omega : 0 < H)).mp (Nat.lt_succ_self _)
  have hl : m*H ≤ 3*L := by
    have := Nat.div_mul_le_self (2*L) H
    unfold m
    rw [add_mul,one_mul]
    omega
  have ha : 2*(L/m) < H := by
    apply Nat.lt_of_mul_lt_mul_left (a := m)
    rw [mul_left_comm,mul_comm m (L/m)]
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)) hu
  have hb : H ≤ 8*K^2*m^2 := by
    have ht : S.card ≤ L/m + 1 + 4*K^2*m^2 := packing hp he hm hs hh
    rw [show 8*K^2*m^2 = 2*(4*K^2*m^2) by ring]
    unfold H at *
    omega
  calc
    _ = H*H^2 := by ring
    _ ≤ 8*K^2*m^2*H^2 := Nat.mul_le_mul_right _ hb
    _ = 8*K^2*(m*H)^2 := by ring
    _ ≤ 8*K^2*(3*L)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hl _)
    _ = _ := by ring

/-- Count actual earlier returns to one modulo the prime about to
be selected. At the endpoint itself the hit is automatic. -/
def returns (u i : ℕ) :=
  (Ico u i).filter fun j => segment j i ≡ 1 [MOD seq (i+1)]

def controlled (i : ℕ) : Prop :=
  ∀ u ≤ i, (returns u i).card^3 ≤ 72*(block i+1)^2 * (Nat.log 2 (segment u i))^2

theorem selected {i : ℕ} (he : ¬exceptional (seq (i+1))) : controlled i := by
  intro u hu
  let S := returns u i
  have hn : i ∉ S := fun hi => lt_irrefl _ (mem_Ico.mp (mem_filter.mp hi).1).2
  have hs : insert i S ⊆ Icc u i := by
    refine insert_subset (mem_Icc.mpr ⟨hu,le_rfl⟩) ?_
    intro j hj
    obtain ⟨hl,hr⟩ := mem_Ico.mp (mem_filter.mp hj).1
    exact mem_Icc.mpr ⟨hl,hr.le⟩
  have hh (j : ℕ) (hj : j ∈ insert i S) : seq (i+1) ∣ prod j + 1 := by
    rcases mem_insert.mp hj with rfl | hj
    · exact QuadraticStep.seq_succ_dvd_euclid _
    obtain ⟨hj,hh⟩ := mem_filter.mp hj
    exact (hit_iff (mem_Ico.mp hj).2.le).mpr hh
  have hc := cubic (seq_nat_prime _) he hs hh
  rw [card_insert_of_notMem hn,Nat.add_sub_cancel] at hc
  exact hc

theorem selected_sum :
    Summable (fun i => if ¬controlled i then (1:ℝ)/seq (i+1) else 0) := by
  have hin : Function.Injective (fun i : ℕ => seq (i+1)) :=
    fun _ _ he => Nat.succ.inj (seq_injective _ _ he)
  refine Summable.of_nonneg_of_le (fun _ => by split <;> positivity) (fun i => ?_)
    (summable.comp_injective hin)
  simp only [Function.comp_apply]
  by_cases h : exceptional (seq (i+1))
  · rw [ite_eq_left h]
    split
    · exact le_rfl
    positivity
  simp [selected h,h]

/-- Only the choices strictly larger than the tested prime. -/
def above (p u v : ℕ) :=
  ∏ j ∈ Ico u v with p < seq (j+1), seq (j+1)

private def low (p u v : ℕ) := (Ico u v).filter fun j => ¬p < seq (j+1)

private theorem full_size (hp : p.Prime) (ha : above p u v ≤ p^m)
    (hl : (low p u v).card ≤ m) :
    segment u v ≤ 2^(8*(Nat.log 16 p+1)*m) := by
  have hw : segment u v = ∏ j ∈ Ico u v, seq (j+1) := by
    rw [prod_Ico_eq_prod_range]
    rfl
  have ht : p ≤ 2^(4*(Nat.log 16 p+1)) := by
    rw [pow_mul]
    exact (Nat.lt_pow_succ_log_self (by decide : 1 < 16) _).le
  rw [hw,← prod_filter_mul_prod_filter_not _ (fun j => p < seq (j+1))]
  calc
    _ ≤ p^m * p^m := by
      refine Nat.mul_le_mul ha ?_
      exact (prod_le_pow_card _ _ p (fun j hj => le_of_not_gt (mem_filter.mp hj).2)).trans
        (Nat.pow_le_pow_right hp.pos hl)
    _ ≤ (2^(4*(Nat.log 16 p+1)))^m * (2^(4*(Nat.log 16 p+1)))^m := by gcongr
    _ = _ := by rw [← pow_add,← pow_mul]; ring_nf

variable {b : ℕ → ℕ}

/-- Across disjoint return intervals, all the low choices together
consume at most p slots, however many larger choices occur. -/
private theorem low_total (p : ℕ)
    (hd : ∀ i ∈ S, ∀ j ∈ S, i < j → b i ≤ j) :
    ∑ i ∈ S, (low p i (b i)).card ≤ p := by
  have hu : (S : Set ℕ).PairwiseDisjoint (fun i => low p i (b i)) := by
    intro i hi j hj hne
    refine disjoint_left.mpr fun l hl hl' => ?_
    obtain ⟨hl,hlb⟩ := mem_Ico.mp (mem_filter.mp hl).1
    obtain ⟨hl',hlb'⟩ := mem_Ico.mp (mem_filter.mp hl').1
    rcases lt_or_gt_of_ne hne with h|h
    · exact hlb.not_ge ((hd i hi j hj h).trans hl')
    exact hlb'.not_ge ((hd j hj i hi h).trans hl)
  rw [← card_biUnion hu]
  conv_rhs => rw [← show (Icc 1 p).card = p by simp]
  refine card_le_card_of_injOn (fun l => seq (l+1)) ?_
    (fun _ _ _ _ h => Nat.succ.inj (seq_injective _ _ h))
  intro l hl
  obtain ⟨i,_,hl⟩ := mem_biUnion.mp hl
  exact mem_Icc.mpr ⟨(seq_nat_prime _).pos,le_of_not_gt (mem_filter.mp hl).2⟩

/-- Count return intervals whose product of larger choices alone is
at most p^m. A long interval of small choices is charged by length. -/
theorem disjoint_count (hp : p.Prime) (he : ¬exceptional p) (hm : 0 < m)
    (hd : ∀ i ∈ S, ∀ j ∈ S, i < j → b i ≤ j)
    (hs : ∀ i ∈ S, i < b i ∧ p ∣ prod i+1 ∧ p ∣ prod (b i)+1 ∧ above p i (b i) ≤ p^m) :
    S.card ≤ p/m + 256*(Nat.log 16 p+1)^4*m^2 := by
  let T := S.filter fun i => (low p i (b i)).card ≤ m
  have ht : T ⊆ S := filter_subset _ _
  have hx : (S \ T).card ≤ p/m := by
    apply (Nat.le_div_iff_mul_le hm).mpr
    calc
      _ = ∑ _i ∈ S \ T, m := by simp
      _ ≤ ∑ i ∈ S \ T, (low p i (b i)).card := by
        apply sum_le_sum
        intro i hi
        obtain ⟨hi,hn⟩ := mem_sdiff.mp hi
        exact (lt_of_not_ge fun h => hn (mem_filter.mpr ⟨hi,h⟩)).le
      _ ≤ _ := low_total _ fun i hi j hj => hd i (mem_sdiff.mp hi).1 j (mem_sdiff.mp hj).1
  have hy : T.card ≤ 256*(Nat.log 16 p+1)^4*m^2 := by
    let a (i : ℕ) := (i,b i)
    have hin : Function.Injective a := fun _ _ he => (Prod.mk.inj he).1
    rw [← card_image_of_injective T hin]
    refine le_trans (bound (m := 8*(Nat.log 16 p+1)*m) hp he ?_) (by ring_nf; exact le_rfl)
    intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    obtain ⟨hl,hi',hj',ha⟩ := hs i (ht hi)
    exact ⟨hl,hi',hj',full_size hp ha (mem_filter.mp hi).2⟩
  rw [card_sdiff_of_subset ht] at hx
  omega

/-- Each starting hit is counted once, even if it admits many later
hits within the limit. The limit concerns only choices above p. -/
def light (p m i : ℕ) : Prop :=
  p ∣ prod i+1 ∧ ∃ j > i, p ∣ prod j+1 ∧ above p i j ≤ p^m

theorem light_count (hp : p.Prime) (he : ¬exceptional p) (hm : 0 < m)
    (hs : ∀ i ∈ S, light p m i) :
    S.card ≤ p/m + 256*(Nat.log 16 p+1)^4*m^2 := by
  have hw (i : ℕ) (hi : i ∈ S) : ∃ j, (i < j ∧ p ∣ prod j+1 ∧ above p i j ≤ p^m) ∧
      ∀ l > i, p ∣ prod l+1 → j ≤ l := by
    obtain ⟨j,hj,hp',ha⟩ := (hs i hi).2
    have hex : ∃ l, i < l ∧ p ∣ prod l+1 := ⟨j,hj,hp'⟩
    have hn := Nat.find_min' hex (show i < j ∧ p ∣ prod j+1 from ⟨hj,hp'⟩)
    refine ⟨Nat.find hex,⟨(Nat.find_spec hex).1,(Nat.find_spec hex).2,?_⟩,
      fun _ hl hh => Nat.find_min' hex ⟨hl,hh⟩⟩
    exact le_trans (prod_le_prod_of_subset_of_one_le
      (filter_subset_filter _ (Ico_subset_Ico le_rfl hn))
      (fun l _ _ => (seq_nat_prime (l+1)).pos)) ha
  choose! f hf hmin using hw
  refine disjoint_count (b := f) hp he hm (fun i hi j hj h => hmin i hi j h (hs j hj).1) ?_
  exact fun i hi => ⟨(hf i hi).1,(hs i hi).1,(hf i hi).2⟩

private theorem threshold (hk : 64 ≤ k) : 524288*(k+1)^4 < 2^k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have hh := Nat.pow_le_pow_left (show 8*(k+1+1) ≤ 9*(k+1) by omega) 4
    rw [mul_pow,mul_pow] at hh
    rw [pow_succ 2 k]
    norm_num at hh
    omega

/-- At scale 16^k there are fewer than 8^k such starts even allowing
a product of larger choices up to p raised to the power 32 times 2^k. -/
theorem few_light (hp : p.Prime) (he : ¬exceptional p) (hk : 64 ≤ Nat.log 16 p)
    (hs : ∀ i ∈ S, light p (32*2^(Nat.log 16 p)) i) : S.card < 8^(Nat.log 16 p) := by
  let k := Nat.log 16 p
  have hu : p < 16^(k+1) := Nat.lt_pow_succ_log_self (by decide : 1 < 16) _
  have hx : 2*(p/(32*2^k)) ≤ 8^k := by
    apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < 16*2^k)
    calc
      _ = p/(32*2^k) * (32*2^k) := by ring
      _ ≤ p := Nat.div_mul_le_self _ _
      _ ≤ 16^(k+1) := hu.le
      _ = _ := by rw [pow_succ,mul_left_comm (8^k),← mul_pow]; ring
  have hy : 2*(256*(k+1)^4*(32*2^k)^2) < 8^k := by
    calc
      _ = 524288*(k+1)^4*4^k := by
        rw [mul_pow 32,← pow_mul,Nat.mul_comm k 2,pow_mul]
        norm_num
        ring
      _ < 2^k*4^k := Nat.mul_lt_mul_of_pos_right (threshold hk) (by positivity)
      _ = _ := by rw [← mul_pow]; norm_num
  have ht := light_count hp he (by positivity) hs
  change S.card ≤ p/(32*2^k) + 256*(k+1)^4*(32*2^k)^2 at ht
  change S.card < 8^k
  omega

end ShortReturns
