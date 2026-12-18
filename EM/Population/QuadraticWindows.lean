import EM.Population.RecordSteering

/-!
# Detecting capture by quadratic images of multiplier windows

At a fixed start n let A(k) be the product of k successive multipliers
and V(k) = A(k) (P(n+k)+1). If q is still outside the bag at n, the same
nonzero scalar sends *all* the V(k) into the image of x ↦ x(x+1) mod q.
If q has already appeared then V(k) = A(k) mod q.

The counts below refer to finite samples. No distribution hypothesis
about the sequence is used in the bounds.
-/

open Finset Mullin MullinGroup HeadDynamics QuadraticStep
open scoped Classical

namespace QuadraticWindows

variable {q : ℕ} [Fact q.Prime]

/-- Product of k successive multipliers starting with the one chosen at n. -/
def window (n k : ℕ) := ∏ i ∈ range k, seq (n+i+1)

/-- The endpoint contributes both its chosen prime and its discarded cofactor. -/
def value (n k : ℕ) := window n (k+1) * cofactor (n+k)

theorem window_succ (n k : ℕ) : window n (k+1) = window n k * seq (n+k+1) :=
  Finset.prod_range_succ _ _

theorem window_spec (n k : ℕ) : prod n * window n k = prod (n+k) := by
  induction k with
  | zero => simp [window]
  | succ k ih => rw [window_succ, ← mul_assoc, ih, ← prod_succ, Nat.add_assoc]

theorem value_spec (n k : ℕ) : value n k = window n k * (prod (n+k) + 1) := by
  rw [value, window_succ, mul_assoc, seq_mul_cofactor]

/-- One unknown scale works simultaneously for every endpoint. -/
theorem identity (q n k : ℕ) :
    (prod n : ZMod q) * (value n k : ZMod q) =
      (prod (n+k) : ZMod q) * ((prod (n+k) : ZMod q) + 1) := by
  rw [value_spec, Nat.cast_mul, ← mul_assoc, ← Nat.cast_mul, window_spec,
    Nat.cast_add, Nat.cast_one]

theorem inBag_iff_zero {n : ℕ} : InBag n q ↔ (prod n : ZMod q) = 0 := by
  rw [ZMod.natCast_eq_zero_iff]
  constructor
  · rintro ⟨i,hi,rfl⟩
    exact seq_dvd_prod i n hi
  intro hd
  have hp : q.Prime := Fact.out
  induction n with
  | zero =>
    have h2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd
    exact ⟨0, le_rfl, seq_zero.trans h2.symm⟩
  | succ n ih =>
    rw [prod_succ] at hd
    rcases hp.dvd_mul.mp hd with h|h
    · exact inBag_mono (ih h)
    exact ⟨n+1,le_rfl, ((Nat.prime_dvd_prime_iff_eq hp (EuclidClasses.seq_nat_prime _)).mp h).symm⟩

/-- After capture the endpoint factor disappears. -/
theorem after_capture {n : ℕ} (h : InBag n q) (k : ℕ) :
    (value n k : ZMod q) = (window n k : ZMod q) := by
  rw [value_spec, ← window_spec, Nat.cast_mul, Nat.cast_add, Nat.cast_mul,
    inBag_iff_zero.mp h, zero_mul, zero_add, Nat.cast_one, mul_one]

/-- The nonzero values of x(x+1) in the prime field. -/
def targets (q : ℕ) [NeZero q] : Finset (ZMod q) :=
  (univ.image (fun x : ZMod q => x * (x+1))).erase 0

/-- Cover the nonzero image by representatives of the pairs x and -1-x. -/
theorem card_targets (q : ℕ) [Fact q.Prime] :
    (targets q).card ≤ (q-1)/2 := by
  let f (i : ℕ) := (i : ZMod q) * ((i : ZMod q) + 1)
  have hs : targets q ⊆ (Icc 1 ((q-1)/2)).image f := by
    intro z hz
    obtain ⟨hne,h⟩ := mem_erase.mp hz
    obtain ⟨x,_,rfl⟩ := mem_image.mp h
    have hx := ZMod.val_lt x
    have hsub : ((q-1-x.val : ℕ) : ZMod q) = -1-x := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), ZMod.natCast_self,
        Nat.cast_one, ZMod.natCast_zmod_val, zero_sub]
    by_cases hle : x.val ≤ (q-1)/2
    · have hpos : x.val ≠ 0 := by
        intro he
        have he' : x = 0 := by rw [← ZMod.natCast_zmod_val x, he, Nat.cast_zero]
        simp [he'] at hne
      exact mem_image.mpr ⟨x.val,mem_Icc.mpr ⟨by omega,hle⟩,by simp [f]⟩
    have hpos : q-1-x.val ≠ 0 := by
      intro he
      rw [he, Nat.cast_zero] at hsub
      have he' : x = -1 := by linear_combination hsub
      simp [he'] at hne
    refine mem_image.mpr ⟨q-1-x.val,mem_Icc.mpr ⟨by omega,by omega⟩,?_⟩
    unfold f
    rw [hsub]
    ring
  exact (card_le_card hs).trans (card_image_le.trans (by rw [Nat.card_Icc]; omega))

/-- The observed nonzero values in any finite sample of offsets. -/
def seen (q n : ℕ) (S : Finset ℕ) : Finset (ZMod q) :=
  (S.image fun i => (value n i : ZMod q)).erase 0

/-- A common multiplicative translate is required even if some sampled
endpoints are shielded hits or q has been taken since the start. -/
theorem scale_of_absent {n : ℕ} (h : ¬ InBag n q) (S : Finset ℕ) :
    ∃ a : ZMod q, a ≠ 0 ∧ ∀ z ∈ seen q n S, a*z ∈ targets q := by
  have ha := mt inBag_iff_zero.mpr h
  refine ⟨prod n,ha,?_⟩
  intro z hz
  obtain ⟨hz,hz'⟩ := mem_erase.mp hz
  obtain ⟨i,_,rfl⟩ := mem_image.mp hz'
  exact mem_erase.mpr ⟨mul_ne_zero ha hz,mem_image.mpr ⟨_,mem_univ _,(identity q n i).symm⟩⟩

theorem half_bound {n : ℕ} (h : ¬ InBag n q) (S : Finset ℕ) :
    (seen q n S).card ≤ (q-1)/2 := by
  obtain ⟨a,ha,hs⟩ := scale_of_absent h S
  apply le_trans _ (card_targets q)
  exact card_le_card_of_injOn (fun z => a*z) hs
    (fun _ _ _ _ he => mul_left_cancel₀ ha he)

theorem capture_of_many {n : ℕ} {S : Finset ℕ}
    (h : (q-1)/2 < (seen q n S).card) : InBag n q := by
  by_contra ht
  exact h.not_ge (half_bound ht S)

/-- The number of ordered collisions of nonzero samples, including the diagonal. -/
def collisions (q n : ℕ) [NeZero q] (S : Finset ℕ) :=
  ∑ z ∈ seen q n S, (S.filter fun i => (value n i : ZMod q) = z).card ^ 2

def mass (q n : ℕ) (S : Finset ℕ) :=
  (S.filter fun i => (value n i : ZMod q) ≠ 0).card

theorem collision_bound {n : ℕ} (h : ¬ InBag n q) (S : Finset ℕ) :
    (mass q n S)^2 ≤ (q-1)/2 * collisions q n S := by
  let f (i : ℕ) := (value n i : ZMod q)
  let m (z : ZMod q) := (S.filter fun i => f i = z).card
  have he : ∑ z ∈ seen q n S, m z = mass q n S := by
    unfold m
    rw [sum_card_fiberwise_eq_card_filter]
    unfold mass
    congr 1
    ext i
    simp only [mem_filter, seen, mem_erase, and_congr_right_iff]
    intro hi
    exact and_iff_left (mem_image_of_mem _ hi)
  have hs := sum_mul_sq_le_sq_mul_sq (seen q n S) (fun _ => (1 : ℕ)) m
  simp only [one_mul, one_pow, sum_const, smul_eq_mul, mul_one, he] at hs
  exact hs.trans (Nat.mul_le_mul_right _ (half_bound h S))

/-- A sufficient criterion on the ordered EM data. The quantifiers
range over all primes, including the ones already taken. -/
def LowCollision : Prop :=
  ∀ q : ℕ, ∀ [Fact q.Prime], ∃ (n : ℕ) (S : Finset ℕ),
    (q-1)/2 * collisions q n S < mass q n S ^ 2

theorem mullin_of_lowCollision (h : LowCollision) : MullinConjecture := by
  intro q hq
  let : Fact q.Prime := ⟨(isPrime_iff_natPrime _).mp hq⟩
  obtain ⟨n,S,hs⟩ := h q
  have hb : InBag n q := by
    by_contra ht
    exact hs.not_ge (collision_bound ht S)
  obtain ⟨i,_,he⟩ := hb
  exact ⟨i,he⟩

/-- An ordered tuple is compatible with a single nonzero scale. -/
def fits {L : ℕ} (v : Fin L → ZMod q) : Prop :=
  ∃ a : ZMod q, a ≠ 0 ∧ ∀ i, a * v i ∈ targets q

/-- A tuple of nonzero samples which fits no scale certifies capture
by the *start* of the window, with no density or timing assumption. -/
theorem capture_of_no_scale {n L : ℕ} (k : Fin L → ℕ)
    (hu : ∀ i, (value n (k i) : ZMod q) ≠ 0)
    (hs : ¬ fits (fun i => (value n (k i) : ZMod q))) : InBag n q := by
  by_contra ht
  obtain ⟨a,ha,h⟩ := scale_of_absent ht (univ.image k)
  apply hs
  refine ⟨a,ha,fun i => h _ (mem_erase.mpr ⟨hu i,?_⟩)⟩
  exact mem_image_of_mem _ (mem_image_of_mem _ (mem_univ i))

/-- The nonzero observations that can occur before capture occupy at
most a (q-1)/2^L fraction of all nonzero tuples for odd q. -/
theorem fits_count (q L : ℕ) [Fact q.Prime] :
    (univ.filter (fun v : Fin L → ZMod q => fits v)).card ≤
      (q-1) * ((q-1)/2)^L := by
  let D := (ZMod q)ˣ × (Fin L → ↥(targets q))
  let f (u : D) (i : Fin L) : ZMod q := (u.2 i).val / u.1.val
  have hsub : (univ.filter (fun v : Fin L → ZMod q => fits v)) ⊆ univ.image f := by
    intro v hv
    obtain ⟨a,ha,hv'⟩ := (mem_filter.mp hv).2
    refine mem_image.mpr ⟨(Units.mk0 a ha,fun i => ⟨a*v i,hv' i⟩),mem_univ _,?_⟩
    funext i
    change a * v i / a = v i
    exact mul_div_cancel_left₀ _ ha
  apply (card_le_card hsub).trans
  apply card_image_le.trans
  rw [card_univ]
  unfold D
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin,
    Fintype.card_units, ZMod.card]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (card_targets q) _)

/-- Logarithmically many probes suffice to construct a tuple that
certifies capture if it is observed. No occurrence is asserted. -/
theorem exists_no_scale (q L : ℕ) [Fact q.Prime] (h : q-1 < 2^L) :
    ∃ v : Fin L → (ZMod q)ˣ, ¬ fits (fun i => (v i).val) := by
  by_contra! hfit
  let F (v : Fin L → (ZMod q)ˣ) (i : Fin L) := (v i).val
  have hi : Function.Injective F := by
    intro v w he
    funext i
    exact Units.ext (congrFun he i)
  have hsub : univ.image F ⊆ univ.filter (fun v : Fin L → ZMod q => fits v) := by
    intro v hv
    obtain ⟨w,_,rfl⟩ := mem_image.mp hv
    exact mem_filter.mpr ⟨mem_univ _,hfit w⟩
  have hh := (card_le_card hsub).trans (fits_count q L)
  rw [card_image_of_injective _ hi,card_univ,Fintype.card_fun,Fintype.card_fin,
    Fintype.card_units,ZMod.card] at hh
  have hpos : 0 < (q-1)^L := Nat.pow_pos (by have := (Fact.out : q.Prime).two_le; omega)
  apply (Nat.mul_lt_mul_of_pos_right h hpos).not_ge
  calc
    2^L * (q-1)^L ≤ 2^L * ((q-1) * ((q-1)/2)^L) := Nat.mul_le_mul_left _ hh
    _ = (q-1) * (2*((q-1)/2))^L := by rw [mul_pow]; ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)

/-! ## A single rational sequence and its finite blocks -/

/-- The reduction of pᵢ Eᵢ₊₁ / Eᵢ, equivalently Eᵢ₊₁ / cᵢ.
We use it only at endpoints where Eᵢ is nonzero modulo q. -/
def ratio (q m i : ℕ) [Fact q.Prime] : ZMod q :=
  (genSeq m i : ZMod q) * ((genProd m (i+1) : ZMod q)+1) /
    ((genProd m i : ZMod q)+1)

theorem ratio_eq_multiplier {n : ℕ} (h : InBag n q) :
    ratio q 2 n = (seq (n+1) : ZMod q) := by
  rw [ratio, genSeq_two_eq_seq_succ, genProd_two_eq_prod, genProd_two_eq_prod,
    inBag_iff_zero.mp h, inBag_iff_zero.mp (inBag_mono h)]
  simp

private def position (q m n : ℕ) : ZMod q :=
  (genProd m n : ZMod q) * ((genProd m n : ZMod q)+1)

private theorem ratio_eq {m i : ℕ} (h : position q m i ≠ 0) :
    ratio q m i = position q m (i+1) / position q m i := by
  unfold position at h ⊢
  have hx := (mul_ne_zero_iff.mp h).1
  unfold ratio
  rw [genProd_succ, Nat.cast_mul, mul_assoc]
  exact (mul_div_mul_left _ _ hx).symm

/-- Ratios of successive terms of a path through the quadratic image. -/
def readPath {L : ℕ} (z : Fin (L+1) → ↥(targets q)) (i : Fin L) : ZMod q :=
  (z i.succ).val / (z i.castSucc).val

def paths (q L : ℕ) [Fact q.Prime] : Finset (Fin L → ZMod q) :=
  univ.image readPath

def word (q m n L : ℕ) [Fact q.Prime] (i : Fin L) := ratio q m (n+i.val)

theorem card_paths (q L : ℕ) [Fact q.Prime] :
    (paths q L).card ≤ ((q-1)/2)^(L+1) := by
  apply card_image_le.trans
  rw [card_univ, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin]
  exact Nat.pow_le_pow_left (card_targets q) _

/-- A hit-free block starting before capture follows a path through
the quadratic image. All but finitely many starts are away from hits. -/
theorem word_mem {n L : ℕ} (hm : ¬ InBag n q)
    (h : ∀ i ≤ L, ¬ q ∣ prod (n+i) + 1) :
    word q 2 n L ∈ paths q L := by
  have hn (i : ℕ) (hi : i ≤ L) : (prod (n+i) : ZMod q) ≠ 0 := by
    induction i with
    | zero => exact mt inBag_iff_zero.mpr hm
    | succ i ih =>
      rw [← Nat.add_assoc, prod_succ, Nat.cast_mul]
      refine mul_ne_zero (ih (by omega)) ?_
      intro hz
      exact h i (by omega) (((ZMod.natCast_eq_zero_iff _ _).mp hz).trans (seq_succ_dvd_euclid _))
  have hz (i : Fin (L+1)) : position q 2 (n+i.val) ∈ targets q := by
    refine mem_erase.mpr ⟨?_,mem_image.mpr ⟨_,mem_univ _,rfl⟩⟩
    rw [position, genProd_two_eq_prod]
    refine mul_ne_zero (hn _ (by omega)) ?_
    rw [← Nat.cast_one (R := ZMod q), ← Nat.cast_add, Ne, ZMod.natCast_eq_zero_iff]
    exact h _ (by omega)
  let z (i : Fin (L+1)) : ↥(targets q) := ⟨_,hz i⟩
  refine mem_image.mpr ⟨z,mem_univ _,?_⟩
  funext i
  exact (ratio_eq (mem_erase.mp (hz i.castSucc)).1).symm

theorem word_bound (hm : q ∈ MissingPrimes) (L : ℕ) (S : Finset ℕ)
    (h : ∀ n ∈ S, ∀ i ≤ L, ¬ q ∣ prod (n+i) + 1) :
    (S.image (fun n => word q 2 n L)).card ≤ ((q-1)/2)^(L+1) := by
  apply le_trans _ (card_paths q L)
  apply card_le_card
  intro v hv
  obtain ⟨n,hn,rfl⟩ := mem_image.mp hv
  exact word_mem (fun ⟨i,_,he⟩ => hm.2 i he) (h n hn)

/-- One word outside the finite set of paths per prime suffices.
All letters are computed by the same rational formula for every q. -/
def Escapes : Prop := ∀ q : ℕ, ∀ [Fact q.Prime], ∃ n L : ℕ,
    (∀ i ≤ L, ¬ q ∣ prod (n+i) + 1) ∧ word q 2 n L ∉ paths q L

theorem mullin_of_escapes (h : Escapes) : MullinConjecture := by
  intro q hq
  let : Fact q.Prime := ⟨(isPrime_iff_natPrime _).mp hq⟩
  obtain ⟨n,L,hu,hv⟩ := h q
  have hb : InBag n q := by
    by_contra ht
    exact hv (word_mem ht hu)
  obtain ⟨i,_,he⟩ := hb
  exact ⟨i,he⟩

/-- Conversely, varying the seed after a common record prefix realizes
*every* path word if q is missed. The seed then takes q at the prescribed time. -/
theorem all_paths_nearby (hm : q ∈ MissingPrimes) (N B : ℕ) :
    ∃ k ≥ N, ∀ L : ℕ, ∀ v ∈ paths q L, ∃ s : ℕ,
      s.Prime ∧ B < s ∧ q < s ∧ RecordSteering.Agree B 2 (2*s) ∧
      (∀ i < k, genSeq (2*s) i = seq (i+1)) ∧
      (∀ i ≤ L, ¬ q ∣ genProd (2*s) (k+1+i) + 1) ∧
      word q (2*s) (k+1) L = v ∧ genSeq (2*s) (k+(L+1)+1) = q := by
  obtain ⟨k,hk,h⟩ := RecordSteering.if_missed hm N B
  refine ⟨k,hk,?_⟩
  intro L v hv
  obtain ⟨z,_,rfl⟩ := mem_image.mp hv
  have hz (i : Fin (L+1)) := mem_erase.mp (z i).property
  choose x _ hx using fun i => mem_image.mp (hz i).2
  let a (j : ℕ) := if h : j < L+1 then x ⟨j,h⟩ else 0
  have ha (j : ℕ) (hj : j < L+1) : a j ≠ 0 ∧ a j ≠ -1 := by
    have hu := (hz ⟨j,hj⟩).1
    rw [← hx] at hu
    obtain ⟨hx0,hx1⟩ := mul_ne_zero_iff.mp hu
    simp only [a,hj,dite_true,ne_eq,eq_neg_iff_add_eq_zero]
    exact ⟨hx0,hx1⟩
  obtain ⟨s,hp,hB,hq,hag,he,_,hw,hcap⟩ := h (L+1) a ha
  have hpz (i : Fin (L+1)) : position q (2*s) (k+1+i.val) = (z i).val := by
    rw [position, show k+1+i.val = k+i.val+1 by omega, hw _ i.isLt]
    simpa only [a,i.isLt,dite_true] using hx i
  refine ⟨s,hp,hB,hq,hag,he,?_,?_,hcap⟩
  · intro j hj
    rw [show k+1+j = k+j+1 by omega, ← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_one,
      hw j (by omega), ← eq_neg_iff_add_eq_zero]
    exact (ha _ (by omega)).2
  funext i
  have hn := (hz i.castSucc).1
  rw [← hpz] at hn
  change ratio q (2*s) (k+1+i.castSucc.val) = _
  rw [ratio_eq hn]
  exact congrArg₂ (· / ·) (hpz i.succ) (hpz i.castSucc)

/-! ## Comparing raw and transformed multiplier words -/

/-- Once 2^L exceeds half the number of units, some nonzero ratio word
cannot occur on a hit-free block before capture. -/
theorem exists_outside (q L : ℕ) [Fact q.Prime] (hq : 3 ≤ q) (h : (q-1)/2 < 2^L) :
    ∃ v : Fin L → (ZMod q)ˣ, (fun i => (v i).val) ∉ paths q L := by
  let f (v : Fin L → (ZMod q)ˣ) (i : Fin L) := (v i).val
  have hi : Function.Injective f := by
    intro v w he
    funext i
    exact Units.ext (congrFun he i)
  have hc : (paths q L).card < (univ.image f).card := by
    rw [card_image_of_injective _ hi,card_univ,Fintype.card_fun,Fintype.card_fin,
      Fintype.card_units,ZMod.card]
    refine (card_paths q L).trans_lt ?_
    have hp : 0 < ((q-1)/2)^L := Nat.pow_pos (by omega)
    rw [pow_succ']
    apply (Nat.mul_lt_mul_of_pos_right h hp).trans_le
    rw [← mul_pow]
    exact Nat.pow_le_pow_left (by omega) _
  obtain ⟨_,hv,hn⟩ := exists_mem_notMem_of_card_lt_card hc
  obtain ⟨v,_,rfl⟩ := mem_image.mp hv
  exact ⟨v,hn⟩

/-- In contrast, any L raw multipliers admit a safe starting state
if L+1 is smaller than the number of units. -/
theorem safe_raw {L : ℕ} (h : L+2 < q) (v : Fin L → (ZMod q)ˣ) :
    ∃ x : ℕ → ZMod q, (∀ i < L+1, x i ≠ 0 ∧ x i ≠ -1) ∧
      ∀ i : Fin L, x (i.val+1) = x i.val * (v i).val := by
  let f (i : ℕ) : ZMod q := if h : i < L then (v ⟨i,h⟩).val else 1
  let A (i : ℕ) := ∏ j ∈ range i, f j
  have ha (i : ℕ) : A i ≠ 0 := by
    refine prod_ne_zero_iff.mpr fun j _ => ?_
    unfold f
    split
    · exact Units.ne_zero _
    exact one_ne_zero
  let E := (range (L+1)).image (fun i => (-1 : ZMod q) / A i)
  have he : E.card ≤ L+1 := card_image_le.trans (card_range _).le
  have hlt : (insert 0 E).card < (univ : Finset (ZMod q)).card := by
    rw [card_univ,ZMod.card]
    exact (card_insert_le _ _).trans_lt (by omega)
  obtain ⟨a,_,hn⟩ := exists_mem_notMem_of_card_lt_card hlt
  refine ⟨fun i => a * A i, ?_, ?_⟩
  · intro i hi
    refine ⟨mul_ne_zero (fun he => hn (mem_insert.mpr (.inl he))) (ha i), ?_⟩
    intro hh
    exact hn (mem_insert.mpr (.inr (mem_image.mpr
      ⟨i,mem_range.mpr hi,((eq_div_iff (ha i)).mpr hh).symm⟩)))
  · intro i
    change a * (∏ j ∈ range (i.val+1), f j) = _
    rw [prod_range_succ,← mul_assoc]
    simp only [f,i.isLt,dite_true,A]

/-- Every such short raw word is realized by a genuine greedy continuation
with a varied seed. The common prefix can be arbitrarily long. -/
theorem all_raw_nearby (hm : q ∈ MissingPrimes) (N B : ℕ) :
    ∃ k ≥ N, ∀ L : ℕ, L+2 < q → ∀ v : Fin L → (ZMod q)ˣ, ∃ s : ℕ,
      s.Prime ∧ B < s ∧ q < s ∧ RecordSteering.Agree B 2 (2*s) ∧
      (∀ i < k, genSeq (2*s) i = seq (i+1)) ∧
      (∀ i ≤ L, ¬ q ∣ genProd (2*s) (k+1+i) + 1) ∧
      (∀ i : Fin L, (genSeq (2*s) (k+1+i.val) : ZMod q) = (v i).val) ∧
      genSeq (2*s) (k+(L+1)+1) = q := by
  obtain ⟨k,hk,h⟩ := RecordSteering.if_missed hm N B
  refine ⟨k,hk,?_⟩
  intro L hL v
  obtain ⟨x,hx,hs⟩ := safe_raw hL v
  obtain ⟨s,hp,hB,hq,hag,he,_,hw,hcap⟩ := h (L+1) x hx
  have hw' (i : ℕ) (hi : i ≤ L) : (genProd (2*s) (k+1+i) : ZMod q) = x i := by
    rw [show k+1+i = k+i+1 by omega, hw _ (by omega)]
  refine ⟨s,hp,hB,hq,hag,he,?_,?_,hcap⟩
  · intro i hi
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_one, hw' _ hi,
      ← eq_neg_iff_add_eq_zero]
    exact (hx _ (by omega)).2
  intro i
  have ht := hw' (i.val+1) i.isLt
  rw [← Nat.add_assoc, genProd_succ, Nat.cast_mul, hw' _ i.isLt.le, hs] at ht
  exact mul_left_cancel₀ (hx _ (by omega)).1 ht

/-! ## Pair counts on the original orbit, including all hits -/

/-- Either the intervening product returns to one or the two accumulators
sum to minus one. Both tests are symmetric in the endpoints. -/
def Match (q i j : ℕ) : Prop :=
  window (min i j) (max i j - min i j) ≡ 1 [MOD q] ∨ q ∣ prod i + prod j + 1

/-- Count ordered pairs with distinct indices. -/
noncomputable def pairs (q : ℕ) (S : Finset ℕ) : ℕ :=
  ∑ i ∈ S, (S.filter fun j => j ≠ i ∧ Match q i j).card

private def foldAt (q i : ℕ) : ZMod q :=
  (prod i : ZMod q) * ((prod i : ZMod q) + 1)

private theorem match_of_eq_of_le {i j : ℕ} (ht : i ≤ j) (hi : ¬ InBag i q)
    (he : foldAt q i = foldAt q j) : Match q i j := by
  have hh : ((prod i : ZMod q) - prod j) * ((prod i : ZMod q) + prod j + 1) = 0 := by
    unfold foldAt at he
    linear_combination he
  rcases mul_eq_zero.mp hh with h|h
  · left
    rw [min_eq_left ht,max_eq_right ht,← ZMod.natCast_eq_natCast_iff,Nat.cast_one]
    apply mul_left_cancel₀ (mt inBag_iff_zero.mpr hi)
    rw [mul_one, ← Nat.cast_mul,window_spec, Nat.add_sub_of_le ht]
    exact (sub_eq_zero.mp h).symm
  right
  rwa [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_add, Nat.cast_one]

private theorem match_of_eq {i j : ℕ} (hi : ¬ InBag i q) (hj : ¬ InBag j q)
    (he : foldAt q i = foldAt q j) : Match q i j := by
  rcases le_total i j with ht|ht
  · exact match_of_eq_of_le ht hi he
  rw [Match, min_comm, max_comm, add_comm (prod i)]
  exact match_of_eq_of_le ht hj he.symm

/-- The extra image value zero allows arbitrary samples, even at shielded hits. -/
theorem pairs_bound (S : Finset ℕ) (hm : ∀ i ∈ S, ¬ InBag i q) :
    S.card ^ 2 ≤ ((q-1)/2+1) * (pairs q S + S.card) := by
  let T := insert (0 : ZMod q) (targets q)
  have ht : T.card ≤ (q-1)/2+1 := by
    exact (card_insert_le _ _).trans (Nat.add_le_add_right (card_targets q) 1)
  have hm' : ∀ i ∈ S, foldAt q i ∈ T := by
    intro i _
    by_cases hz : foldAt q i = 0
    · exact mem_insert.mpr (.inl hz)
    exact mem_insert.mpr (.inr (mem_erase.mpr ⟨hz,mem_image.mpr ⟨_,mem_univ _,rfl⟩⟩))
  let m (z : ZMod q) := (S.filter fun i => foldAt q i = z).card
  have hsum : ∑ z ∈ T, m z = S.card := by
    unfold m
    rw [sum_card_fiberwise_eq_card_filter, filter_true_of_mem hm']
  have hs := sum_mul_sq_le_sq_mul_sq T (fun _ => (1 : ℕ)) m
  simp only [one_mul, one_pow, sum_const, smul_eq_mul, mul_one, hsum] at hs
  refine hs.trans (Nat.mul_le_mul ht ?_)
  calc
    ∑ z ∈ T, m z ^ 2 = ∑ i ∈ S, m (foldAt q i) := by
      rw [← sum_fiberwise_of_maps_to' hm' m]
      apply sum_congr rfl
      intro z _
      rw [sum_const, smul_eq_mul, sq]
    _ ≤ ∑ i ∈ S, ((S.filter fun j => j ≠ i ∧ Match q i j).card + 1) := by
      refine sum_le_sum fun i hi => ?_
      apply le_trans _ (card_insert_le i _)
      apply card_le_card
      intro j hj
      obtain ⟨hj,he⟩ := mem_filter.mp hj
      by_cases hji : j = i
      · exact mem_insert.mpr (.inl hji)
      exact mem_insert.mpr (.inr (mem_filter.mpr ⟨hj,hji,
        match_of_eq (hm i hi) (hm j hj) he.symm⟩))
    _ = pairs q S + S.card := by simp [sum_add_distrib, pairs]

/-- At every 2(q+1) sampled stages before capture there are at least
three ordered off-diagonal matches per sampled stage on average. -/
theorem three_matches (S : Finset ℕ) (hS : S.card = 2*(q+1))
    (hm : ∀ i ∈ S, ¬ InBag i q) : 3*S.card ≤ pairs q S := by
  have h := pairs_bound S hm
  have hc : 4*((q-1)/2+1) ≤ S.card := by have := (Fact.out : q.Prime).two_le; omega
  apply Nat.le_of_mul_le_mul_left _ (show 0 < (q-1)/2+1 by omega)
  rw [sq] at h
  have hh := (Nat.mul_le_mul_right S.card hc).trans h
  nlinarith only [hh]

/-- After capture only the ordinary return of the intervening product matters. -/
theorem match_after {i j : ℕ} (hi : InBag i q) (hj : InBag j q) :
    Match q i j ↔ window (min i j) (max i j - min i j) ≡ 1 [MOD q] := by
  have hno : ¬ q ∣ prod i + prod j + 1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_add, Nat.cast_one,
      inBag_iff_zero.mp hi, inBag_iff_zero.mp hj]
    simp
  exact or_iff_left hno

/-- One finite test at each prime above 3. At 2 and 3 there are too
few units even after capture. These two primes are already known. -/
def SparseMatches : Prop := ∀ q : ℕ, q.Prime → 3 < q → ∃ n : ℕ,
  let S := Ico n (n+2*(q+1))
  pairs q S < 3*S.card

theorem mullin_of_sparseMatches (h : SparseMatches) : MullinConjecture := by
  intro q hq
  have hp := (isPrime_iff_natPrime _).mp hq
  let : Fact q.Prime := ⟨hp⟩
  rcases le_or_gt q 3 with hq'|hq'
  · have := hp.two_le
    rcases (show q = 2 ∨ q = 3 by omega) with rfl|rfl
    · exact ⟨0,seq_zero⟩
    · exact ⟨1,seq_one⟩
  obtain ⟨n,hn⟩ := h q hp hq'
  by_contra! hmiss
  exact hn.not_ge (three_matches _ (by rw [Nat.card_Ico]; omega)
    (fun _ _ ⟨k,_,he⟩ => hmiss k he))

/-! ## Simultaneous tests at a finite set of primes -/

/-- Residue vectors of the *same* integer values in all coordinates.
Only those with no zero coordinate contribute. -/
noncomputable def grid (F : Finset ℕ) (n : ℕ) (S : Finset ℕ) :
    Finset (∀ r : ↥F, ZMod r.val) :=
  (S.image (fun i (r : ↥F) => (value n i : ZMod r.val))).filter (fun x => ∀ r, x r ≠ 0)

/-- Each prime absent at the start costs at least a factor two,
irrespective of its size or of subsequent captures. -/
theorem grid_bound (F : Finset ℕ) (hf : ∀ r ∈ F, Nat.Prime r) (n : ℕ) (S : Finset ℕ) :
    2 ^ (F.filter fun r => ¬ InBag n r).card * (grid F n S).card ≤
      ∏ r ∈ F, (r-1) := by
  have hs : grid F n S ⊆ Fintype.piFinset (fun r : ↥F => seen r.val n S) := by
    intro x hx
    obtain ⟨hx,hu⟩ := mem_filter.mp hx
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hx
    exact Fintype.mem_piFinset.mpr fun r =>
      mem_erase.mpr ⟨hu r,mem_image_of_mem _ hk⟩
  have hcard := card_le_card hs
  rw [Fintype.card_piFinset] at hcard
  have hm : (grid F n S).card ≤ ∏ r ∈ F, (seen r n S).card := by
    rw [← Finset.prod_attach]
    exact hcard
  apply (Nat.mul_le_mul_left _ hm).trans
  rw [← prod_const, prod_filter, ← prod_mul_distrib]
  apply Finset.prod_le_prod
  intro r hr
  let : Fact r.Prime := ⟨hf _ hr⟩
  by_cases h : ¬ InBag n r
  · rw [ite_eq_left h]
    have := half_bound h S
    omega
  rw [ite_eq_right h,one_mul]
  have hsub : seen r n S ⊆ (univ : Finset (ZMod r)).erase 0 :=
    fun z hz => mem_erase.mpr ⟨(mem_erase.mp hz).1,mem_univ z⟩
  apply (card_le_card hsub).trans
  rw [card_erase_of_mem (mem_univ _),card_univ,ZMod.card]

/-- At some common start and for a finite set of primes containing
any prescribed finite list, more than a 2^(-b) fraction of the
nonzero residue vectors occurs. This is an open hypothesis. -/
def Coverage (b : ℕ) : Prop :=
  ∀ F : Finset ℕ, (∀ r ∈ F, Nat.Prime r) →
    ∃ (G : Finset ℕ) (n : ℕ) (S : Finset ℕ), F ⊆ G ∧ (∀ r ∈ G, Nat.Prime r) ∧
      (∏ r ∈ G, (r-1)) < 2 ^ b * (grid G n S).card

/-- A bound for every finite subset of permanently missed primes. -/
theorem missing_lt {b : ℕ} (h : Coverage b) (F : Finset ℕ)
    (hf : (F : Set ℕ) ⊆ MissingPrimes) : F.card < b := by
  obtain ⟨G,n,S,hfg,hg,hh⟩ := h F (fun _ hr => (hf hr).1)
  have hsub : F ⊆ G.filter fun r => ¬ InBag n r := by
    intro r hr
    exact mem_filter.mpr ⟨hfg hr,fun ⟨i,_,he⟩ => (hf hr).2 i he⟩
  by_contra! hle
  have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) (hle.trans (card_le_card hsub))
  exact hh.not_ge ((Nat.mul_le_mul_right _ hpow).trans (grid_bound G hg n S))

theorem finite_of_coverage {b : ℕ} (h : Coverage b) : MissingFinite := by
  by_contra hi
  obtain ⟨F,hF,hb⟩ := Set.Infinite.exists_subset_card_eq (s := MissingPrimes) hi b
  exact (missing_lt h F hF).ne hb

theorem mullin_of_coverage (h : Coverage 1) : MullinConjecture := by
  intro q hq
  by_contra! hmiss
  have hf : (↑({q} : Finset ℕ) : Set ℕ) ⊆ MissingPrimes := by
    intro r hr
    obtain rfl : r = q := mem_singleton.mp hr
    exact ⟨(isPrime_iff_natPrime _).mp hq,hmiss⟩
  simpa using missing_lt h {q} hf

end QuadraticWindows
