import EM.Population.GeometricProducts

/-!
# A simultaneous bound for primes shared across many lengths

For a fixed set S of distinct integers, count the lengths 1 ≤ d ≤ D
for which every member of S is a d-th root of unity modulo p. A prime
counted at many lengths forces many off-diagonal collisions. Sum the
loss over primes by factoring the differences of elements of S.

The bound uses the height of S only once, even though its elements
are raised to powers up to D.
-/

open Finset
open scoped Classical

namespace GeometricSieve

def lengths (D : ℕ) (S : Finset ℕ) (p : ℕ) :=
  (Ioc 0 D).filter fun d => ∀ x ∈ S, (x : ZMod p)^d = 1

def support (S : Finset ℕ) (p : ℕ) :=
  S.image (fun x : ℕ => (x : ZMod p))

def matchPair (p x y : ℕ) : ℕ :=
  if x ≠ y ∧ (x : ZMod p) = (y : ZMod p) then 1 else 0

def offDiag (S : Finset ℕ) (p : ℕ) :=
  ∑ x ∈ S, ∑ y ∈ S, matchPair p x y

/-- All good lengths are multiples of their gcd, and all observed residues
are roots of unity of that degree. -/
theorem frequency (D : ℕ) (S : Finset ℕ) {p : ℕ} (hp : p.Prime) :
    (lengths D S p).card * (support S p).card ≤ D := by
  let : Fact p.Prime := ⟨hp⟩
  let T := lengths D S p
  let e := T.gcd id
  by_cases hn : T.Nonempty
  · obtain ⟨d,hd⟩ := hn
    have hg (j : ℕ) (hj : j ∈ T) : e ∣ j := gcd_dvd hj
    have he := Nat.pos_of_dvd_of_pos (hg d hd) (mem_Ioc.mp (mem_filter.mp hd).1).1
    have ht : T ⊆ (Ioc 0 D).filter (fun j => e ∣ j) :=
      fun j hj => mem_filter.mpr ⟨(mem_filter.mp hj).1,hg j hj⟩
    have hs : support S p ⊆ Polynomial.nthRootsFinset e (1 : ZMod p) := by
      intro z hz
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
      apply (Polynomial.mem_nthRootsFinset he _).mpr
      apply orderOf_dvd_iff_pow_eq_one.mp
      exact Finset.dvd_gcd (s := T) (f := id) fun j hj => orderOf_dvd_iff_pow_eq_one.mpr ((mem_filter.mp hj).2 x hx)
    rw [Polynomial.nthRootsFinset_def] at hs
    have hcard := (card_le_card hs).trans ((Multiset.toFinset_card_le _).trans
      (Polynomial.card_nthRoots e (1 : ZMod p)))
    have hh := Nat.mul_le_mul (card_le_card ht) hcard
    rw [Nat.Ioc_filter_dvd_card_eq_div] at hh
    exact hh.trans (Nat.div_mul_le_self D e)
  change T.card * _ ≤ _
  simp [not_nonempty_iff_eq_empty.mp hn]

theorem collisions (S : Finset ℕ) (p : ℕ) :
    S.card ^ 2 ≤ (support S p).card * (offDiag S p + S.card) := by
  let f (x : ℕ) := (x : ZMod p)
  let m (z : ZMod p) := (S.filter fun y => f y = z).card
  have hm (x : ℕ) (hx : x ∈ S) : f x ∈ support S p := mem_image_of_mem f hx
  have ht : ∑ z ∈ support S p, m z = S.card :=
    (card_eq_sum_card_fiberwise (f := f) hm).symm
  have he : ∑ z ∈ support S p, m z ^ 2 = offDiag S p + S.card := by
    calc
      _ = ∑ z ∈ support S p, ∑ _x ∈ S with f _x = z, m z := by
        simp only [sum_const,smul_eq_mul,sq,m]
      _ = ∑ x ∈ S, m (f x) := sum_fiberwise_of_maps_to' hm m
      _ = ∑ x ∈ S, ((∑ y ∈ S, matchPair p x y) + 1) := by
        apply sum_congr rfl
        intro x hx
        have h : (∑ y ∈ S, if x = y then 1 else 0 : ℕ) = 1 := by simp [hx]
        rw [← h,← sum_add_distrib]
        unfold m
        rw [card_filter]
        apply sum_congr rfl
        intro y _
        by_cases hxy : x = y
        · simp [hxy,matchPair]
        simp [matchPair,hxy,f,eq_comm]
      _ = _ := by simp [sum_add_distrib,offDiag]
  have h := sum_mul_sq_le_sq_mul_sq (support S p) (fun _ => (1 : ℕ)) m
  simpa only [one_mul,one_pow,sum_const,smul_eq_mul,mul_one,ht,he] using h

/-- When the sample has at least twice as many elements as there are
lengths, the diagonal accounts for at most half the collisions at
any prime that occurs. -/
theorem local_bound {D : ℕ} {S : Finset ℕ} (hS : 2*D ≤ S.card) {p n : ℕ}
    (hn : n * (support S p).card ≤ D) :
    S.card^2 * n ≤ 2*D * offDiag S p := by
  by_cases h : n = 0
  · simp [h]
  have hb : S.card^2 * n ≤ D * (offDiag S p + S.card) := calc
    _ ≤ (support S p).card * (offDiag S p + S.card) * n :=
      Nat.mul_le_mul_right _ (collisions S p)
    _ = n * (support S p).card * (offDiag S p + S.card) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (hn)
  have hl : 2*D * S.card ≤ S.card^2 * n :=
    (Nat.mul_le_mul_right _ hS).trans (by rw [← sq]; exact Nat.le_mul_of_pos_right _ (by omega))
  rw [Nat.mul_add] at hb
  rw [Nat.mul_assoc] at hl ⊢
  omega

/-- The sum of binary logarithms counts distinct prime factors with
their sizes. Multiplicity within a single difference is unnecessary. -/
theorem factor_bound {P : Finset ℕ} (hp : ∀ p ∈ P, Nat.Prime p)
    {z h : ℕ} (hz : 0 < z) (hu : z ≤ 2^h) (hd : ∀ p ∈ P, p ∣ z) :
    ∑ p ∈ P, Nat.log 2 p ≤ h := by
  have hs : P ⊆ z.primeFactors :=
    fun p h => Nat.mem_primeFactors.mpr ⟨hp p h,hd p h,hz.ne'⟩
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  rw [← prod_pow_eq_pow_sum]
  calc
    _ ≤ ∏ p ∈ P, p := Finset.prod_le_prod fun p h => Nat.pow_log_le_self _ (hp p h).ne_zero
    _ ≤ ∏ p ∈ z.primeFactors, p :=
      prod_le_prod_of_subset_of_one_le hs fun _ h _ => (Nat.mem_primeFactors.mp h).1.one_le
    _ ≤ z := Nat.le_of_dvd hz (Nat.prod_primeFactors_dvd z)
    _ ≤ _ := hu

private theorem pair_bound {P : Finset ℕ} (hp : ∀ p ∈ P, Nat.Prime p)
    {x y h : ℕ} (hx : x ≤ 2^h) (hy : y ≤ 2^h) :
    ∑ p ∈ P, Nat.log 2 p * matchPair p x y ≤ h := by
  by_cases he : x = y
  · simp [matchPair,he]
  let R := P.filter fun p => (x : ZMod p) = (y : ZMod p)
  have hr (p : ℕ) (h : p ∈ R) : p.Prime := hp p (mem_filter.mp h).1
  have hm (p : ℕ) (h : p ∈ R) : x ≡ y [MOD p] :=
    (ZMod.natCast_eq_natCast_iff ..).mp (mem_filter.mp h).2
  have ht : ∑ p ∈ R, Nat.log 2 p ≤ h := by
    rcases lt_or_gt_of_ne he with hh|hh
    · exact factor_bound hr (Nat.sub_pos_of_lt hh) ((Nat.sub_le _ _).trans hy)
        fun p hp => (Nat.modEq_iff_dvd' hh.le).mp (hm p hp)
    exact factor_bound hr (Nat.sub_pos_of_lt hh) ((Nat.sub_le _ _).trans hx)
      fun p hp => (Nat.modEq_iff_dvd' hh.le).mp (hm p hp).symm
  simpa [R,sum_filter,matchPair,he,mul_ite] using ht

/-- Assign a weight to each prime inversely proportional to an upper
bound for the support of the sample at that prime. -/
theorem weighted_sieve {D h : ℕ} {S P : Finset ℕ} (hp : ∀ p ∈ P, Nat.Prime p)
    (hS : 2*D ≤ S.card) (hu : ∀ x ∈ S, x ≤ 2^h)
    (h0 : 0 < D) (f : ℕ → ℕ) (hf : ∀ p ∈ P, f p * (support S p).card ≤ D) :
    ∑ p ∈ P, Nat.log 2 p * f p ≤ 2*D*h := by
  have hb : (∑ p ∈ P, Nat.log 2 p * offDiag S p) ≤ S.card^2 * h := by
    simp only [offDiag,mul_sum]
    rw [sum_comm]
    calc
      _ ≤ ∑ _x ∈ S, ∑ _y ∈ S, h := by
        apply sum_le_sum
        intro x hx
        rw [sum_comm]
        exact sum_le_sum fun y hy => pair_bound hp (hu x hx) (hu y hy)
      _ = _ := by simp [sq,mul_assoc]
  apply Nat.le_of_mul_le_mul_left _ (pow_pos (by omega : 0 < S.card) 2)
  calc
    _ ≤ 2*D * ∑ p ∈ P, Nat.log 2 p * offDiag S p := by
      rw [mul_sum,mul_sum]
      apply sum_le_sum
      intro p h
      rw [mul_left_comm,mul_left_comm (2*D)]
      exact Nat.mul_le_mul_left _ (local_bound hS (hf p h))
    _ ≤ 2*D * (S.card^2 * h) := Nat.mul_le_mul_left _ hb
    _ = _ := by ring

/-- A larger sieve estimate for orders. The weight of all prime-length
incidences is at most twice the height times the number of lengths. -/
theorem sieve {D h : ℕ} {S P : Finset ℕ} (hp : ∀ p ∈ P, Nat.Prime p)
    (hS : 2*D ≤ S.card) (hu : ∀ x ∈ S, x ≤ 2^h) :
    ∑ p ∈ P, Nat.log 2 p * (lengths D S p).card ≤ 2*D*h := by
  by_cases hD : D = 0
  · simp [hD,lengths]
  exact weighted_sieve hp hS hu (by omega) (fun p => (lengths D S p).card) fun p h => frequency D S (hp p h)

/-- A finite family of primes with few distinct reductions of the same
integer sample. The occupied residues may be different at each prime. -/
theorem small_support {D h : ℕ} {S P : Finset ℕ} (hp : ∀ p ∈ P, Nat.Prime p)
    (hS : 2*D ≤ S.card) (hu : ∀ x ∈ S, x ≤ 2^h) (hD : 0 < D)
    (hf : ∀ p ∈ P, (support S p).card ≤ D) : P.card ≤ 2*D*h := by
  refine le_trans ?_ (weighted_sieve hp hS hu hD (fun _ => 1)
    (fun p h => by simpa using hf p h))
  calc
    _ = ∑ _p ∈ P, 1 := by simp
    _ ≤ _ := sum_le_sum fun p h => by rw [mul_one]; exact Nat.log_pos (by decide : 1 < 2) (hp p h).two_le

end GeometricSieve
