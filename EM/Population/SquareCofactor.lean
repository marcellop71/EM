import EM.Population.SecondChance
import EM.Population.WeakMullin
import EM.Population.MultiplierPowers

/-!
# Square discarded cofactors on the Euclid–Mullin orbit

If E_n = p s² then p is a nonzero square modulo every earlier odd multiplier.
This gives a sieve in which the moduli come from the orbit itself. Products of three
later primes are distinct for distinct triples. A second moment over *integers*
counts how many of these products can satisfy all the earlier quadratic tests.

* `reciprocal_summable` and `rd_iff_passed` isolate the stages that can support
  divergence of the reciprocal sum.
* `twice_head_le`, `capture_branch` and `skipped_eventually` use the negative
  Jacobi symbol of -3 modulo (p + 3t²)/2 for odd t.
* `capture_return` gives a necessary condition for MC at every head capture
  after stage zero. `chain_divergence` gives another consequence of divergence.

See `docs/analysis/square_cofactor_2026-12-17.md` for the argument and its limits.
-/

open Finset Mullin EuclidClasses QuadraticStep HeadDynamics

namespace SquareCofactor

/-- Each square cofactor gives a positive Legendre symbol at every earlier odd prime. -/
theorem earlier_square {i j : ℕ} (hij : i < j) (hs : IsSquare (cofactor j)) :
    jacobiSym (seq (j+1) : ℤ) (seq (i+1)) = 1 := by
  let r := seq (i+1)
  have hr := seq_nat_prime (i+1)
  let : Fact r.Prime := ⟨hr⟩
  have he : (seq (j+1) : ZMod r) * (cofactor j : ZMod r) = 1 := by
    rw [← Nat.cast_mul, seq_mul_cofactor, Nat.cast_add, Nat.cast_one,
      (ZMod.natCast_eq_zero_iff _ _).mpr (seq_dvd_prod _ _ hij), zero_add]
  obtain ⟨s, hs⟩ := hs
  rw [hs, Nat.cast_mul] at he
  have hn : (seq (j+1) : ZMod r) ≠ 0 := left_ne_zero_of_mul_eq_one he
  rw [← jacobiSym.legendreSym.to_jacobiSym r, legendreSym.eq_one_iff' r hn]
  refine ⟨(seq (j+1) : ZMod r) * (s : ZMod r), ?_⟩
  linear_combination -(seq (j+1) : ZMod r) * he

/-- Every later multiplier in this family is a square modulo each earlier one. -/
def PositivePairs (P : ℕ → Prop) : Prop :=
  ∀ i j, i < j → P i → P j → jacobiSym (seq (j+1) : ℤ) (seq (i+1)) = 1

section
variable {P : ℕ → Prop}

private theorem restricted (hP : PositivePairs P) :
    ∀ i, P i → MultiplierPowers.Restricted .later P i := by
  intro i hi
  let p := seq (i+1)
  have hp : p.Prime := seq_nat_prime _
  let : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by
    intro he
    have := seq_injective _ 0 (he.trans seq_zero.symm : seq (i+1) = seq 0)
    omega
  have ho : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  have hp' : 2 ≤ p := hp.two_le
  refine ⟨p/2, by omega, show p/2 < p-1 by omega, ?_⟩
  intro j hij hj
  have h : jacobiSym (seq (j+1) : ℤ) p = 1 := hP i j hij hi hj
  rw [← jacobiSym.legendreSym.to_jacobiSym] at h
  have he := legendreSym.eq_pow p (seq (j+1) : ℤ)
  rw [h,Int.cast_one,Int.cast_natCast] at he
  exact he.symm

/-- Count by multiplier size, with no restriction on when these primes occur. -/
theorem count_positive (hP : PositivePairs P) (S : Finset ℕ) {X m : ℕ} (hm : 4 ≤ m)
    (hs : ∀ i ∈ S, P i ∧ seq (i+1) < X) (hsize : 2*m ≤ S.card) :
    m^4 ≤ 48 * X^3 := MultiplierPowers.count (restricted hP) S hm hs hsize

/-- A family with only positive pairs has finite reciprocal mass. -/
theorem positive_summable [DecidablePred P] (hP : PositivePairs P) :
    Summable (fun n => if P n then (1 : ℝ) / seq (n+1) else 0) :=
  MultiplierPowers.summable (restricted hP)

end

theorem square_pairs : PositivePairs (fun n => IsSquare (cofactor n)) :=
  fun _ _ hij _ hs => earlier_square hij hs

/-- Count by multiplier size, with no restriction on when these primes occur. -/
theorem count_bound (S : Finset ℕ) {X m : ℕ} (hm : 4 ≤ m)
    (hs : ∀ i ∈ S, IsSquare (cofactor i) ∧ seq (i+1) < X) (hsize : 2*m ≤ S.card) :
    m^4 ≤ 48 * X^3 := count_positive square_pairs S hm hs hsize

/-- The selected primes with square discarded cofactor have convergent reciprocal sum. -/
theorem reciprocal_summable :
    Summable (fun n => if IsSquare (cofactor n) then (1 : ℝ) / seq (n+1) else 0) :=
  positive_summable square_pairs

/-- The exponent in a prime-power Euclid number is odd. -/
theorem primePower_sq {n : ℕ} (h : IsPrimePow (prod n + 1)) : IsSquare (cofactor n) := by
  obtain ⟨p, k, hp, _, he⟩ := (isPrimePow_nat_iff _).mp h
  have hd := seq_succ_dvd_euclid n
  rw [← he] at hd
  have heq : seq (n+1) = p :=
    (hp.eq_one_or_self_of_dvd _ ((seq_nat_prime _).dvd_of_dvd_pow hd)).resolve_left
      (seq_nat_prime _).ne_one
  rcases Nat.even_or_odd k with ⟨t, ht⟩ | ⟨t, ht⟩
  · rw [ht, pow_add] at he
    have h4 := euclid_mod_four n
    rw [← he, Nat.mul_mod] at h4
    have hlt := Nat.mod_lt (p^t) (by decide : 0 < 4)
    interval_cases p^t % 4 <;> norm_num at h4
  · refine ⟨p^t, ?_⟩
    apply Nat.eq_of_mul_eq_mul_left (seq_nat_prime (n+1)).pos
    rw [seq_mul_cofactor, heq, ← he, ht, pow_succ, two_mul, pow_add, mul_comm]

open scoped Classical

/-- All divergence must already come from any family covering nonsquare cofactors. -/
theorem rd_iff (P : ℕ → Prop) [DecidablePred P]
    (h : ∀ n, ¬ P n → IsSquare (cofactor n)) :
    ReciprocalDivergence ↔
      ¬ Summable (fun n => if P n then (1 : ℝ) / seq (n+1) else 0) := by
  unfold ReciprocalDivergence
  rw [← summable_nat_add_iff (f := fun n => (1 : ℝ) / seq n) 1]
  apply not_congr
  constructor
  · intro hs
    refine Summable.of_nonneg_of_le (fun i => ?_) (fun i => ?_) hs <;>
      split <;> first | exact le_rfl | positivity
  intro hs
  have ht : Summable (fun n => if P n then 0 else (1 : ℝ) / seq (n+1)) := by
    refine Summable.of_nonneg_of_le (fun i => ?_) (fun i => ?_) reciprocal_summable
    · split <;> positivity
    · by_cases hi : P i
      · rw [ite_eq_left hi]; split <;> positivity
      · rw [ite_eq_right hi, ite_eq_left (h i hi)]
  exact (hs.add ht).congr (by intro i; by_cases hi : P i <;> simp [hi])

/-- Divergence is equivalent to divergence restricted to genuine branching stages. -/
theorem rd_iff_branch :
    ReciprocalDivergence ↔ ¬ Summable (fun n => if (prod n + 1).primeFactors.Nontrivial
      then (1 : ℝ) / seq (n+1) else 0) := by
  apply rd_iff
  intro n hn
  apply primePower_sq
  by_contra hp
  exact hn ((Nat.not_isPrimePow_iff_nontrivial_of_two_le
    (by have := prod_ge_two n; omega : 2 ≤ prod n + 1)).mp hp)

/-- A negative Jacobi symbol at an odd modulus detects a missing prime. -/
theorem head_le_of_negative {n d : ℕ} (hs : IsSquare (cofactor n)) (ho : d % 2 = 1)
    (hj : jacobiSym (seq (n+1) : ℤ) d = -1) : head n ≤ d := by
  obtain ⟨r, hr, hd, hneg⟩ := jacobiSym.eq_neg_one_at_prime_divisor_of_eq_neg_one hj
  apply le_trans _ (Nat.le_of_dvd (by omega : 0 < d) hd)
  apply head_le
  refine ⟨hr, ?_⟩
  rintro ⟨i, hi, rfl⟩
  cases i with
  | zero =>
    rw [seq_zero] at hd
    omega
  | succ i =>
    have := earlier_square (show i < n by omega) hs
    omega

private theorem residues {n : ℕ} (hn : 1 ≤ n) (hs : IsSquare (cofactor n)) :
    seq (n+1) % 4 = 3 ∧ seq (n+1) % 3 = 1 := by
  obtain ⟨s, hs⟩ := hs
  have h4 := euclid_mod_four n
  have h3 := euclid_mod_three hn
  rw [← seq_mul_cofactor n, hs, Nat.mul_mod, Nat.mul_mod s] at h4 h3
  constructor
  · have := Nat.mod_lt s (by decide : 0 < 4)
    interval_cases s % 4 <;> norm_num at h4 <;> omega
  · have := Nat.mod_lt s (by decide : 0 < 3)
    interval_cases s % 3 <;> norm_num at h3 <;> omega

/-- At square-cofactor stages after stage zero the multiplier overshoots the head. -/
theorem twice_head_le {n : ℕ} (hn : 1 ≤ n) (hs : IsSquare (cofactor n)) :
    2 * head n ≤ seq (n+1) + 3 := by
  obtain ⟨h4,h3⟩ := residues hn hs
  let d := (seq (n+1) + 3) / 2
  have he : seq (n+1) + 3 = 2*d := by unfold d; omega
  have ho : d % 2 = 1 := by omega
  have hj : jacobiSym (seq (n+1) : ℤ) d = jacobiSym (-3) d := by
    apply jacobiSym.mod_left'
    have h : (seq (n+1) : ℤ) = -3 + 2 * (d : ℤ) := by omega
    rw [h, Int.add_mul_emod_self_right]
  rw [UniformFreezing.jacobiSym_neg_one_mod_four (by decide : (-3 : ℤ) < 0)
    (by decide) ho, show (-3 : ℤ).natAbs = 3 by decide,
    UniformFreezing.jacobiSym_two_mod_three (by omega)] at hj
  have := head_le_of_negative hs ho hj
  omega

/-- Every head capture after stage zero has a nonsquare discarded cofactor. -/
theorem capture_nonsquare {n : ℕ} (hn : 1 ≤ n) (hc : seq (n+1) = head n) :
    ¬ IsSquare (cofactor n) := by
  intro hs
  have := twice_head_le hn hs
  have := (residues hn hs).2
  have := (seq_nat_prime (n+1)).two_le
  omega

/-- At every such capture at least one *different* prime is passed over. -/
theorem capture_branch {n : ℕ} (hn : 1 ≤ n) (hc : seq (n+1) = head n) :
    (prod n + 1).primeFactors.Nontrivial :=
  (Nat.not_isPrimePow_iff_nontrivial_of_two_le
    (by have := prod_ge_two n; omega : 2 ≤ prod n + 1)).mp
      (fun h => capture_nonsquare hn hc (primePower_sq h))

/-- Each sufficiently small odd t yields a passed-over prime below the multiplier.
It divides p + 3t² and is a nonresidue modulus for -3. -/
theorem smaller_missing {n t : ℕ} (hn : 1 ≤ n) (hs : IsSquare (cofactor n))
    (ht : t % 2 = 1) (hlt : 3*t^2 < seq (n+1)) :
    ∃ r, Missing n r ∧ r < seq (n+1) ∧ r ∣ seq (n+1) + 3*t^2 ∧ jacobiSym (-3) r = -1 := by
  let p := seq (n+1)
  obtain ⟨h4,h3⟩ := residues hn hs
  have ht4 : t^2 % 4 = 1 := by
    rw [Nat.pow_mod]
    have := Nat.mod_lt t (by decide : 0 < 4)
    rcases (show t % 4 = 1 ∨ t % 4 = 3 by omega) with h|h <;> rw [h]
  let d := (p + 3*t^2) / 2
  have he : p + 3*t^2 = 2*d := by unfold d p; omega
  have ho : d % 2 = 1 := by unfold p at he; omega
  have hd3 : d % 3 = 2 := by unfold p at he; omega
  have hj : jacobiSym (-3) d = -1 := by
    rw [UniformFreezing.jacobiSym_neg_one_mod_four (by decide : (-3 : ℤ) < 0)
      (by decide) ho, show (-3 : ℤ).natAbs = 3 by decide,
      UniformFreezing.jacobiSym_two_mod_three hd3]
  obtain ⟨r, hr, hd, hneg⟩ := jacobiSym.eq_neg_one_at_prime_divisor_of_eq_neg_one hj
  have hrle := Nat.le_of_dvd (by omega : 0 < d) hd
  have hrp : r < p := by unfold p at *; omega
  have hdv : r ∣ p + 3*t^2 := he.symm ▸ dvd_mul_of_dvd_right hd 2
  refine ⟨r, ⟨hr, ?_⟩, hrp, hdv, hneg⟩
  rintro ⟨i, hi, rfl⟩
  cases i with
  | zero => rw [seq_zero] at hd; omega
  | succ i =>
    have hp : jacobiSym (p : ℤ) (seq (i+1)) = 1 := earlier_square (by omega : i < n) hs
    have hh : jacobiSym (p : ℤ) (seq (i+1)) =
        jacobiSym (-3 * (t : ℤ)^2) (seq (i+1)) := by
      apply jacobiSym.mod_left'
      apply Int.modEq_iff_dvd.mpr
      rw [show -3 * (t : ℤ)^2 - p = -((p : ℤ) + 3*t^2) by ring, dvd_neg]
      exact_mod_cast hdv
    rw [hp, jacobiSym.mul_left, hneg, jacobiSym.pow_left] at hh
    nlinarith [sq_nonneg (jacobiSym (t : ℤ) (seq (i+1)))]

private theorem distinct_test {p r s t L : ℕ} (hr : r.Prime) (hr3 : r ≠ 3)
    (hL : ¬ r ∣ L) (hs : r ∣ p + 3*(L*s)^2) (ht : r ∣ p + 3*(L*t)^2)
    (hst : s < t) (hsmall : t+s < r) : False := by
  have hd := Nat.dvd_sub ht hs
  rw [show p + 3*(L*t)^2 - (p + 3*(L*s)^2) = 3*(L^2*((t-s)*(t+s))) by
    have hh : p + 3*(L*t)^2 = p + 3*(L*s)^2 + 3*(L^2*((t-s)*(t+s))) := by
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hst.le
      rw [hk, Nat.add_sub_cancel_left]
      ring
    omega] at hd
  rcases hr.dvd_mul.mp hd with h|h
  · exact hr3 ((Nat.prime_three.eq_one_or_self_of_dvd _ h).resolve_left hr.ne_one)
  rcases hr.dvd_mul.mp h with h|h
  · exact hL (hr.dvd_of_dvd_pow h)
  rcases hr.dvd_mul.mp h with h|h <;> have := Nat.le_of_dvd (by omega) h <;> omega

/-- Smaller primes outside the bag at which -3 is a nonsquare. -/
noncomputable def skipped (n : ℕ) : Finset ℕ :=
  (range (seq (n+1))).filter fun r => Missing n r ∧ jacobiSym (-3) r = -1

/-- The factor L excludes small possible common divisors of the tests. -/
theorem skipped_scaled {n k L : ℕ} (hn : 1 ≤ n) (hs : IsSquare (cofactor n))
    (hL : Odd L) (hk : ∀ r, Missing n r → r < 4*k → r ∣ L)
    (hp : 12*(L*k)^2 ≤ seq (n+1)) : k ≤ (skipped n).card := by
  have hw (i : Fin k) := smaller_missing hn hs (t := L*(2*i.val+1))
    (Nat.odd_iff.mp (hL.mul (show Odd (2*i.val+1) from ⟨_,rfl⟩)))
    (by
      have hh := Nat.mul_lt_mul_of_pos_left (show 2*i.val+1 < 2*k by omega)
        (show 0 < L by have := Nat.odd_iff.mp hL; omega)
      have := Nat.pow_lt_pow_left hh (by decide : 2 ≠ 0)
      nlinarith)
  choose f hf using hw
  have inj : Function.Injective f := by
    have aux (i j : Fin k) (h : i < j) (he : f i = f j) : False := by
      have h3 : f i ≠ 3 := by
        intro h3
        have hno := (hf i).1.2
        apply hno
        exact ⟨1, hn, by rw [h3, seq_one]⟩
      have hnd : ¬ f i ∣ L := by
        intro hd
        have hprod := dvd_mul_of_dvd_right
          (dvd_pow (dvd_mul_of_dvd_left hd (2*i.val+1)) (by decide : 2 ≠ 0)) 3
        have hdv := (Nat.dvd_add_left hprod).mp (hf i).2.2.1
        exact (hf i).2.1.ne (((seq_nat_prime _).eq_one_or_self_of_dvd _ hdv).resolve_left
          (hf i).1.1.ne_one)
      have hl : 4*k ≤ f i := le_of_not_gt (fun h => hnd (hk _ (hf i).1 h))
      have hij : i.val < j.val := h
      exact distinct_test (hf i).1.1 h3 hnd (hf i).2.2.1 (he.symm ▸ (hf j).2.2.1)
        (by omega) (by omega)
    intro i j he
    rcases lt_trichotomy i j with h|h|h
    · exact (aux i j h he).elim
    · exact h
    · exact (aux j i h he.symm).elim
  rw [← Fintype.card_fin k, ← card_univ, ← card_image_of_injective _ inj]
  refine card_le_card ?_
  intro r hr
  obtain ⟨i, _, rfl⟩ := mem_image.mp hr
  exact mem_filter.mpr ⟨mem_range.mpr (hf i).2.1, (hf i).1, (hf i).2.2.2⟩

/-- At least k smaller primes are still missing if 4k ≤ h and 12k² ≤ p. -/
theorem skipped_count {n k : ℕ} (hn : 1 ≤ n) (hs : IsSquare (cofactor n))
    (hk : 4*k ≤ head n) (hp : 12*k^2 ≤ seq (n+1)) : k ≤ (skipped n).card :=
  skipped_scaled hn hs odd_one (fun _ hr h => False.elim
    ((not_lt_of_ge (hk.trans (head_le hr))) h)) (by simpa using hp)

/-- Even if the head stabilizes, square-cofactor stages eventually skip arbitrarily
many smaller primes, all with negative Jacobi symbol for -3. -/
theorem skipped_eventually (k : ℕ) :
    ∃ N, ∀ n ≥ N, IsSquare (cofactor n) → k ≤ (skipped n).card := by
  let L := ∏ i ∈ range (4*k), (2*i+1)
  have ho : Odd L := Finset.prod_induction _ Odd (fun _ _ => Odd.mul) odd_one
    (fun i _ => ⟨i,rfl⟩)
  obtain ⟨N, hN⟩ := SecondChances.exists_stage_no_hit (Set.finite_Iic (12*(L*k)^2))
  refine ⟨N+1, fun n hn hs => skipped_scaled (by omega) hs ho ?_ ?_⟩
  · intro r hr hrk
    have hne : r ≠ 2 := fun h => hr.2 ⟨0, Nat.zero_le _, seq_zero.trans h.symm⟩
    obtain ⟨i,hi⟩ := hr.1.odd_of_ne_two hne
    rw [hi]
    exact dvd_prod_of_mem (fun j => 2*j+1) (mem_range.mpr (by omega : i < 4*k))
  · by_contra! h
    exact hN n (by omega) _ (Set.mem_Iic.mpr h.le) (seq_nat_prime _) (seq_succ_dvd_euclid n)

/-- A larger prime dividing the squarefree part of the discarded cofactor. -/
def Passed (n r : ℕ) : Prop :=
  r.Prime ∧ seq (n+1) < r ∧ ∃ a b : ℕ, a^2 * b = cofactor n ∧ Squarefree b ∧ r ∣ b

theorem Passed.dvd {n r : ℕ} (h : Passed n r) : r ∣ prod n + 1 := by
  obtain ⟨_, _, a, b, he, _, hd⟩ := h
  rw [← seq_mul_cofactor, ← he]
  exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hd _) _

/-- A nonsquare cofactor cannot have squarefree part equal to the selected prime,
since the whole Euclid number is 3 modulo 4. -/
theorem exists_passed {n : ℕ} (hs : ¬ IsSquare (cofactor n)) : ∃ r, Passed n r := by
  obtain ⟨b,a,_,_,he,hb⟩ := Nat.sq_mul_squarefree_of_pos (cofactor_pos n)
  have h1 : b ≠ 1 := by
    rintro rfl
    exact hs ⟨a, by rw [← he, mul_one, sq]⟩
  have hp : b ≠ seq (n+1) := by
    intro h
    have hu : prod n + 1 = (seq (n+1)*a)^2 := by rw [← seq_mul_cofactor, ← he,h]; ring
    have h4 := euclid_mod_four n
    rw [hu, Nat.pow_mod] at h4
    have := Nat.mod_lt (seq (n+1)*a) (by decide : 0 < 4)
    interval_cases (seq (n+1)*a) % 4 <;> norm_num at h4
  have hw : ∃ r, r.Prime ∧ r ∣ b ∧ r ≠ seq (n+1) := by
    obtain ⟨r, hr, hd⟩ := Nat.exists_prime_and_dvd h1
    by_cases h : r = seq (n+1)
    · obtain ⟨u,hu⟩ := hd
      obtain ⟨s, hsp, hsu⟩ := Nat.exists_prime_and_dvd (show u ≠ 1 by
        intro h1'; apply hp; rw [hu,h1',mul_one,h])
      refine ⟨s,hsp,hu.symm ▸ dvd_mul_of_dvd_right hsu r,?_⟩
      intro heq
      apply Nat.squarefree_iff_prime_squarefree.mp hb r hr
      rw [hu]
      exact Nat.mul_dvd_mul_left r (by rwa [h, ← heq])
    exact ⟨r,hr,hd,h⟩
  obtain ⟨r,hr,hd,hne⟩ := hw
  have hdv : r ∣ prod n + 1 := by
    rw [← seq_mul_cofactor, ← he]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hd _) _
  refine ⟨r, hr, lt_of_le_of_ne ?_ hne.symm, a,b,he,hb,hd⟩
  rw [seq_succ]
  exact Euclid.minFac_min' _ _ (by have := prod_ge_two n; omega) hr.two_le hdv

theorem rd_iff_passed :
    ReciprocalDivergence ↔ ¬ Summable (fun n => if ∃ r, Passed n r
      then (1 : ℝ) / seq (n+1) else 0) := by
  apply rd_iff
  exact fun _ h => of_not_not fun hns => h (exists_passed hns)

/-- Under MC every head capture after stage zero starts a window returning to one
modulo a larger prime occurring with odd multiplicity in that Euclid number. -/
theorem capture_return (hmc : MullinConjecture) {n : ℕ}
    (hn : 1 ≤ n) (hc : seq (n+1) = head n) :
    ∃ r m, Passed n r ∧ n < m ∧ seq (m+1) = r ∧
      ((∏ k ∈ Ioc n m, seq k : ℕ) : ZMod r) = 1 := by
  obtain ⟨r,hr⟩ := exists_passed (capture_nonsquare hn hc)
  obtain ⟨j, rfl⟩ := hmc r ((MullinGroup.isPrime_iff_natPrime _).mpr hr.1)
  have hj : n < j := SecondChances.lt_of_mem_hittingSet_captured hr.dvd
  have hne : n+1 ≠ j := fun he => hr.2.1.ne (congrArg seq he)
  have hm : n < j-1 := by omega
  have he : seq (j-1+1) = seq j := by rw [show j-1+1 = j by omega]
  refine ⟨seq j, j-1, hr, hm, he, (dvd_euclid_iff_prod_mul_eq_one hr.dvd hm.le).mp ?_⟩
  exact he ▸ seq_succ_dvd_euclid (j-1)

/-- A chronological chain of k nonresidue edges ending at stage j. -/
def Chain : ℕ → ℕ → Prop
  | 0, _ => True
  | k+1, j => ∃ i < j, Chain k i ∧ jacobiSym (seq (j+1) : ℤ) (seq (i+1)) = -1

/-- Every noninitial vertex of such a chain passes over a larger prime. -/
theorem chain_passed {k n : ℕ} (hc : Chain (k+1) n) : ∃ r, Passed n r := by
  obtain ⟨i, hi, _, hneg⟩ := hc
  apply exists_passed
  intro hs
  have := earlier_square hi hs
  omega

/-- For every fixed length, chains of this length account for a divergent
reciprocal sum whenever the original sequence does. -/
theorem chain_divergence (hrd : ReciprocalDivergence) (k : ℕ) :
    ¬ Summable (fun n => if Chain k n then (1 : ℝ) / seq (n+1) else 0) := by
  induction k with
  | zero =>
    unfold ReciprocalDivergence at hrd
    rw [← summable_nat_add_iff (f := fun n => (1 : ℝ) / seq n) 1] at hrd
    simpa [Chain] using hrd
  | succ k ih =>
    let P (n : ℕ) := Chain k n ∧ ¬ Chain (k+1) n
    have hP : PositivePairs P := by
      intro i j hij hi hj
      have hn : seq (j+1) ≠ seq (i+1) := fun he => by
        have := seq_injective _ _ he
        omega
      have hcop := (Nat.coprime_primes (seq_nat_prime _) (seq_nat_prime _)).mpr hn
      rcases jacobiSym.eq_one_or_neg_one (a := (seq (j+1) : ℤ)) (b := seq (i+1))
        (by exact_mod_cast hcop) with h|h
      · exact h
      · exact (hj.2 ⟨i,hij,hi.1,h⟩).elim
    intro hs
    apply ih
    refine Summable.of_nonneg_of_le (fun i => ?_) (fun i => ?_) (hs.add (positive_summable hP))
    · split <;> positivity
    · simp only [P]
      by_cases h : Chain k i <;> by_cases h' : Chain (k+1) i <;>
        simp [h, h']

end SquareCofactor
