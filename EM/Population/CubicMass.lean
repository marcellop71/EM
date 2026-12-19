import EM.Population.CubeCofactor
import EM.Population.MultiplierPowers

/-!
# Reciprocal sums for the cubic obstruction

When the multiplier p is 1 modulo 3, stages with E = p^b x^3 have
a convergent reciprocal sum. This second moment argument is independent
of the PF1 reciprocity input. It applies without a bound on the head.
-/

open Finset Mullin EuclidClasses CubeCofactor MultiplierPowers
open scoped Classical

namespace CubicMass

/-- Only the split primes provide a nontrivial cubic test for later terms. -/
def Exceptional (n : ℕ) : Prop := seq (n+1) % 3 = 1 ∧ Thin n

private theorem restricted (i : ℕ) (hi : Exceptional i) :
    Restricted .later Exceptional i := by
  let r := seq (i+1)
  have hr : r.Prime := seq_nat_prime _
  let : Fact r.Prime := ⟨hr⟩
  have h3 : r % 3 = 1 := hi.1
  have h2 := hr.two_le
  let d := (r-1)/3
  have hd : 3*d = r-1 := by unfold d; omega
  refine ⟨d, by omega, show d < r-1 by omega, ?_⟩
  intro j hij hj
  change i < j at hij
  obtain ⟨e,x,_,he⟩ := hj.2.reduce (by omega)
  have hh : (seq (j+1) : ZMod r)*(x : ZMod r)^3 = 1 := by
    rw [← Nat.cast_pow,← Nat.cast_mul,← he,Nat.cast_pow,Nat.cast_add,
      (ZMod.natCast_eq_zero_iff _ _).mpr (seq_dvd_prod (i+1) j hij),zero_add,Nat.cast_one,one_pow]
  have hx : (x : ZMod r) ≠ 0 := by
    intro hz
    simp [hz] at hh
  have h := congrArg (· ^ d) hh
  rw [mul_pow,← pow_mul,hd,ZMod.pow_card_sub_one_eq_one hx,mul_one,one_pow] at h
  exact h

theorem count_bound (S : Finset ℕ) {X m : ℕ} (hm : 4 ≤ m)
    (hs : ∀ i ∈ S, Exceptional i ∧ seq (i+1) < X) (hsize : 2*m ≤ S.card) :
    m^4 ≤ 48 * X^3 := MultiplierPowers.count restricted S hm hs hsize

theorem reciprocal_summable :
    Summable (fun n => if Exceptional n then (1:ℝ) / seq (n+1) else 0) :=
  MultiplierPowers.summable restricted

/-- A larger factor has odd exponent. For a split multiplier we also
require a larger factor with exponent nonzero modulo three. -/
def Branch (n : ℕ) : Prop :=
  (∃ r, SquareCofactor.Passed n r) ∧ (seq (n+1) % 3 = 1 → ∃ r, Passed n r)

theorem rd_iff_branch :
    ReciprocalDivergence ↔ ¬ Summable (fun n => if Branch n then (1:ℝ) / seq (n+1) else 0) := by
  rw [SquareCofactor.rd_iff_passed]
  apply not_congr
  constructor
  · intro hs
    refine Summable.of_nonneg_of_le (fun i => ?_) (fun i => ?_) hs
    · split <;> positivity
    split
    · next h => rw [ite_eq_left h.1]
    · split <;> positivity
  intro hs
  refine Summable.of_nonneg_of_le (fun i => ?_) (fun i => ?_) (hs.add reciprocal_summable)
  · split <;> positivity
  by_cases h : ∃ r, SquareCofactor.Passed i r
  · rw [ite_eq_left h]
    by_cases h' : Branch i
    · rw [ite_eq_left h']
      exact le_add_of_nonneg_right (by split <;> positivity)
    have he : Exceptional i := by
      unfold Branch at h'
      push Not at h'
      obtain ⟨hsplit,hpass⟩ := h' h
      exact ⟨hsplit,of_not_not fun hthin => by
        obtain ⟨r,hr⟩ := exists_passed hthin
        exact hpass r hr⟩
    rw [ite_eq_left he]
    exact le_add_of_nonneg_left (by split <;> positivity)
  rw [ite_eq_right h]
  split_ifs <;> positivity

/-- Iterate the two-sided generation test on the remaining branch stages.
All divergence must survive at every fixed depth. -/
theorem rd_iff_generates (k : ℕ) :
    ReciprocalDivergence ↔
      ¬ Summable (fun n => if both^[k] Branch n then (1:ℝ) / seq (n+1) else 0) := by
  refine ⟨fun h => iterate_diverges (rd_iff_branch.mp h) k,?_⟩
  intro h hs
  apply h
  rw [← summable_nat_add_iff (f := fun n => (1:ℝ) / seq n) 1] at hs
  refine Summable.of_nonneg_of_le (fun i => ?_) (fun i => ?_) hs <;>
    split <;> first | exact le_rfl | positivity

end CubicMass
