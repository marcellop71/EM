import EM.Population.GeometricFloor
import EM.Population.MultiplierEscape
import EM.Population.GeometricSigns
import DihedralGap

/-! Checks on the certified prefix. See geometric_windows_2026-12-18.md. -/

open Mullin GeometricWindows GeometricCore GeometricDivisors GeometricOrders
open CertifiedPrefix SylvesterTower

namespace GeometricExamples

private theorem prod_ten : prod 10 = 583385912397051552474857832354330 := prefix_eleven.1

private theorem prod_eleven : prod 11 = 583385912397051552474857832354330 * 11 :=
  (prod_succ 10).trans (congrArg₂ (· * ·) prod_ten prefix_eleven.2)

private theorem from_prod {n P : ℕ} (h : prod n = P) (d : ℕ) :
    series d n = ((P+1)^d - 1) / P := by
  have hp := prod_ge_two n
  rw [← h, ← series_spec, Nat.add_sub_cancel, Nat.mul_div_cancel _ (by omega)]

private theorem common_eq {d : ℕ} (hd : 0 < d) (n : ℕ) :
    common d n = Nat.gcd (2^d - 1) (numerator d n * numerator d (n+1)) := by
  have hc : Nat.Coprime 2 (2^d-1) := by
    refine Nat.prime_two.coprime_iff_not_dvd.mpr fun h => ?_
    have ht : 2 ∣ 2^d := dvd_pow_self _ hd.ne'
    rw [← Nat.sub_add_cancel (Nat.one_lt_pow hd.ne' (by decide : 1 < 2)).le] at ht
    exact Nat.prime_two.not_dvd_one ((Nat.dvd_add_right h).mp ht)
  let a := padicValNat 2 (numerator d n)
  let b := padicValNat 2 (numerator d (n+1))
  have he : numerator d n * numerator d (n+1) =
      core d n * core d (n+1) * 2^(a+b) := by
    rw [pow_add,mul_mul_mul_comm]
    unfold core a b
    rw [Nat.divMaxPow_mul_pow_padicValNat,Nat.divMaxPow_mul_pow_padicValNat]
  rw [he,Nat.Coprime.gcd_mul_right_cancel_right _ (hc.pow_left _)]
  rfl

private def calcNum (d x : ℕ) :=
  let y := ((x+1)^d - 1) / x
  y / Nat.gcd y d

private def calcCommon (d x y : ℕ) := Nat.gcd (2^d - 1) (calcNum d x * calcNum d y)

private theorem eval_common {d n x y : ℕ} (hd : 0 < d)
    (hx : prod n = x) (hy : prod (n+1) = y) : common d n = calcCommon d x y := by
  rw [common_eq hd]
  unfold numerator
  rw [from_prod hx,from_prod hy]
  rfl

theorem first : common 10 0 = 11 :=
  (eval_common (d := 10) (n := 0) (by decide) prod_zero prod_one).trans (by decide +kernel)

theorem tenth : common 10 10 = 31 :=
  (eval_common (d := 10) (n := 10) (by decide) prod_ten prod_eleven).trans (by decide +kernel)

/-- Only four starts are needed for every positive length through 15. -/
theorem through_fifteen {d : ℕ} (hd : 0 < d) (hu : d ≤ 15) : remaining d 10 = ∅ := by
  have hc : Nat.gcd (common d 0) (Nat.gcd (common d 1)
      (Nat.gcd (common d 4) (common d 10))) = 1 := by
    rw [eval_common hd prod_zero prod_one,eval_common hd prod_one prod_two,
      eval_common hd prod_four prod_five,eval_common hd prod_ten prod_eleven]
    interval_cases d <;> decide +kernel
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro r hr
  obtain ⟨hp,h⟩ := (mem_remaining hd).mp hr
  apply hp.not_dvd_one
  rw [← hc]
  exact Nat.dvd_gcd (h 0 (by decide)) (Nat.dvd_gcd (h 1 (by decide))
    (Nat.dvd_gcd (h 4 (by decide)) (h 10 le_rfl)))

/-- The factor 11 occurs twice in 3^5 - 1, but only once in 1807^5 - 1.
It qualifies at the latter stage, and is selected later, after 5. -/
theorem eleven : 11 ∉ fresh 0 5 0 1 ∧ 11 ∈ fresh 3 5 0 1 ∧ seq 6 = 5 ∧ seq 11 = 11 := by
  refine ⟨fun h => (spec h).2.2.1 ?_,?_,seq_six,prefix_eleven.2⟩
  · rw [prod_zero]
    decide +kernel
  · unfold fresh simpleOutside
    rw [Finset.mem_filter,Nat.mem_primeFactors,prod_three]
    decide +kernel

#print axioms first
#print axioms tenth
#print axioms through_fifteen
#print axioms eleven
#print axioms GeometricWindows.mullin_iff_noFixedDivisor
#print axioms GeometricCore.mullin_iff_coprimePairs
#print axioms GeometricSigns.mullin_iff_bands
#print axioms GeometricDivisors.mullin_iff_mean
#print axioms GeometricDivisors.weakMullin_of_meanBound
#print axioms GeometricDivisors.branching_of_saving
#print axioms GeometricProducts.uniform_bound
#print axioms GeometricOrders.simple_core
#print axioms GeometricOrders.pool_spec
#print axioms PairRadical.many
#print axioms GeometricSieve.sieve
#print axioms GeometricMean.short_prefix
#print axioms GeometricMean.subpower
#print axioms GeometricFloor.mean_lower
#print axioms GeometricFloor.prefix_needed
#print axioms GeometricOverlap.shared_bound
#print axioms GeometricOverlap.separates
#print axioms PairRadical.separated_lengths
#print axioms MultiplierEscape.coset_fiber
#print axioms MultiplierEscape.escape
#print axioms MultiplierEscape.weight_bound
#print axioms MultiplierEscape.weakMullin_iff

end GeometricExamples
