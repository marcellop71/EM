import EM.Population.GeometricMean
import EM.Population.MertensLower

/-!
# A necessary prefix length for the geometric mean estimate

Each selected prime can save only its own contribution to the count of
forced divisors. A prefix with z terms saves at most one unit of reciprocal
mass above z. Mertens' lower estimate then forces a polynomial lower bound
on z for any fixed bound on the mean, even with no incidental divisors.
-/

open Finset Mullin HeadDynamics GeometricDivisors
open scoped Classical

namespace GeometricFloor

variable {z D : ℕ} {s : ℕ → ℕ}

/-- The reciprocal mass of primes already selected above the number
of indices inspected is at most one. -/
private theorem selected {F : Finset ℕ} (hz : 0 < z)
    (hf : ∀ p ∈ F, z < p ∧ InBag (z-1) p) :
    (∑ p ∈ F, 1/(p:ℝ)) ≤ 1 := by
  have hs : F ⊆ (range z).image seq := by
    intro p hp
    obtain ⟨_,i,hi,he⟩ := hf p hp
    exact mem_image.mpr ⟨i,mem_range.mpr (by omega),he⟩
  have hc : F.card ≤ z := (card_le_card hs).trans (card_image_le.trans_eq (card_range _))
  have hz' : 0 < (z:ℝ) := by exact_mod_cast hz
  calc
    _ ≤ ∑ _p ∈ F, 1/(z:ℝ) := sum_le_sum fun p hp =>
      one_div_le_one_div_of_le hz' (Nat.cast_le.mpr (hf p hp).1.le)
    _ = (F.card : ℝ) / z := by simp [div_eq_mul_inv]
    _ ≤ 1 := (div_le_one hz').mpr (Nat.cast_le.mpr hc)

/-- One unit of error for flooring the number of lengths. -/
private theorem absent {F : Finset ℕ} (hD : 0 < D) (hc : F.card ≤ D)
    (hf : ∀ p ∈ F, Nat.Prime p ∧ ¬ InBag (z-1) p)
    (hs : ∀ d ∈ Ioc 0 D, s d + 2 ≤ z) :
    (∑ p ∈ F, 1/(p:ℝ)) ≤ (cost D s : ℝ)/D + 1 := by
  have hb : budget D F ≤ cost D s := by
    refine budget_le D s (fun p h => (hf p h).1) ?_
    rintro d hd p hp ⟨i,hi,he⟩
    exact (hf p hp).2 ⟨i,by have := hs d hd; omega,he⟩
  have hD' : 0 < (D:ℝ) := by exact_mod_cast hD
  apply le_of_mul_le_mul_left _ hD'
  rw [mul_add,mul_div_cancel₀ _ hD'.ne',mul_one,mul_sum]
  calc
    _ ≤ ∑ p ∈ F, ((D/(p-1) : ℕ) : ℝ) + ∑ _p ∈ F, (1:ℝ) := by
      rw [← sum_add_distrib]
      apply sum_le_sum
      intro p hp
      have hh := (hf p hp).1
      have ht := Nat.lt_mul_div_succ D hh.pos
      have hu : D/p ≤ D/(p-1) := Nat.div_le_div_left (Nat.sub_le p 1) (show 0 < p-1 by have := hh.two_le; omega)
      rw [mul_one_div,div_le_iff₀ (by exact_mod_cast hh.pos : (0:ℝ) < p),mul_comm]
      exact_mod_cast ht.le.trans (Nat.mul_le_mul_left p (Nat.succ_le_succ hu))
    _ ≤ _ := by
      rw [← Nat.cast_sum,sum_const,nsmul_eq_mul,mul_one]
      exact add_le_add (Nat.cast_le.mpr hb) (Nat.cast_le.mpr hc)

/-- This holds even when different lengths use different prefixes. -/
theorem mean_lower (hz : 16 ≤ z) (hzD : z ≤ D)
    (hs : ∀ d ∈ Ioc 0 D, s d + 2 ≤ z) :
    Real.log (Real.log D) - Real.log (Real.log z) - 18 ≤ (cost D s : ℝ) / D := by
  let F := (Ioc z D).filter Nat.Prime
  let A := F.filter (InBag (z-1))
  let B := F.filter fun p => ¬ InBag (z-1) p
  have ha : (∑ p ∈ A, 1/(p:ℝ)) ≤ 1 := by
    apply selected (show 0 < z by omega)
    intro p h
    obtain ⟨h,hb⟩ := mem_filter.mp h
    exact ⟨(mem_Ioc.mp (mem_filter.mp h).1).1,hb⟩
  have hc : B.card ≤ D := by
    have hu : B ⊆ Ioc z D := (filter_subset _ _).trans (filter_subset _ _)
    exact (card_le_card hu).trans (by rw [Nat.card_Ioc]; omega)
  have hb := absent (show 0 < D by omega) hc (fun p h =>
    ⟨(mem_filter.mp (mem_filter.mp h).1).2,(mem_filter.mp h).2⟩) hs
  have hw := MertensLower.window_recip_lower z D hz hzD
  have he : (∑ p ∈ A, 1/(p:ℝ)) + (∑ p ∈ B, 1/(p:ℝ)) = ∑ p ∈ F, 1/(p:ℝ) :=
    sum_filter_add_sum_filter_not F (InBag (z-1)) _
  change _ ≤ ∑ p ∈ F, 1/(p:ℝ) at hw
  linarith only [ha,hb,hw,he]

/-- At fixed mean C the prefix needs at least D^(exp (-(C+18)))
terms, with the harmless cutoff z ≥ 16. -/
theorem prefix_needed {C : ℝ} (hz : 16 ≤ z) (hzD : z ≤ D)
    (hs : ∀ d ∈ Ioc 0 D, s d + 2 ≤ z)
    (hc : (cost D s : ℝ) ≤ C*D) :
    (D:ℝ) ^ Real.exp (-(C+18)) ≤ z := by
  have hD : 1 < (D:ℝ) := by exact_mod_cast (show 1 < D by omega)
  have hx : 1 < (z:ℝ) := by exact_mod_cast (show 1 < z by omega)
  have hl := (mean_lower hz hzD hs).trans ((div_le_iff₀ (by linarith : 0 < (D:ℝ))).mpr hc)
  have h : Real.log (Real.log D) + -(C+18) ≤ Real.log (Real.log z) := by linarith
  have hh := Real.exp_le_exp.mpr h
  rw [Real.exp_add,Real.exp_log (Real.log_pos hD),Real.exp_log (Real.log_pos hx)] at hh
  rw [Real.rpow_def_of_pos (by linarith : 0 < (D:ℝ))]
  exact (Real.exp_le_exp.mpr hh).trans_eq (Real.exp_log (by linarith))

end GeometricFloor
