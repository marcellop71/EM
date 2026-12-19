import OAI.NumberTheory.Vojta.Unbounded.LinearForms.Bounds
import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Int
import OAI.NumberTheory.Transcendence.Arith.Gauge.NFLaws
import OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Ramification
import Mathlib

/-!
PF1 specialization of the joint radical bound. The join script inserts
the EM declarations between the imports and this proof.
-/

namespace PF1Joint

open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Unbounded
open OAI.NumberTheory.Vojta.Unbounded.LinearForms
open OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian
open NumberField Real EuclidRadical

private lemma unit_iff (v : FinPlace ℚ) (m : ℕ) :
    v.abv (m : ℚ) = 1 ↔ ¬ v.resPrime.val ∣ m := by
  simpa only [RingOfIntegers.coe_eq_algebraMap, map_natCast, v.natCast_mem] using v.abv_eq_one_iff (m : 𝓞 ℚ)

private lemma pay (v : FinPlace ℚ) (R : ℕ) (hR : 0 < R) (hd : v.resPrime.val ∣ R) :
    log (v.abv R) + step (.fin v) ≤ 0 := by
  have hlt : v.abv (R : ℚ) < 1 := by
    refine lt_of_le_of_ne ?_ (fun he => (unit_iff v R).mp he hd)
    simpa only [RingOfIntegers.coe_eq_algebraMap, map_natCast] using v.abv_le_one (R : 𝓞 ℚ)
  have hx := v.abv.pos (show (R : ℚ) ≠ 0 by positivity)
  have hdiv : v.step ≤ v.abv ((R : ℚ)⁻¹) := by
    rw [← not_lt, v.abv_lt_step_iff, not_le, map_inv₀]
    exact (one_lt_inv₀ hx).mpr hlt
  rw [map_inv₀, le_inv_comm₀ v.step_pos hx] at hdiv
  rw [show step (.fin v) = log v.step from step_eq_log v,
    ← Real.log_mul hx.ne' v.step_pos.ne']
  exact Real.log_nonpos (mul_pos hx v.step_pos).le ((mul_le_mul_of_nonneg_right hdiv v.step_pos.le).trans (inv_mul_cancel₀ v.step_pos.ne').le)

open Gauge in
private lemma cost_le {k : ℕ} {x : Fin k → ℕ} (hx : ∀ i, 0 < x i)
    {R : ℕ} (hR : 0 < R) (hd : ∀ i p, Nat.Prime p → p ∣ x i * (x i + 1) → p ∣ R) :
    mean (jointRad (fun i => -(x i : ℚ))) ≤ log R := by
  have h0 (i : Fin k) : -(x i : ℚ) ≠ 0 := neg_ne_zero.mpr (by exact_mod_cast (hx i).ne')
  have h1 (i : Fin k) : -(x i : ℚ) ≠ 1 := by have := hx i; linarith [Nat.cast_nonneg (α := ℚ) (x i)]
  have hj := light_jointRad h0 h1
  have hl := Laws.light_log (P := Place ℚ) (R : ℚ)
  have ha := Laws.light_arch (P := Place ℚ) (log R)
  have h := Laws.mean_mono (Laws.light_add hl hj) ha
  rw [Laws.mean_add hl hj, Laws.product_formula, zero_add, Laws.mean_arch] at h
  apply h
  intro v
  rw [arch, abv_place]
  cases v with
  | inf w =>
    have hz : jointRad (fun i => -(x i : ℚ)) (.inf w) = 0 := by
      unfold jointRad
      split <;> rfl
    rw [hz, add_zero, ite_eq_left ((isArch_place (Place.inf w)).mpr (Place.isInf_inf w)), Place.abv_inf]
    change log (w (R : ℚ)) ≤ log R
    simp
  | fin w =>
    rw [ite_eq_right ((isArch_place (Place.fin w)).not.mpr (Place.not_isInf_fin w)), Place.abv_fin]
    by_cases hw : w.resPrime.val ∣ R
    · refine le_trans (add_le_add le_rfl ?_) (pay w R hR hw)
      unfold jointRad
      split
      · exact step_nonneg _
      · exact le_rfl
    have hu (i : Fin k) : ¬ w.resPrime.val ∣ x i * (x i + 1) :=
      fun h => hw (hd i _ w.resPrime.property h)
    have hgood (i : Fin k) :
        (Place.fin w).abv (-(x i : ℚ)) = 1 ∧ (Place.fin w).abv (1 - -(x i : ℚ)) = 1 := by
      rw [Place.abv_fin, map_neg_eq_map, sub_neg_eq_add, add_comm, ← Nat.cast_add_one,
        unit_iff, unit_iff]
      exact not_or.mp (mt w.resPrime.property.dvd_mul.mpr (hu i))
    rw [jointRad, ite_eq_left hgood, (unit_iff w R).mpr hw, log_one, add_zero]

theorem input : JointBound := by
  intro k η hη
  obtain ⟨F,hF,h⟩ := jointRadicalBound (Fin k) η hη
  obtain ⟨C,hC⟩ := h 1 zero_lt_one
  refine ⟨F,C * cost 1 ℚ,hF,?_⟩
  intro x hx hn R hR hd
  have h0 (i : Fin k) : -(x i : ℚ) ≠ 0 := neg_ne_zero.mpr (by exact_mod_cast (hx i).ne')
  have h1 (i : Fin k) : -(x i : ℚ) ≠ 1 := by linarith [Nat.cast_nonneg (α := ℚ) (x i)]
  have height_eq' (i : Fin k) : height (-(x i : ℚ)) = log (x i : ℝ) := by
    have hp : (1 : ℝ) ≤ x i := by exact_mod_cast hx i
    simpa [max_eq_right hp] using height_intCast ℚ (-(x i : ℤ))
  have hi := hC ℚ _ (by rwa [MvPolynomial.aeval_eq_eval]) h0 h1
  simp only [height_eq'] at hi
  exact hi.trans (add_le_add (cost_le hx hR hd) le_rfl)

end PF1Joint

#print axioms PF1Joint.input
