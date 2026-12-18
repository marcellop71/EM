import EM.Population.CofactorReset
import EM.Population.SylvesterTower

/-! A worked capture on the original orbit. Run with
`lake env lean docs/analysis/ResetFive.lean`. -/

open Mullin QuadraticStep CofactorReset SylvesterTower HeadDynamics

namespace ResetFive

theorem five_reset : Reset ([1,4,3] : List (ZMod 5)) := by
  refine ⟨by decide, fun z => ?_⟩
  have h4 : (4 : ZMod 5)⁻¹ = 4 := inv_eq_of_mul_eq_one_right (by decide)
  have h3 : (3 : ZMod 5)⁻¹ = 2 := inv_eq_of_mul_eq_one_right (by decide)
  simp only [run_cons,run_nil,step,div_eq_mul_inv,inv_one,h4,h3,BackwardLevels.sylvWalk]
  fin_cases z <;> decide

theorem real_block : Occurs 2 ([1,4,3] : List (ZMod 5)) := by
  intro i hi
  change i < 3 at hi
  interval_cases i
  · change ((prod 2 + 1) / seq 3 : ℕ) = (1 : ZMod 5)
    rw [prod_two, seq_three]
    decide
  · change ((prod 3 + 1) / seq 4 : ℕ) = (4 : ZMod 5)
    rw [prod_three, seq_four]
    decide
  · change ((prod 4 + 1) / seq 5 : ℕ) = (3 : ZMod 5)
    rw [prod_four, seq_five]
    decide

theorem head_two : 5 = head 2 := by
  have hm := head_missing 2
  have hl : head 2 ≤ 5 := by
    refine head_le ⟨by decide, ?_⟩
    rintro ⟨i,hi,he⟩
    interval_cases i <;> simp [seq_zero,seq_one,seq_two] at he
  have hp := hm.1
  have h2 : head 2 ≠ 2 := fun h => hm.2 ⟨0,by decide,seq_zero.trans h.symm⟩
  have h3 : head 2 ≠ 3 := fun h => hm.2 ⟨1,by decide,seq_one.trans h.symm⟩
  have := hp.two_le
  have h4 : head 2 ≠ 4 := fun h => (by decide : ¬Nat.Prime 4) (h ▸ hp)
  omega

/-- Only the multipliers through index five are used to certify capture by index six. -/
theorem five_in_bag : InBag 6 5 :=
  capture_head head_two five_reset real_block

end ResetFive
