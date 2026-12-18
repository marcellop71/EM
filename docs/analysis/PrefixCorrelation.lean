import EM.Population.SeedTypes
import Mathlib.NumberTheory.ArithmeticFunction.Liouville
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.Basic

/-!
Seed progressions for OpenAI family 007. Check separately with
`lake env lean docs/analysis/PrefixCorrelation.lean`.
-/

namespace PrefixCorrelation

open SeedTypes
noncomputable section

def L (n : ℕ) : ℂ := ArithmeticFunction.liouville n

/-- Type of OAI.OrdinaryTwoPointCorrelations.liouville_log_saving with the affine sum
and complex Liouville function expanded. -/
def AffineSaving : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ a₁ a₂ b₁ b₂ : ℕ,
    0 < a₁ → 0 < a₂ → a₁ * b₂ ≠ a₂ * b₁ →
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 3 ≤ X →
      ‖∑ t ∈ Finset.Icc 1 ⌊X⌋₊, L (a₁ * t + b₁) * L (a₂ * t + b₂)‖ ≤
        C * X / Real.rpow (Real.log X) c

/-- On a progression reproducing the first h multipliers, E_k is affine for k ≤ h. -/
theorem affine {m M y h : ℕ} (hm : 1 ≤ m)
    (hM : ∀ p, Nat.Prime p → p ≤ y → p ∣ M)
    (hs : ∀ j < h, genSeq m j ≤ y) {k : ℕ} (hk : k ≤ h) (t : ℕ) :
    genProd (m + M * t) k + 1 =
      M * seedCofactor m k * t + (m * seedCofactor m k + 1) := by
  have he := (genSeq_prefix_of_modEq hm (by omega : 1 ≤ m + M * t) hM
    (show m ≡ m + M * t [MOD M] from (Nat.add_mul_mod_self_left m M t).symm) hs).1
  have hc : seedCofactor (m + M * t) k = seedCofactor m k :=
    Finset.prod_congr rfl fun j hj => he j ((Finset.mem_range.mp hj).trans_le hk)
  rw [genProd_eq_seed_mul_cofactor, hc]
  ring

private theorem cofactor_pos {m : ℕ} (hm : 1 ≤ m) (k : ℕ) : 0 < seedCofactor m k :=
  Finset.prod_pos fun i _ => (genSeq_prime hm i).pos

/-- A single exponent works for every fixed progression and pair of stages.
The implied constant may depend on the progression and stages. -/
theorem prefix_saving (H : AffineSaving) :
    ∃ c : ℝ, 0 < c ∧ ∀ m M y h i j : ℕ, 1 ≤ m → 0 < M →
      (∀ p, Nat.Prime p → p ≤ y → p ∣ M) → (∀ k < h, genSeq m k ≤ y) →
      i < j → j ≤ h →
      ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 3 ≤ X →
        ‖∑ t ∈ Finset.Icc 1 ⌊X⌋₊, L (genProd (m + M * t) i + 1) *
          L (genProd (m + M * t) j + 1)‖ ≤ C * X / Real.rpow (Real.log X) c := by
  obtain ⟨c, hc, bound⟩ := H
  refine ⟨c, hc, ?_⟩
  intro m M y h i j hm hM hdiv hs hij hj
  have hmono : StrictMono (seedCofactor m) := by
    apply strictMono_nat_of_lt_succ
    intro k
    rw [seedCofactor_succ]
    exact lt_mul_of_one_lt_right (cofactor_pos hm k) (genSeq_prime hm k).one_lt
  have hdet : M * seedCofactor m i * (m * seedCofactor m j + 1) ≠
      M * seedCofactor m j * (m * seedCofactor m i + 1) := by
    have := Nat.mul_lt_mul_of_pos_left (hmono hij) hM
    nlinarith
  simp_rw [affine hm hdiv hs (hij.le.trans hj), affine hm hdiv hs hj]
  exact bound _ _ _ _ (Nat.mul_pos hM (cofactor_pos hm i))
    (Nat.mul_pos hM (cofactor_pos hm j)) hdet

end
end PrefixCorrelation
