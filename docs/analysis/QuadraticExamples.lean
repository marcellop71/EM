import EM.Population.QuadraticWindows
import DihedralGap

/-! Small checks of the quadratic image test using the certified prefix.
See quadratic_windows_2026-12-18.md for the standalone check. -/

open Mullin QuadraticWindows SylvesterTower HeadDynamics CertifiedPrefix

namespace QuadraticExamples

private theorem value_of_products {n k P T : ℕ} (hn : prod n = P) (ht : prod (n+k) = T) :
    value n k = T / P * (T+1) := by
  have hp := prod_ge_two n
  rw [value_spec, ← hn, ← ht, ← window_spec, Nat.mul_div_cancel_left _ (by omega)]

private theorem prod_ten : prod 10 = 583385912397051552474857832354330 := prefix_eleven.1

private theorem prod_eleven : prod 11 = 583385912397051552474857832354330 * 11 := by
  exact (prod_succ 10).trans (congrArg₂ (· * ·) prod_ten prefix_eleven.2)

/-- At start 6 the two values at offsets 0 and 4 are 1 and 4 modulo 5.
No common nonzero multiple of this pair lies in {1,2}. -/
theorem five : InBag 6 5 := by
  have h0 : (value 6 0 : ZMod 5) = 1 := by
    rw [value_of_products (k := 0) prod_six prod_six]
    decide +kernel
  have h4 : (value 6 4 : ZMod 5) = 4 := by
    rw [value_of_products (k := 4) prod_six prod_ten]
    decide +kernel
  have test : ∀ a : ZMod 5, a ≠ 0 → a*1 ∈ targets 5 → a*4 ∉ targets 5 := by decide +kernel
  by_contra hb
  obtain ⟨a,ha,h⟩ := scale_of_absent hb {0,4}
  apply test a ha (h 1 ?_) (h 4 ?_)
  · exact Finset.mem_erase.mpr ⟨by decide, Finset.mem_image.mpr ⟨0,by simp,h0⟩⟩
  · exact Finset.mem_erase.mpr ⟨by decide, Finset.mem_image.mpr ⟨4,by simp,h4⟩⟩

/-- Only three probes are used, while the nonzero quadratic image has size six. -/
theorem thirteen : InBag 4 13 := by
  have h0 : (value 4 0 : ZMod 13) = 1 := by
    rw [value_of_products (k := 0) prod_four prod_four]
    decide +kernel
  have h2 : (value 4 2 : ZMod 13) = 5 := by
    rw [value_of_products (k := 2) prod_four prod_six]
    decide +kernel
  have h7 : (value 4 7 : ZMod 13) = 6 := by
    rw [value_of_products (k := 7) prod_four prod_eleven]
    decide +kernel
  have test : ∀ a : ZMod 13, a ≠ 0 → a*1 ∈ targets 13 → a*5 ∈ targets 13 →
      a*6 ∉ targets 13 := by decide +kernel
  by_contra hb
  obtain ⟨a,ha,h⟩ := scale_of_absent hb {0,2,7}
  apply test a ha (h 1 ?_) (h 5 ?_) (h 6 ?_)
  · exact Finset.mem_erase.mpr ⟨by decide, Finset.mem_image.mpr ⟨0,by simp,h0⟩⟩
  · exact Finset.mem_erase.mpr ⟨by decide, Finset.mem_image.mpr ⟨2,by simp,h2⟩⟩
  · exact Finset.mem_erase.mpr ⟨by decide, Finset.mem_image.mpr ⟨7,by simp,h7⟩⟩

#print axioms five
#print axioms thirteen
#print axioms QuadraticWindows.mullin_of_sparseMatches
#print axioms QuadraticWindows.mullin_of_escapes
#print axioms QuadraticWindows.mullin_of_lowCollision
#print axioms QuadraticWindows.all_paths_nearby
#print axioms QuadraticWindows.all_raw_nearby
#print axioms QuadraticWindows.exists_outside
#print axioms QuadraticWindows.exists_no_scale
#print axioms QuadraticWindows.grid_bound
#print axioms QuadraticWindows.finite_of_coverage
#print axioms QuadraticWindows.mullin_of_coverage

end QuadraticExamples
