import EM.Population.WindowLifting
import EM.Population.WindowLags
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

def PairObstruction (n N : ℕ) : Prop :=
  ∀ k : ℕ, 0 < k → ¬ 5 ∣ k →
    2 * WindowEnergy.pairs k n N ≤ (5-1) * WindowEnergy.pairs (5*k) n N

private theorem obstruction_of_subset {n N : ℕ}
    (hs : WindowEnergy.localImage 5 n N ⊆ ({1,4} : Finset (ZMod 5))) :
    PairObstruction n N := by
  have hc : 2 * (WindowEnergy.localImage 5 n N).card ≤ 5-1 :=
    (Nat.mul_le_mul_left 2 (Finset.card_le_card hs)).trans (by decide +kernel)
  exact fun k hk hd => WindowLifting.support_loss (by decide : Nat.Prime 5) hk hd hc

private theorem value_in_pair {k T : ℕ} (ht : prod (6+k) = T)
    (h : ((T / 6221670 * (T+1) : ℕ) : ZMod 5) ∈ ({1,4} : Finset (ZMod 5))) :
    (value 6 k : ZMod 5) ∈ ({1,4} : Finset (ZMod 5)) := by
  rw [value_of_products prod_six ht]
  exact h

private theorem image_subset {n N : ℕ} (h : ∀ i < N,
    (value n i : ZMod 5) ∈ ({1,4} : Finset (ZMod 5))) :
    WindowEnergy.localImage 5 n N ⊆ ({1,4} : Finset (ZMod 5)) := by
  intro z hz
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hz
  exact h i (Finset.mem_range.mp hi)

private theorem step_at {i j P r T : ℕ} (hj : i+1 = j)
    (hi : prod i = P) (hs : seq j = r) (ht : P*r = T) : prod j = T := by
  subst j
  rw [prod_succ,hi,hs,ht]

private theorem p8 : prod 8 = 1498400911280533294827535470 :=
  step_at (by decide) prod_seven CertifiedPrefix.seq_eight (by decide +kernel)

private theorem next_of_gcd {i j k P T r : ℕ} (hj : i+1 = j) (hk : j ≤ k)
    (hi : prod i = P) (ht : prod k = T) (hg : Nat.gcd (P+1) T = r) (hr : r.Prime) :
    seq j = r := by
  subst j
  have hd := Nat.dvd_gcd (QuadraticStep.seq_succ_dvd_euclid i) (seq_dvd_prod _ _ hk)
  rw [hi,ht,hg] at hd
  exact (Nat.prime_dvd_prime_iff_eq (EuclidClasses.seq_nat_prime _) hr).mp hd

private theorem s9 : seq 9 = 139 :=
  next_of_gcd (by decide) (by decide) p8 prod_ten (by decide +kernel) (by decide)

private theorem p9 : prod 9 = 208277726667994127981027430330 :=
  step_at (by decide) p8 s9 (by decide +kernel)

theorem six_values : WindowEnergy.localImage 5 6 6 ⊆ ({1,4} : Finset (ZMod 5)) := by
  apply image_subset
  intro i hi
  interval_cases i
  · exact value_in_pair (k := 0) prod_six (by decide +kernel)
  · exact value_in_pair (k := 1) prod_seven (by decide +kernel)
  · exact value_in_pair (k := 2) p8 (by decide +kernel)
  · exact value_in_pair (k := 3) p9 (by decide +kernel)
  · exact value_in_pair (k := 4) prod_ten (by decide +kernel)
  · exact value_in_pair (k := 5) prod_eleven (by decide +kernel)

/-- In this six-point sample the common-scale test succeeds, yet
the relative pair test fails for every auxiliary modulus. -/
theorem five_pair_obstruction : InBag 6 5 ∧ PairObstruction 6 6 :=
  ⟨five,obstruction_of_subset six_values⟩

#print axioms five_pair_obstruction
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

#print axioms WindowLags.heavy_syndetic
#print axioms WindowLags.mullin_of_lightIntervals
#print axioms WindowModuli.mullin_of_fullUpper
#print axioms WindowModuli.weakMullin_of_positiveUpper
#print axioms WindowModuli.branching_of_positiveUpper
#print axioms WindowEnergy.bounded_starts
#print axioms WindowEnergy.subset_sum
#print axioms WindowEnergy.missed_factor
#print axioms WindowDivisors.energy_eq
#print axioms WindowDivisors.missed_factor
#print axioms WindowDivisors.weakMullin_of_prefix
#print axioms WindowDivisors.mullin_of_prefix
#print axioms WindowLifting.monotone
#print axioms WindowLifting.near_mean_iff
#print axioms WindowLifting.relative_loss
#print axioms WindowLifting.mullin_of_relative

end QuadraticExamples
