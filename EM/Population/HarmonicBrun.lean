import EM.Population.QuadraticPattern
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# A uniform harmonic bound in the progression 1 mod d

This file uses the precise Brun–Titchmarsh statement of QuadraticPattern.
Group primes by the size of p/d. Enlarge each interval by B so that even
the very first group is covered by the same estimate.
-/

open Filter Finset QuadraticPattern
open scoped Classical

noncomputable section
namespace HarmonicBrun

def Input := ∃ C B : ℝ, 0 < C ∧ 1 < B ∧ BrunTitchmarsh C B

private theorem band {C B : ℝ} (hC : 0 < C) (hB : 1 < B) (h : BrunTitchmarsh C B)
    {d : ℕ} (hd : 1 < d) (j : ℕ) (S : Finset ℕ)
    (hs : ∀ p ∈ S, Nat.Prime p ∧ p ≡ 1 [MOD d] ∧ Nat.log 2 (p/d) = j) :
    ∑ p ∈ S, (1:ℝ)/p ≤ (2*B*C/Real.log 2) / d.totient * ((j:ℝ)+1)⁻¹ := by
  have hd0 : 0 < d := by omega
  have hd' : (0:ℝ) < d := by positivity
  have ht : (0:ℝ) < d.totient := by exact_mod_cast Nat.totient_pos.mpr hd0
  have hb : 0 < B := by linarith
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let H := B * 2^(j+1) * d
  have he : H / d = B * 2^(j+1) := mul_div_cancel_right₀ _ hd'.ne'
  have hlow : B ≤ H / d := he ▸ le_mul_of_one_le_right hb.le (one_le_pow₀ (by norm_num))
  have hc := h 0 H d 1 S hd0 hlow (by
    intro p hp
    obtain ⟨hp',ha,hj⟩ := hs p hp
    refine ⟨hp',by exact_mod_cast hp'.pos,?_,?_⟩
    · rw [zero_add]
      have hlt := (Nat.div_lt_iff_lt_mul hd0).mp
        (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (p/d))
      rw [hj] at hlt
      refine le_trans (b := (2:ℝ)^(j+1)*d) (by exact_mod_cast hlt.le) ?_
      exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (by positivity) hB.le) hd'.le
    simpa using Int.natCast_modEq_iff.mpr ha)
  have hl : ((j:ℝ)+1)*Real.log 2 ≤ Real.log (H/d) := by
    rw [he,Real.log_mul hb.ne' (by positivity),Real.log_pow,Nat.cast_add,Nat.cast_one]
    linarith [Real.log_pos hB]
  calc
    _ ≤ ∑ _p ∈ S, (1:ℝ) / (2^j * d) := by
      apply sum_le_sum
      intro p hp
      obtain ⟨hp',ha,hj⟩ := hs p hp
      have hdvd := (Nat.modEq_iff_dvd' hp'.pos).mp ha.symm
      have hdle : d ≤ p-1 := Nat.le_of_dvd (by have := hp'.one_lt; omega) hdvd
      have hn : 0 < p/d := Nat.div_pos (by omega) hd0
      have hu := (Nat.le_div_iff_mul_le hd0).mp (Nat.pow_log_le_self 2 hn.ne')
      rw [hj] at hu
      exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hu)
    _ = (S.card:ℝ) / (2^j * d) := by rw [sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one]
    _ ≤ C*H / (d.totient * (((j:ℝ)+1)*Real.log 2)) / (2^j*d) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact hc.trans (div_le_div_of_nonneg_left (by unfold H; positivity)
        (by positivity) (mul_le_mul_of_nonneg_left hl ht.le))
    _ = _ := by
      unfold H
      rw [pow_succ]
      field_simp

private theorem log_bound :
    ∀ᶠ x : ℝ in atTop, (harmonic (Nat.log 2 ⌊x⌋₊+1) : ℝ) ≤
      2 * Real.log (Real.log x) := by
  let A := 1 / Real.log 2 + 1
  have ht := Real.tendsto_log_atTop
  filter_upwards [eventually_ge_atTop (1:ℝ),ht.eventually (eventually_ge_atTop 1),
    (ht.comp ht).eventually (eventually_ge_atTop (1+Real.log A))] with x hx hl hll
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hA : 0 < A := by unfold A; positivity
  have hn : 0 < ⌊x⌋₊ := Nat.floor_pos.mpr hx
  let n := Nat.log 2 ⌊x⌋₊
  have hpow : (2:ℝ)^n ≤ x := le_trans
    (by exact_mod_cast Nat.pow_log_le_self 2 hn.ne') (Nat.floor_le (by linarith : 0 ≤ x))
  have hlog := Real.log_le_log (by positivity) hpow
  rw [Real.log_pow] at hlog
  have hn' : ((n+1:ℕ):ℝ) ≤ A * Real.log x := by
    have hh := (le_div_iff₀ h2).mpr hlog
    rw [Nat.cast_add,Nat.cast_one]
    unfold A
    rw [add_mul,one_mul,div_mul_eq_mul_div,one_mul]
    exact add_le_add hh hl
  have hu := Real.log_le_log (by positivity) hn'
  rw [Real.log_mul hA.ne' (by linarith)] at hu
  change 1 + Real.log A ≤ Real.log (Real.log x) at hll
  refine (harmonic_le_one_add_log (n+1)).trans ?_
  linarith

/-- The cutoff beyond which the estimate holds is independent of d. -/
def Uniform : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ᶠ x : ℝ in atTop, ∀ d : ℕ, 1 < d →
    (∑ p ∈ (Icc 2 ⌊x⌋₊).filter Nat.Prime, if p ≡ 1 [MOD d] then (1:ℝ)/p else 0) /
      Real.log (Real.log x) ≤ K / d.totient

theorem uniform (hb : Input) : Uniform := by
  obtain ⟨C,B,hC,hB,h⟩ := hb
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let A := 2*B*C/Real.log 2
  have ha : 0 < A := by have : 0 < B := by linarith
                        unfold A; positivity
  refine ⟨2*A,by positivity,?_⟩
  filter_upwards [log_bound,(Real.tendsto_log_atTop.comp
    Real.tendsto_log_atTop).eventually (eventually_gt_atTop 0)] with x hx hl d hd
  let n := Nat.log 2 ⌊x⌋₊+1
  let S := ((Icc 2 ⌊x⌋₊).filter Nat.Prime).filter fun p => p ≡ 1 [MOD d]
  have hm : ∀ p ∈ S, Nat.log 2 (p/d) ∈ range n := by
    intro p hp
    have hu := (mem_Icc.mp (mem_filter.mp (mem_filter.mp hp).1).1).2
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right ((Nat.div_le_self p d).trans hu)))
  change 0 < Real.log (Real.log x) at hl
  rw [div_le_iff₀ hl,← sum_filter,← sum_fiberwise_of_maps_to hm]
  calc
    _ ≤ ∑ j ∈ range n, A / d.totient * ((j:ℝ)+1)⁻¹ := by
      apply sum_le_sum
      intro j _
      apply band hC hB h hd
      intro p hp
      obtain ⟨hp,hj⟩ := mem_filter.mp hp
      exact ⟨(mem_filter.mp (mem_filter.mp hp).1).2,(mem_filter.mp hp).2,hj⟩
    _ = A / d.totient * (harmonic n:ℝ) := by
      rw [← mul_sum,harmonic]
      push_cast
      rfl
    _ ≤ A / d.totient * (2 * Real.log (Real.log x)) :=
      mul_le_mul_of_nonneg_left hx (by positivity)
    _ = _ := by ring

end HarmonicBrun
