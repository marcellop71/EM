import EM.Population.PowerPredecessor
import EM.IK.Karamata
import EM.Population.FeedbackSelection

/-!
# Distinct choices when the greedy step fixes a residue

At a missed prime q the steps with multiplier one modulo q always have an
alternative multiplier which changes the state. If the missing primes have
summable reciprocals, a divergent reciprocal sum of such steps works
simultaneously for any finite list of missed primes.

See `docs/analysis/power_predecessor_2026-12-18.md` for the argument and scope.
-/

open Finset Mullin PowerPredecessor
open Filter hiding seq
open scoped Classical

namespace SilentChoices

/-- Primes in any reduced residue class carry a divergent reciprocal sum. -/
theorem ap_divergence {M a : ℕ} (hM : 1 < M) (ha : Nat.Coprime a M) :
    ¬ Summable (fun p : ℕ => if p.Prime ∧ p ≡ a [MOD M] then (1 : ℝ) / p else 0) := by
  intro hs
  let f (p : ℕ) := if p.Prime ∧ p ≡ a [MOD M] then (1 : ℝ) / p else 0
  let φ : ℝ := Nat.totient M
  have ht : 0 < φ := by
    unfold φ
    exact_mod_cast Nat.totient_pos.mpr (by omega : 0 < M)
  let ε := 1 / (2*φ)
  have he : 0 < ε := by unfold ε; positivity
  obtain ⟨x₀,_,h⟩ := IK.primesEquidistInAP_asymp_proved M a hM ha ε he
  have hlim : Tendsto (fun x : ℝ => ε * Real.log (Real.log x)) atTop atTop :=
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).const_mul_atTop he
  obtain ⟨x,hx,hbig⟩ := ((eventually_ge_atTop x₀).and
    (hlim.eventually (eventually_gt_atTop (∑' p, f p)))).exists
  let S := ((Icc 2 ⌊x⌋₊).filter Nat.Prime).filter (fun p => p % M = a % M)
  have hu : ∑ p ∈ S, (1 : ℝ) / p ≤ ∑' p, f p := by
    calc
      _ = ∑ p ∈ S, f p := by
        refine sum_congr rfl fun p hp => ?_
        obtain ⟨ht,hc⟩ := mem_filter.mp hp
        have hprime := (mem_filter.mp ht).2
        exact (ite_eq_left (And.intro hprime (show p ≡ a [MOD M] from hc))).symm
      _ ≤ _ := hs.sum_le_tsum _ (fun i _ => by unfold f; split <;> positivity)
  have hl := (abs_le.mp (h x hx)).1
  change -(ε * Real.log (Real.log x)) ≤ (∑ p ∈ S, (1 : ℝ) / p) -
    Real.log (Real.log x) / φ at hl
  have hε : Real.log (Real.log x) / φ = 2 * (ε * Real.log (Real.log x)) := by
    unfold ε
    field_simp
  linarith

/-- Under Weak Mullin, deleting the missed primes from this progression
still leaves divergent reciprocal mass in the actual order of selection. -/
theorem selected_ap (hw : WeakMullin) {M a : ℕ} (hM : 1 < M) (ha : Nat.Coprime a M) :
    ¬ Summable (fun i : ℕ => if seq (i+1) ≡ a [MOD M] then (1 : ℝ) / seq (i+1) else 0) := by
  intro hs
  have hd : Summable (fun i : ℕ => if seq i ≡ a [MOD M] then (1 : ℝ) / seq i else 0) :=
    (summable_nat_add_iff (f := fun i : ℕ =>
      if seq i ≡ a [MOD M] then (1 : ℝ) / seq i else 0) 1).mp hs
  let f (p : ℕ) := if p ≡ a [MOD M] then (1 : ℝ) / p else 0
  have hseq : Function.Injective seq := fun _ _ he => seq_injective _ _ he
  have hsum : Summable ((Set.range seq).indicator f) := by
    rw [← hseq.summable_iff (fun _ hn => Set.indicator_of_notMem hn _)]
    exact hd.congr (by intro i; simp [f])
  unfold WeakMullin at hw
  apply ap_divergence hM ha
  refine Summable.of_nonneg_of_le (fun p => ?_) (fun p => ?_) (hsum.add hw)
  · split <;> positivity
  · have hf : 0 ≤ f p := by unfold f; split <;> positivity
    have hu : 0 ≤ (1 : ℝ) / p := by positivity
    by_cases hr : p ∈ Set.range seq
    · rw [Set.indicator_of_mem hr]
      refine le_trans ?_ (le_add_of_nonneg_right (Set.indicator_nonneg (fun _ _ => by positivity) _))
      unfold f
      split_ifs <;> simp_all
    rw [Set.indicator_of_notMem hr,zero_add]
    split_ifs with hp
    · rw [Set.indicator_of_mem (show p ∈ MissingPrimes from
        ⟨hp.1,fun i he => hr ⟨i,he⟩⟩)]
    exact Set.indicator_nonneg (fun _ _ => by positivity) _

/-- The selected multiplier fixes every coordinate in F. At each one,
some larger prime factor would change that coordinate. The larger prime
may depend on the coordinate. -/
theorem simultaneous (hw : WeakMullin) (F : Finset ℕ) (hF : ∀ q ∈ F, q ∈ MissingPrimes) :
    ¬ Summable (fun i : ℕ => if ∀ q ∈ F, Choice q i then (1 : ℝ) / seq (i+1) else 0) := by
  let M := 2 * ∏ q ∈ F, q
  have hm : 1 < M := by
    have hh : 0 < ∏ q ∈ F, q := prod_pos fun q hq => (hF q hq).1.pos
    unfold M; omega
  intro hs
  apply selected_ap hw hm (Nat.coprime_one_left _)
  refine Summable.of_nonneg_of_le (fun i => ?_) (fun i => ?_) hs
  · split <;> positivity
  · by_cases h : seq (i+1) ≡ 1 [MOD M]
    · have hchoice (q : ℕ) (hq : q ∈ F) : Choice q i :=
        choice_of_fixed_step (hF q hq).1 (missing_not_dvd_prod (hF q hq) i)
          ((dvd_mul_of_dvd_right (dvd_prod_of_mem _ hq) 2).trans
            ((Nat.modEq_iff_dvd' (EuclidClasses.seq_nat_prime _).one_le).mp h.symm))
      rw [ite_eq_left h,ite_eq_left hchoice]
    · rw [ite_eq_right h]; split <;> positivity



open QuadraticStep FeedbackSelection

/-- Each unit class has divergent reciprocal mass after any fixed cutoff. -/
theorem selected_unit (hw : WeakMullin) {q : ℕ} [Fact q.Prime] {a : ZMod q}
    (ha : a ≠ 0) (N : ℕ) :
    ¬ Summable (fun i : ℕ => if N ≤ i ∧ (seq (i+1) : ZMod q) = a
      then (1 : ℝ) / seq (i+1) else 0) := by
  have hc : Nat.Coprime a.val q := (ZMod.isUnit_iff_coprime _ _).mp
    (by rw [ZMod.natCast_zmod_val]; exact isUnit_iff_ne_zero.mpr ha)
  intro hs
  apply selected_ap hw (Fact.out : q.Prime).one_lt hc
  rw [← summable_nat_add_iff N]
  refine ((summable_nat_add_iff N).mpr hs).congr ?_
  intro i
  simp [← ZMod.natCast_eq_natCast_iff]

/-- At every odd prime, no single cofactor residue can account for
all but finite reciprocal mass, whether that prime appears or not. -/
theorem cofactor_escape (hw : WeakMullin) {q : ℕ} (hq : q.Prime) (hq2 : 2 < q)
    (a : ZMod q) :
    ¬ Summable (fun i => if (cofactor i : ZMod q) ≠ a
      then (1 : ℝ) / seq (i+1) else 0) := by
  let : Fact q.Prime := ⟨hq⟩
  have H : ∃ u : ZMod q, u ≠ 0 ∧ ∃ N : ℕ, ∀ i ≥ N, (prod i : ZMod q) + 1 ≠ u*a := by
    by_cases h0 : a = 0
    · obtain ⟨N,hN⟩ := SecondChances.exists_stage_no_hit (Set.finite_singleton q)
      refine ⟨1,one_ne_zero,N,fun i hi => ?_⟩
      rw [h0,mul_zero, ← Nat.cast_one, ← Nat.cast_add, ne_eq, ZMod.natCast_eq_zero_iff]
      exact hN _ hi q (Set.mem_singleton _) hq
    by_cases h : ∃ k, seq k = q
    · obtain ⟨k,hk⟩ := h
      have h2 : (2 : ZMod q) ≠ 0 := by
        have hnd := Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) hq2
        simpa using mt (ZMod.natCast_eq_zero_iff 2 q).mp hnd
      refine ⟨2/a,div_ne_zero h2 h0,k,fun i hi => ?_⟩
      have hd : q ∣ prod i := hk ▸ seq_dvd_prod k i hi
      rw [(ZMod.natCast_eq_zero_iff _ _).mpr hd,zero_add,div_mul_cancel₀ _ h0]
      exact fun he => one_ne_zero (show (1 : ZMod q) = 0 by linear_combination -he)
    · have hmiss : q ∈ MissingPrimes := ⟨hq, fun k he => h ⟨k,he⟩⟩
      refine ⟨a⁻¹, inv_ne_zero h0, 0, fun i _ => ?_⟩
      rw [inv_mul_cancel₀ h0]
      exact fun he => missing_walkZ_ne_zero hmiss i (add_right_cancel
        (he.trans (zero_add _).symm))
  obtain ⟨u,hu,N,hN⟩ := H
  intro hs
  apply selected_unit hw hu N
  refine Summable.of_nonneg_of_le (fun i => ?_) (fun i => ?_) hs
  · split <;> positivity
  · split_ifs with h h' <;> try first | exact le_rfl | positivity
    exfalso
    have hh := congrArg (fun x : ℕ => (x : ZMod q)) (seq_mul_cofactor i)
    push_cast at hh
    rw [h.2,not_not.mp h'] at hh
    exact hN i h.1 hh.symm

/-- Weak Mullin alone proves the cofactor deviation rung. -/
theorem noAutonomousTail_of_weakMullin (hw : WeakMullin) : NoAutonomousTail := by
  intro q N hq _ hq5 _
  by_contra! h
  apply cofactor_escape hw hq (by omega) 1
  apply summable_of_ne_finset_zero (s := range N)
  intro i hi
  rw [mem_range] at hi
  exact ite_eq_right (h i (by omega))

end SilentChoices
