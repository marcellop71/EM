import EM.Population.ShiftedPrimes
import EM.Population.FirstSight

/-!
# Allow a bounded number of missing factors in p-1

We can ignore multiplicities, ignore all factors above a fixed bound Y,
and allow any B further exceptions, separately for each sampled prime.
The budget B must be independent of Y. No hit of p is required.
-/

open Filter hiding seq
open Mullin EuclidClasses Finset PredecessorSieve FirstSight
open scoped Classical Topology

noncomputable section
namespace Uncovered

variable {F : Finset ℕ} {Y N B : ℕ} {δ : ℝ}

def leftOut (Y N p : ℕ) := (p-1).primeFactors.filter fun r => r ≤ Y ∧ ¬r ∣ prod N

def sample (B Y N p : ℕ) : Prop := p ≡ 1 [MOD 2] ∧ (leftOut Y N p).card ≤ B

private theorem scale : Tendsto (fun x => Real.log (Real.log x)) atTop atTop :=
  Real.tendsto_log_atTop.comp Real.tendsto_log_atTop

private theorem odd {r : ℕ} (hr : r ∈ MissingPrimes) : Odd r :=
  Nat.odd_iff.mpr (hr.1.eq_two_or_odd.resolve_left (fun h => hr.2 0 (seq_zero.trans h.symm)))

private theorem model_bound (F : Finset ℕ) (B : ℕ) :
    ∀ᶠ x in atTop, ∀ T : ℕ → Prop,
      (∀ p : ℕ, Nat.Prime p → T p → p ≡ 1 [MOD 2] ∧ (F.filter fun r => p ≡ 1 [MOD r]).card ≤ B) →
      (1/2:ℝ)^B * mass T x ≤ model (1/2) 2 F x := by
  filter_upwards [scale.eventually (eventually_gt_atTop 0)] with x hx T hT
  simp only [model,avg,mass,← mul_div_assoc,mul_sum]
  apply div_le_div_of_nonneg_right _ hx.le
  apply sum_le_sum
  intro p hp
  have hp' := (mem_filter.mp hp).2
  have hn : (0:ℝ) ≤ ∏ r ∈ F, factor (1/2) r p := by
    apply prod_nonneg
    intro r _
    unfold factor
    split <;> norm_num
  by_cases h : T p
  · rw [ite_eq_left h,ite_eq_left (hT p hp' h).1,← mul_div_assoc,mul_one]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    unfold factor
    rw [← prod_filter,prod_const]
    apply pow_le_pow_of_le_one (by norm_num) (by norm_num)
    exact (hT p hp' h).2
  rw [ite_eq_right h,mul_zero]
  split <;> positivity

def Frequent (B : ℕ) (δ : ℝ) :=
  ∀ Y : ℕ, ∃ᶠ x in atTop, ∃ N, δ ≤ mass (sample B Y N) x

/-- The sample can vary with x. It need only meet at most B
progressions from the fixed list of misses. -/
theorem bound_of_sample (hδ : 0 < δ) (hf : (F : Set ℕ) ⊆ MissingPrimes)
    (h : ∃ᶠ x in atTop, ∃ T : ℕ → Prop, δ ≤ mass T x ∧
      ∀ p : ℕ, Nat.Prime p → T p → p ≡ 1 [MOD 2] ∧ (F.filter fun r => p ≡ 1 [MOD r]).card ≤ B) :
    weight F ≤ -2 * Real.log ((1/2:ℝ)^B * δ) := by
  have hl := model_limit (1/2) F (by decide : 1 < 2)
    (fun r hr => ⟨(hf hr).1,Nat.coprime_two_left.mpr (odd (hf hr))⟩)
  rw [show Nat.totient 2 = 1 by decide,Nat.cast_one,div_one,one_mul] at hl
  have hb : (1/2:ℝ)^B * δ ≤ density (1/2) F := by
    refine le_of_tendsto_of_tendsto_of_frequently tendsto_const_nhds hl ?_
    apply (h.and_eventually (model_bound F B)).mono
    rintro x ⟨⟨T,ht,hT⟩,hx⟩
    exact (mul_le_mul_of_nonneg_left ht (by positivity)).trans (hx T hT)
  have he := hb.trans (density_le (by norm_num) (by norm_num) fun _ hr => (hf hr).1)
  have ht := (Real.log_le_iff_le_exp (by positivity)).mpr he
  linarith

theorem bound (hδ : 0 < δ) (h : Frequent B δ) (hf : (F : Set ℕ) ⊆ MissingPrimes) :
    weight F ≤ -2 * Real.log ((1/2:ℝ)^B * δ) := by
  let Y := F.sup id
  refine bound_of_sample hδ hf ((h Y).mono ?_)
  rintro x ⟨N,hN⟩
  refine ⟨sample B Y N,hN,?_⟩
  intro p hp' h
  refine ⟨h.1,le_trans (card_le_card ?_) h.2⟩
  intro r hr
  obtain ⟨hr,ha⟩ := mem_filter.mp hr
  have hd := (Nat.modEq_iff_dvd' hp'.pos).mp ha.symm
  exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨(hf hr).1,hd,
    by have := hp'.one_lt; omega⟩,le_sup (f := id) hr,missing_not_dvd_prod (hf hr) N⟩

theorem weak_of_frequent (hδ : 0 < δ) (h : Frequent B δ) : WeakMullin := by
  rw [FirstSight.weak_iff (by norm_num : (0:ℝ) < 1/2) (by norm_num)]
  exact ⟨_,(ceiling_iff (by norm_num) (by norm_num) _).mpr (fun _ => bound hδ h)⟩

/-- If WM fails, all time horizons fail simultaneously for a
sufficiently large fixed factor cutoff and all large prime cutoffs. -/
theorem obstruction (hw : ¬WeakMullin) (B : ℕ) (hδ : 0 < δ) :
    ∃ Y : ℕ, ∀ᶠ x in atTop, ∀ N, mass (sample B Y N) x < δ := by
  have hn : ¬Frequent B δ := fun h => hw (weak_of_frequent hδ h)
  simpa only [Frequent,not_forall,not_frequently,not_exists,not_le] using hn

private def tail (Y : ℕ) (F : Finset ℕ) :=
  ((range (Y+1)).filter (· ∈ MissingPrimes)) \ F

private theorem missed {r : ℕ} (hr : r ∈ tail Y F) : r ∈ MissingPrimes :=
  (mem_filter.mp (mem_sdiff.mp hr).1).2

private theorem cover_tail (Y : ℕ) (F : Finset ℕ) :
    ∃ N, ∀ x : ℝ, 0 < Real.log (Real.log x) →
      mass (fun p => p ≡ 1 [MOD 2]) x ≤ mass (sample F.card Y N) x +
        ∑ r ∈ tail Y F, mass (fun p => p ≡ 1 [MOD r]) x := by
  have he (r : ℕ) : ∃ i, (∃ j, seq j = r) → seq i = r := by
    by_cases h : ∃ j, seq j = r
    · obtain ⟨i,hi⟩ := h
      exact ⟨i,fun _ => hi⟩
    exact ⟨0,fun h' => (h h').elim⟩
  choose f hf using he
  let N := (range (Y+1)).sup f
  refine ⟨N,fun x hx => cover_at hx ?_⟩
  intro p _ hp ha
  by_cases h : leftOut Y N p ⊆ F
  · exact Or.inl ⟨ha,card_le_card h⟩
  obtain ⟨r,hr,hf'⟩ := Finset.not_subset.mp h
  obtain ⟨hr,hy,hn⟩ := mem_filter.mp hr
  have hy' := mem_range.mpr (Nat.lt_succ_of_le hy)
  have hm : r ∈ MissingPrimes := by
    refine ⟨Nat.prime_of_mem_primeFactors hr,fun i hi => hn ?_⟩
    have hh := seq_dvd_prod (f r) N (le_sup (f := f) hy')
    rwa [hf r ⟨i,hi⟩] at hh
  exact Or.inr ⟨r,mem_sdiff.mpr ⟨mem_filter.mpr ⟨hy',hm⟩,hf'⟩,
    ((Nat.modEq_iff_dvd' hp.pos).mpr (Nat.dvd_of_mem_primeFactors hr)).symm⟩

private theorem odd_limit :
    Tendsto (mass (fun p => p ≡ 1 [MOD 2])) atTop (𝓝 1) := by
  have hh := progression 2 (by decide)
  rwa [show Nat.totient 2 = 1 by decide,Nat.cast_one,div_one] at hh

private theorem small_tail (hw : WeakMullin) {ε : ℝ} (hε : 0 < ε) :
    ∃ F : Finset ℕ, ∀ Y : ℕ, ∑ r ∈ tail Y F, 1 / (r.totient:ℝ) < ε := by
  have hs := ShiftedPrimes.summable_of_pos (ShiftedPrimes.weak_iff_positive.mp hw)
  obtain ⟨F,hF⟩ := (summable_iff_vanishing.mp hs) (Set.Iio ε) (Iio_mem_nhds hε)
  refine ⟨F,fun Y => ?_⟩
  have he : (∑ r ∈ tail Y F, 1 / (r.totient:ℝ)) =
      ∑ r ∈ tail Y F, ShiftedPrimes.cost MissingPrimes r := by
    apply sum_congr rfl
    intro r hr
    rw [ShiftedPrimes.cost,ite_eq_left (missed hr).1,ShiftedPrimes.modulus,ite_eq_left (missed hr)]
  rw [he]
  exact hF (tail Y F) disjoint_sdiff.symm

/-- Under WM choose a single budget for any desired density below
one. At every fixed Y, a single time N works at all large x. -/
theorem full (hw : WeakMullin) (hδ : δ < 1) :
    ∃ B, ∀ Y : ℕ, ∃ N, ∀ᶠ x in atTop, δ < mass (sample B Y N) x := by
  obtain ⟨F,hF⟩ := small_tail hw (sub_pos.mpr hδ)
  refine ⟨F.card,fun Y => ?_⟩
  obtain ⟨N,hN⟩ := cover_tail Y F
  have ht := tendsto_finsetSum (tail Y F) (fun r hr => progression r (missed hr).1.one_lt)
  have hh := (odd_limit.sub ht).eventually_const_lt (show δ < 1 -
    ∑ r ∈ tail Y F, (1:ℝ)/r.totient by linarith [hF Y])
  refine ⟨N,?_⟩
  filter_upwards [hh,scale.eventually (eventually_gt_atTop 0)] with x hx hx'
  exact hx.trans_le (sub_le_iff_le_add.mpr (hN x hx'))

theorem weak_iff : WeakMullin ↔ ∃ B δ, 0 < δ ∧ Frequent B δ := by
  refine ⟨fun hw => ?_,fun ⟨_,_,hd,h⟩ => weak_of_frequent hd h⟩
  obtain ⟨B,hB⟩ := full hw (by norm_num : (1:ℝ)/2 < 1)
  refine ⟨B,1/2,by norm_num,fun Y => ?_⟩
  obtain ⟨N,hN⟩ := hB Y
  exact hN.frequently.mono fun _ hx => ⟨N,hx.le⟩

/-- With the uniform harmonic input, the same budget can also be
used when Y depends arbitrarily on x, including Y = floor x. -/
theorem full_uniform (hu : HarmonicBrun.Uniform) (hw : WeakMullin) (hδ : δ < 1) :
    ∃ B, ∀ᶠ x in atTop, ∀ Y : ℕ, ∃ N, δ < mass (sample B Y N) x := by
  obtain ⟨K,hK,hh⟩ := hu
  obtain ⟨c,hc,hc'⟩ := exists_between hδ
  obtain ⟨F,hF⟩ := small_tail hw (div_pos (sub_pos.mpr hc) hK)
  refine ⟨F.card,?_⟩
  filter_upwards [hh,odd_limit.eventually_const_lt hc',
    scale.eventually (eventually_gt_atTop 0)] with x hx ho hx' Y
  obtain ⟨N,hN⟩ := cover_tail Y F
  have he : (∑ r ∈ tail Y F, mass (fun p => p ≡ 1 [MOD r]) x) < c - δ := by
    refine lt_of_le_of_lt ?_ ((lt_div_iff₀ hK).mp (hF Y))
    rw [sum_mul]
    apply sum_le_sum
    intro r hr
    rw [mul_comm,← mul_div_assoc,mul_one]
    convert hx r (missed hr).1.one_lt using 1
    unfold mass
    congr 1
    apply sum_congr rfl
    intro p _
    by_cases ha : p ≡ 1 [MOD r] <;> simp [ha]
  refine ⟨N,?_⟩
  linarith [hN x hx']

/-- The order of the two quantifiers distinguishes WM from finitely
many misses. Here the budget is chosen before the desired density. -/
def Fixed (B : ℕ) := ∀ δ : ℝ, δ < 1 → Frequent B δ

def multiple (F : Finset ℕ) := 2 * ∏ r ∈ F, r

private theorem multiple_gt (hf : (F : Set ℕ) ⊆ MissingPrimes) :
    1 < multiple F := by
  have hh : 0 < ∏ r ∈ F, r := prod_pos fun r hr => (hf hr).1.pos
  unfold multiple
  omega

/-- If F contains more than B permanent misses, one fixed
progression is disjoint from every sample at a suitable Y. -/
theorem gap (hf : (F : Set ℕ) ⊆ MissingPrimes) (hb : B < F.card)
    (h : Frequent B δ) : δ ≤ 1 - 1 / ((multiple F).totient:ℝ) := by
  let Y := F.sup id
  have hl := odd_limit.sub (progression _ (multiple_gt hf))
  refine le_of_tendsto_of_tendsto_of_frequently tendsto_const_nhds hl ?_
  apply ((h Y).and_eventually (scale.eventually (eventually_gt_atTop 0))).mono
  rintro x ⟨⟨N,hN⟩,hx⟩
  refine hN.trans ?_
  simp only [mass,← sub_div,← sum_sub_distrib]
  apply div_le_div_of_nonneg_right _ hx.le
  apply sum_le_sum
  intro p hp
  have hp' := (mem_filter.mp hp).2
  by_cases ha : p ≡ 1 [MOD multiple F]
  · have hd := (Nat.modEq_iff_dvd' hp'.pos).mp ha.symm
    have ho : p ≡ 1 [MOD 2] :=
      ((Nat.modEq_iff_dvd' hp'.pos).mpr ((dvd_mul_right 2 _).trans hd)).symm
    have hsub : F ⊆ leftOut Y N p := by
      intro r hr
      have hh : r ∣ ∏ r ∈ F, r := dvd_prod_of_mem id hr
      have hd' : r ∣ p-1 := hh.trans ((dvd_mul_left _ 2).trans hd)
      exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨(hf hr).1,hd',
        by have := hp'.one_lt; omega⟩,le_sup (f := id) hr,missing_not_dvd_prod (hf hr) N⟩
    have hn : ¬sample B Y N p := fun h => hb.not_ge ((card_le_card hsub).trans h.2)
    simp [ha,ho,hn]
  by_cases hs : sample B Y N p
  · simp [ha,hs,hs.1]
  rw [ite_eq_right hs,ite_eq_right ha,sub_zero]
  split <;> positivity

theorem fixed_iff : Fixed B ↔
    ∀ F : Finset ℕ, (F : Set ℕ) ⊆ MissingPrimes → F.card ≤ B := by
  constructor
  · intro h F hf
    by_contra! hlt
    have ht : 0 < (multiple F).totient := Nat.totient_pos.mpr
      (lt_trans Nat.zero_lt_one (multiple_gt hf))
    have hu : 1 - 1 / ((multiple F).totient:ℝ) < 1 := sub_lt_self _ (by positivity)
    obtain ⟨δ,hd,hd'⟩ := exists_between hu
    exact hd.not_ge (gap hf hlt (h δ hd'))
  intro h δ hd Y
  let F := (range (Y+1)).filter (· ∈ MissingPrimes)
  have hc : F.card ≤ B := h F (fun _ hr => (mem_filter.mp hr).2)
  obtain ⟨N,hN⟩ := cover_tail Y F
  have ht : tail Y F = ∅ := by simp [tail,F]
  apply Eventually.frequently
  filter_upwards [odd_limit.eventually_const_lt hd,
    scale.eventually (eventually_gt_atTop 0)] with x hx hx'
  refine ⟨N,hx.le.trans ?_⟩
  have hh := hN x hx'
  rw [ht,sum_empty,add_zero] at hh
  refine hh.trans ?_
  simpa only [sum_empty,add_zero] using cover_at (A := sample F.card Y N)
    (B := sample B Y N) (F := ∅) (C := fun _ _ => False) hx'
    (fun _ _ _ ha => Or.inl ⟨ha.1,ha.2.trans hc⟩)

theorem finite_iff : MissingFinite ↔ ∃ B, Fixed B := by
  constructor
  · intro h
    have hh : MissingPrimes.Finite := h
    refine ⟨hh.toFinset.card,fixed_iff.mpr fun F hf => card_le_card ?_⟩
    exact fun _ hr => hh.mem_toFinset.mpr (hf hr)
  rintro ⟨B,h⟩
  by_contra hi
  obtain ⟨F,hF,hb⟩ := Set.Infinite.exists_subset_card_eq (s := MissingPrimes) hi (B+1)
  have hh := fixed_iff.mp h F hF
  omega

theorem mullin_iff : MullinConjecture ↔ Fixed 0 := by
  rw [fixed_iff]
  constructor
  · intro hm F hf
    rw [mc_implies_missing_empty hm,Set.subset_empty_iff,Finset.coe_eq_empty] at hf
    simp [hf]
  intro h r hr
  by_contra hn
  have hp := (MullinGroup.isPrime_iff_natPrime r).mp hr
  have hs : r ∈ MissingPrimes := ⟨hp,fun k he => hn ⟨k,he⟩⟩
  have hh := h {r} (by simpa)
  simp at hh

end Uncovered
