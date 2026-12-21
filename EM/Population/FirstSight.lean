import EM.Population.PredecessorSieve

/-!
# Primes at their first appearance and a fractional penalty for failed tests

A prime can contribute even when it loses to a smaller prime. Each fixed
test at r is exact from the time r is selected. If r is never selected,
every appearance in the progression 1 mod r pays the penalty. A finite
set of permanent misses thus gives an explicit upper bound independent
of both the sample and the time horizon.
-/

open Filter hiding seq
open Finset Mullin EuclidClasses PredecessorSieve
open scoped Classical Topology

noncomputable section
namespace FirstSight

variable {i p r m N : ℕ} {F : Finset ℕ} {t x : ℝ}

def first (i p : ℕ) : Prop := p ∣ prod i+1 ∧ ∀ j < i, ¬p ∣ prod j+1

def seen (N p : ℕ) : Prop := ∃ i < N, first i p

def fails (r p : ℕ) : Prop :=
  p ≡ 1 [MOD r] ∧ ∃ i, first i p ∧ ¬(prod i+1)/p ≡ 1 [MOD r]

theorem unique {j : ℕ} (hi : first i p) (hj : first j p) : i = j := by
  rcases lt_trichotomy i j with h|h|h
  · exact (hj.2 i h hi.1).elim
  · exact h
  exact (hi.2 j h hj.1).elim

theorem seen_iff : seen N p ↔ ∃ i < N, p ∣ prod i+1 := by
  refine ⟨fun ⟨i,hi,h⟩ => ⟨i,hi,h.1⟩,?_⟩
  rintro ⟨i,hi,h⟩
  have he : ∃ j, p ∣ prod j+1 := ⟨i,h⟩
  exact ⟨Nat.find he,lt_of_le_of_lt (Nat.find_min' he h) hi,Nat.find_spec he,
    fun _ hj => Nat.find_min he hj⟩

theorem test (h : first i p) (ha : p ≡ 1 [MOD r]) :
    (prod i+1)/p ≡ 1 [MOD r] ↔ r ∣ prod i := by
  have he := ha.mul_right ((prod i+1)/p)
  rw [Nat.mul_div_cancel' h.1,one_mul] at he
  rw [← Nat.modEq_zero_iff_dvd]
  exact ⟨fun hc => Nat.ModEq.add_right_cancel' 1 (he.trans hc),
    fun hp => he.symm.trans (hp.add_right 1)⟩

theorem failure_iff (h : first i p) :
    fails r p ↔ p ≡ 1 [MOD r] ∧ ¬r ∣ prod i := by
  constructor
  · rintro ⟨ha,j,hj,hc⟩
    obtain rfl := unique h hj
    exact ⟨ha,fun hd => hc ((test h ha).mpr hd)⟩
  rintro ⟨ha,hn⟩
  exact ⟨ha,i,h,fun hc => hn ((test h ha).mp hc)⟩

theorem at_miss (hr : r ∈ MissingPrimes) (h : seen N p) :
    fails r p ↔ p ≡ 1 [MOD r] := by
  obtain ⟨i,_,hi⟩ := h
  rw [failure_iff hi,and_iff_left (missing_not_dvd_prod hr i)]

/-- All failures at a captured r come from a finite union of finite
sets of prime divisors. There is no bound on the sizes of these primes. -/
theorem finite (hr : r ∈ Set.range seq) :
    {p : ℕ | Nat.Prime p ∧ fails r p}.Finite := by
  obtain ⟨k,rfl⟩ := hr
  refine ((range k).biUnion fun i => (prod i+1).primeFactors).finite_toSet.subset ?_
  rintro p ⟨hp,ha,i,hi,hc⟩
  have hl : i < k := lt_of_not_ge fun h => hc ((test hi ha).mpr (seq_dvd_prod _ _ h))
  exact mem_biUnion.mpr ⟨i,mem_range.mpr hl,Nat.mem_primeFactors.mpr ⟨hp,hi.1,by omega⟩⟩

/-- Count a prime only once, whatever its number of appearances. -/
def avg (f : ℕ → ℝ) (x : ℝ) :=
  (∑ p ∈ (Icc 2 ⌊x⌋₊).filter Nat.Prime, f p / p) / Real.log (Real.log x)

def factor (t : ℝ) (r p : ℕ) : ℝ := if p ≡ 1 [MOD r] then t else 1

def model (t : ℝ) (m : ℕ) (F : Finset ℕ) (x : ℝ) : ℝ :=
  avg (fun p => if p ≡ 1 [MOD m] then ∏ r ∈ F, factor t r p else 0) x

def density (t : ℝ) (F : Finset ℕ) : ℝ :=
  ∏ r ∈ F, (1 - (1-t)/(r.totient:ℝ))

private theorem model_insert (hc : m.Coprime r) (hr : r ∉ F) (x : ℝ) :
    model t m (insert r F) x = model t m F x - (1-t)*model t (m*r) F x := by
  simp only [model,avg,← mul_div_assoc, mul_sum, ← sub_div, ← sum_sub_distrib]
  congr 1
  apply sum_congr rfl
  intro p _
  simp only [← Nat.modEq_and_modEq_iff_modEq_mul hc,prod_insert hr]
  by_cases hm : p ≡ 1 [MOD m] <;> by_cases hp : p ≡ 1 [MOD r] <;>
    simp [hm,hp,factor]
  ring

/-- Fixed progressions only. The prime sample will be allowed to
vary with x after computing this comparison limit. -/
theorem model_limit (t : ℝ) (F : Finset ℕ) (hm : 1 < m)
    (hf : ∀ r ∈ F, Nat.Prime r ∧ m.Coprime r) :
    Tendsto (model t m F) atTop (𝓝 ((1/(m.totient:ℝ))*density t F)) := by
  induction F using Finset.induction_on generalizing m with
  | empty =>
    have he : model t m ∅ = mass (fun p => p ≡ 1 [MOD m]) := by
      ext x
      simp [model,avg,mass,ite_div]
    simpa [he,density] using progression m hm
  | insert r F hr ih =>
    obtain ⟨hp,hc⟩ := hf r (mem_insert_self _ _)
    have hf' := fun p (h : p ∈ F) => hf p (mem_insert_of_mem h)
    have hu := ih hm hf'
    have hv := ih (show 1 < m*r from one_lt_mul_of_lt_of_le hm hp.pos) (by
      intro p h
      obtain ⟨hp',hc'⟩ := hf' p h
      exact ⟨hp',hc'.mul_left ((Nat.coprime_primes hp hp').mpr (fun he => hr (he ▸ h)))⟩)
    rw [show model t m (insert r F) = _ from funext (model_insert (t := t) hc hr)]
    convert hu.sub (hv.const_mul (1-t)) using 2
    rw [density,prod_insert hr,Nat.totient_mul hc,Nat.cast_mul]
    unfold density
    simp only [div_eq_mul_inv,mul_inv]
    ring

def count (F : Finset ℕ) (p : ℕ) := (F.filter fun r => fails r p).card

/-- S can be the primes seen in a finite prefix or any subsample. -/
def score (t : ℝ) (F : Finset ℕ) (S : ℕ → Prop) (x : ℝ) :=
  avg (fun p => if p ≡ 1 [MOD 2] ∧ S p then t^(count F p) else 0) x

def appears (p : ℕ) : Prop := ∃ i, first i p

def missing (F : Finset ℕ) := F.filter fun r => r ∈ MissingPrimes

private theorem scale : Tendsto (fun x => Real.log (Real.log x)) atTop atTop :=
  Real.tendsto_log_atTop.comp Real.tendsto_log_atTop

private theorem mask_limit (t : ℝ) (F : Finset ℕ) :
    Tendsto (model t 2 (missing F)) atTop (𝓝 (density t (missing F))) := by
  have ht := model_limit t (missing F) (by decide : 1 < 2) (by
    intro r hr
    have hh := (mem_filter.mp hr).2
    have ho := hh.1.eq_two_or_odd.resolve_left (fun h => hh.2 0 (seq_zero.trans h.symm))
    exact ⟨hh.1,Nat.coprime_two_left.mpr (Nat.odd_iff.mpr ho)⟩)
  rwa [show Nat.totient 2 = 1 by decide,Nat.cast_one,div_one,one_mul] at ht

theorem product (h : appears p) (t : ℝ) (F : Finset ℕ) :
    ∏ r ∈ missing F, factor t r p = t^(count (missing F) p) := by
  obtain ⟨i,hi⟩ := h
  have he (r : ℕ) (hr : r ∈ missing F) :
      factor t r p = if fails r p then t else 1 := by
    simp only [factor,at_miss (mem_filter.mp hr).2
      (show seen (i+1) p from ⟨i,Nat.lt_succ_self _,hi⟩)]
  rw [prod_congr rfl he,← prod_filter,prod_const,count]

private theorem count_le (p : ℕ) (F : Finset ℕ) : count (missing F) p ≤ count F p :=
  card_le_card (filter_subset_filter _ (filter_subset _ _))

/-- Uniform in the sample, including the time horizon, which can be
chosen after x. No density hypothesis on the selected primes. -/
theorem upper (ht : 0 ≤ t) (hu : t ≤ 1) (F : Finset ℕ) :
    ∀ᶠ x in atTop, ∀ S : ℕ → Prop, (∀ p, S p → appears p) →
      score t F S x ≤ model t 2 (missing F) x := by
  filter_upwards [scale.eventually (eventually_gt_atTop 0)] with x hx S hs
  apply div_le_div_of_nonneg_right _ hx.le
  apply sum_le_sum
  intro p _
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  by_cases hp : p ≡ 1 [MOD 2]
  · simp only [hp, true_and, ↓reduceIte]
    split
    · next h =>
        rw [product (hs p h)]
        exact pow_le_pow_of_le_one ht hu (count_le p F)
    apply prod_nonneg
    intro r _
    unfold factor
    split <;> positivity
  simp [hp]

/-- Every sample is bounded by the sample of all appearances. -/
theorem mono (ht : 0 ≤ t) (F : Finset ℕ) :
    ∀ᶠ x in atTop, ∀ S : ℕ → Prop, (∀ p, S p → appears p) →
      score t F S x ≤ score t F appears x := by
  filter_upwards [scale.eventually (eventually_gt_atTop 0)] with x hx S hs
  apply div_le_div_of_nonneg_right _ hx.le
  apply sum_le_sum
  intro p _
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  by_cases hp : S p
  · simp [hp,hs p hp]
  simp only [hp,and_false,ite_false]
  split <;> positivity

theorem seen_sub (N p : ℕ) (hp : seen N p) : appears p := by
  obtain ⟨i,_,hi⟩ := hp
  exact ⟨i,hi⟩

/-- No uniform bound on the time of first appearance is needed. -/
theorem prefix_max (x t : ℝ) (F : Finset ℕ) :
    ∃ N, score t F (seen N) x = score t F appears x := by
  have h (p : ℕ) : ∃ i, appears p → first i p := by
    by_cases h : appears p
    · obtain ⟨i,hi⟩ := h
      exact ⟨i,fun _ => hi⟩
    exact ⟨0,fun h' => (h h').elim⟩
  choose f hf using h
  let S := (Icc 2 ⌊x⌋₊).filter Nat.Prime
  refine ⟨S.sup f+1,?_⟩
  unfold score avg
  congr 1
  apply sum_congr rfl
  intro p hp
  have he : seen (S.sup f+1) p ↔ appears p := ⟨seen_sub _ p,fun h =>
    ⟨f p,Nat.lt_succ_of_le (le_sup (f := f) (show p ∈ S from hp)),hf p h⟩⟩
  simp [he]

def unseen (p : ℕ) := p ≡ 1 [MOD 2] ∧ ¬appears p

theorem unseen_zero (hw : WeakMullin) : Tendsto (mass unseen) atTop (𝓝 0) := by
  have hh : Summable (fun p => if p ∈ MissingPrimes then (1:ℝ)/p else 0) :=
    hw.congr (by intro i; simp only [Set.indicator_apply])
  have hl := zero_of_summable hh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hl ?_ ?_
  · filter_upwards [scale.eventually (eventually_gt_atTop 0)] with x hx
    apply div_nonneg _ hx.le
    exact sum_nonneg fun _ _ => by split <;> positivity
  filter_upwards [scale.eventually (eventually_gt_atTop 0)] with x hx
  apply div_le_div_of_nonneg_right _ hx.le
  apply sum_le_sum
  intro p hp
  by_cases hu : unseen p
  · have hm : p ∈ MissingPrimes := by
      refine ⟨(mem_filter.mp hp).2,?_⟩
      rintro (_|i) rfl
      · exact (by decide : ¬2 ≡ 1 [MOD 2]) (seq_zero ▸ hu.1)
      exact hu.2 (seen_sub (i+1) _ (seen_iff.mpr ⟨i,Nat.lt_succ_self _,
        QuadraticStep.seq_succ_dvd_euclid _⟩))
    rw [ite_eq_left hu,ite_eq_left hm]
  rw [ite_eq_right hu]
  split <;> positivity

private def early (F : Finset ℕ) (p : ℕ) :=
  p.Prime ∧ ∃ r ∈ F, r ∈ Set.range seq ∧ fails r p

private theorem early_zero (F : Finset ℕ) : Tendsto (mass (early F)) atTop (𝓝 0) := by
  have hf : {p | early F p}.Finite := by
    refine ((F.filter (· ∈ Set.range seq)).finite_toSet.biUnion
      (t := fun r => {p | Nat.Prime p ∧ fails r p})
      (fun r hr => finite (mem_filter.mp hr).2)).subset ?_
    rintro p ⟨hp,r,hr,hs,hh⟩
    exact Set.mem_iUnion₂.mpr ⟨r,mem_filter.mpr ⟨hr,hs⟩,hp,hh⟩
  apply zero_of_summable
  apply summable_of_ne_finset_zero (s := hf.toFinset)
  exact fun p hp => ite_eq_right (fun h => hp (hf.mem_toFinset.mpr h))

private theorem lower (ht : 0 ≤ t) (hu : t ≤ 1) (hf : ∀ r ∈ F, Nat.Prime r) :
    ∀ᶠ x in atTop, model t 2 (missing F) x - mass unseen x - mass (early F) x ≤
      score t F appears x := by
  filter_upwards [scale.eventually (eventually_gt_atTop 0)] with x hx
  simp only [model,score,avg,mass,← sub_div,← sum_sub_distrib]
  apply div_le_div_of_nonneg_right _ hx.le
  apply sum_le_sum
  intro p hp
  have h1 : (∏ r ∈ missing F, factor t r p) ≤ 1 := by
    apply prod_le_one₀
    · intro r _; unfold factor; split <;> positivity
    intro r _; unfold factor; split <;> first | exact hu | exact le_rfl
  have hn := div_le_div_of_nonneg_right h1 (Nat.cast_nonneg (α := ℝ) p)
  by_cases h : p ≡ 1 [MOD 2]
  · simp only [h,true_and,ite_true]
    by_cases ha : appears p
    · simp only [ite_eq_left ha,ite_eq_right (show ¬unseen p from fun u => u.2 ha),sub_zero]
      by_cases he : early F p
      · rw [ite_eq_left he]
        exact (sub_nonpos.mpr hn).trans (by positivity)
      have hc : count (missing F) p = count F p := by
        unfold count
        congr 1
        apply Subset.antisymm (filter_subset_filter _ (filter_subset _ _))
        intro r hr
        obtain ⟨hr,hr'⟩ := mem_filter.mp hr
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨hr,hf r hr,fun i hi =>
          he ⟨(mem_filter.mp hp).2,r,hr,⟨i,hi⟩,hr'⟩⟩,hr'⟩
      rw [ite_eq_right he,sub_zero,product ha,hc]
    rw [ite_eq_right ha,zero_div,ite_eq_left (show unseen p from ⟨h,ha⟩)]
    exact sub_nonpos.mpr ((sub_nonpos.mpr hn).trans (by split <;> positivity))
  simp only [h,false_and,ite_false,zero_div]
  exact sub_nonpos.mpr ((sub_nonpos.mpr (by split <;> positivity)).trans (by split <;> positivity))

/-- If the unseen primes have zero upper harmonic density, the
asymptotic score measures just the permanent misses in the list. -/
theorem limit_of_coverage (hc : Tendsto (mass unseen) atTop (𝓝 0))
    (ht : 0 ≤ t) (hu : t ≤ 1) (hf : ∀ r ∈ F, Nat.Prime r) :
    Tendsto (score t F appears) atTop (𝓝 (density t (missing F))) := by
  have hh := mask_limit t F
  have hl := (hh.sub hc).sub (early_zero F)
  rw [sub_zero,sub_zero] at hl
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hh (lower ht hu hf)
    ((upper ht hu F).mono (fun _ hx => hx appears fun _ h => h))

theorem limit (hw : WeakMullin) (ht : 0 ≤ t) (hu : t ≤ 1) (hf : ∀ r ∈ F, Nat.Prime r) :
    Tendsto (score t F appears) atTop (𝓝 (density t (missing F))) :=
  limit_of_coverage (unseen_zero hw) ht hu hf

/-- Reciprocal weight of a finite list of tests. -/
def weight (F : Finset ℕ) := ∑ r ∈ F, (1:ℝ)/r

/-- The first-sighting sample must beat the all-missed rate by a
positive amount. Both the margin and the good cutoffs may depend on F. -/
def beats (t : ℝ) (F : Finset ℕ) : Prop :=
  ∃ c : ℝ, density t F < c ∧ ∃ᶠ x in atTop, ∃ N, c < score t F (seen N) x

theorem no_gain (ht : 0 ≤ t) (hu : t ≤ 1) (hf : (F : Set ℕ) ⊆ MissingPrimes) :
    ¬ beats t F := by
  rintro ⟨c,hc,h⟩
  have he : missing F = F := filter_true_of_mem fun _ hr => hf hr
  have hl := mask_limit t F
  rw [he] at hl
  obtain ⟨x,⟨N,hN⟩,h1,h2⟩ :=
    (h.and_eventually ((upper ht hu F).and (hl.eventually_lt_const hc))).exists
  rw [he] at h1
  exact hN.not_ge ((h1 _ (seen_sub N)).trans h2.le)

private theorem local_rate (ht : 0 < t) (hu : t < 1) (hr : r.Prime) :
    0 < 1 - (1-t)/(r.totient:ℝ) ∧ 1 - (1-t)/(r.totient:ℝ) < 1 := by
  have ha : (1:ℝ) ≤ r.totient := by exact_mod_cast Nat.totient_pos.mpr hr.pos
  have hb : (0:ℝ) < r.totient := by linarith
  constructor
  · rw [sub_pos,div_lt_iff₀ hb]
    linarith
  exact sub_lt_self _ (div_pos (by linarith) hb)

/-- If unseen primes have zero upper harmonic density, a gain occurs
precisely when at least one test prime was captured. -/
theorem gain_iff (hc : Tendsto (mass unseen) atTop (𝓝 0)) (ht : 0 < t) (hu : t < 1)
    (hf : ∀ r ∈ F, Nat.Prime r) : beats t F ↔ ¬ (F : Set ℕ) ⊆ MissingPrimes := by
  refine ⟨fun h hs => no_gain ht.le hu.le hs h,fun hs => ?_⟩
  obtain ⟨r,hr,hn⟩ := Set.not_subset.mp hs
  have hl : density t F < density t (missing F) := by
    unfold density missing
    rw [prod_filter]
    refine prod_lt_prod₀ (fun p hp => (local_rate ht hu (hf p hp)).1) ?_ ?_
    · intro p hp
      split
      · exact le_rfl
      exact (local_rate ht hu (hf p hp)).2.le
    refine ⟨r,hr,?_⟩
    rw [ite_eq_right hn]
    exact (local_rate ht hu (hf r hr)).2
  obtain ⟨c,hl,hr⟩ := exists_between hl
  refine ⟨c,hl,((limit_of_coverage hc ht.le hu.le hf).eventually_const_lt hr).frequently.mono ?_⟩
  intro x hx
  obtain ⟨N,hN⟩ := prefix_max x t F
  exact ⟨N,by rwa [hN]⟩

private def cost (r : ℕ) := if r ∈ MissingPrimes then (1:ℝ)/r else 0

private theorem weak_of_bound {C : ℝ}
    (hc : ∀ F : Finset ℕ, (F : Set ℕ) ⊆ MissingPrimes → weight F ≤ C) :
    WeakMullin := by
  apply summable_of_sum_le (c := C)
  · intro p
    simp only [Pi.zero_apply,Set.indicator_apply]
    split <;> positivity
  intro S
  simp only [Set.indicator_apply,← sum_filter]
  exact hc _ (fun _ hr => (mem_filter.mp hr).2)

def ceiling (t C : ℝ) : Prop :=
  ∀ F : Finset ℕ, (∀ r ∈ F, Nat.Prime r) → C < weight F → beats t F

/-- The bound is exact, with no unspecified constant. -/
theorem ceiling_iff (ht : 0 < t) (hu : t < 1) (C : ℝ) :
    ceiling t C ↔ ∀ F : Finset ℕ, (F : Set ℕ) ⊆ MissingPrimes → weight F ≤ C := by
  constructor
  · intro h F hF
    exact le_of_not_gt fun hlt => no_gain ht.le hu.le hF (h F (fun _ hr => (hF hr).1) hlt)
  intro h F hf hlt
  have hw := weak_of_bound h
  exact (gain_iff (unseen_zero hw) ht hu hf).mpr (fun hs => hlt.not_ge (h F hs))

theorem weak_iff (ht : 0 < t) (hu : t < 1) :
    WeakMullin ↔ ∃ C : ℝ, ceiling t C := by
  constructor
  · intro hw
    have hh : Summable cost := hw.congr (by intro i; simp only [Set.indicator_apply,cost])
    refine ⟨∑' r, cost r,(ceiling_iff ht hu _).mpr ?_⟩
    intro F hf
    exact le_trans (sum_le_sum fun r hr => (show (1:ℝ)/r ≤ cost r by unfold cost; rw [ite_eq_left (hf hr)]))
      (hh.sum_le_tsum F (fun _ _ => by unfold cost; split <;> positivity))
  rintro ⟨C,h⟩
  have hc := (ceiling_iff ht hu C).mp h
  exact weak_of_bound hc

theorem mullin_iff (ht : 0 < t) (hu : t < 1) : MullinConjecture ↔ ceiling t 0 := by
  rw [ceiling_iff ht hu]
  constructor
  · intro hm F hf
    rw [mc_implies_missing_empty hm,Set.subset_empty_iff,Finset.coe_eq_empty] at hf
    simp [hf,weight]
  intro h r hr
  by_contra hn
  have hp := (MullinGroup.isPrime_iff_natPrime r).mp hr
  have hs : r ∈ MissingPrimes := ⟨hp,fun k he => hn ⟨k,he⟩⟩
  have hh := h {r} (by simpa)
  simp only [weight,sum_singleton] at hh
  exact (div_pos one_pos (Nat.cast_pos.mpr hp.pos)).not_ge hh


theorem density_le (ht : 0 ≤ t) (hu : t ≤ 1) (hf : ∀ r ∈ F, Nat.Prime r) :
    density t F ≤ Real.exp (-(1-t) * weight F) := by
  rw [weight,mul_sum,Real.exp_sum]
  have low (r : ℕ) (hr : r ∈ F) : (1:ℝ) ≤ r.totient := by
    exact_mod_cast Nat.totient_pos.mpr (hf r hr).pos
  apply prod_le_prod₀
  · intro r hr
    have hh := low r hr
    rw [sub_nonneg,div_le_iff₀ (by linarith : (0:ℝ) < r.totient)]
    linarith
  intro r hr
  have hh := low r hr
  have h := div_le_div_of_nonneg_left (sub_nonneg.mpr hu)
    (show (0:ℝ) < r.totient by linarith) (show (r.totient:ℝ) ≤ r by exact_mod_cast Nat.totient_le r)
  apply le_trans _ (Real.add_one_le_exp _)
  rw [← mul_div_assoc,mul_one,neg_div]
  linarith

def few (F : Finset ℕ) (S : ℕ → Prop) (p : ℕ) : Prop :=
  p ≡ 1 [MOD 2] ∧ S p ∧ (count F p : ℝ) ≤ weight F / 4

private theorem score_lower (F : Finset ℕ) :
    ∀ᶠ x in atTop, ∀ S : ℕ → Prop,
      Real.exp (-(weight F / 4)) * mass (few F S) x ≤ score (1/2) F S x := by
  filter_upwards [scale.eventually (eventually_gt_atTop 0)] with x hx S
  simp only [mass,score,avg,← mul_div_assoc,mul_sum]
  apply div_le_div_of_nonneg_right _ hx.le
  apply sum_le_sum
  intro p _
  by_cases h : few F S p
  · rw [ite_eq_left h,ite_eq_left (show p ≡ 1 [MOD 2] ∧ S p from ⟨h.1,h.2.1⟩),
      ← mul_div_assoc,mul_one]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    have he : Real.exp (-1) ≤ 1/2 := by
      rw [Real.exp_neg,← one_div]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp 1])
    refine le_trans ?_ (pow_le_pow_left₀ (Real.exp_pos _).le he (count F p))
    rw [← Real.exp_nat_mul,Real.exp_le_exp]
    linarith [h.2.2]
  rw [ite_eq_right h,mul_zero]
  split <;> positivity

/-- Uniform in the horizon and even in the choice of subsample.
The list F is fixed before taking x to infinity. -/
theorem rare (hf : (F : Set ℕ) ⊆ MissingPrimes) (hw : 0 < weight F) :
    ∀ᶠ x in atTop, ∀ S : ℕ → Prop, (∀ p, S p → appears p) →
      mass (few F S) x < Real.exp (-(weight F / 8)) := by
  have he : missing F = F := filter_true_of_mem fun _ hr => hf hr
  have hl := mask_limit (1/2) F
  have hb : density (1/2) (missing F) <
      Real.exp (-(weight F / 4)) * Real.exp (-(weight F / 8)) := by
    rw [he,← Real.exp_add]
    refine lt_of_le_of_lt (density_le (by norm_num) (by norm_num) fun _ hr => (hf hr).1) ?_
    rw [Real.exp_lt_exp]
    linarith
  filter_upwards [score_lower F,upper (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) F,
    hl.eventually_lt_const hb] with x h1 h2 h3 S hs
  exact lt_of_mul_lt_mul_left (lt_of_le_of_lt ((h1 S).trans (h2 S hs)) h3) (Real.exp_pos _).le

/-- Tolerate a growing number of failures and require only an
exponentially small mass, with a threshold depending on the list. -/
def Tolerance : Prop :=
  ∃ C : ℝ, ∀ F : Finset ℕ, (∀ r ∈ F, Nat.Prime r) → C < weight F →
    ∃ᶠ x in atTop, ∃ N, Real.exp (-(weight F / 8)) ≤ mass (few F (seen N)) x

theorem weak_of_tolerance (h : Tolerance) : WeakMullin := by
  obtain ⟨C,h⟩ := h
  apply weak_of_bound (C := max C 0)
  intro F hf
  by_contra! hlt
  obtain ⟨hc,hw⟩ := max_lt_iff.mp hlt
  obtain ⟨x,⟨N,hN⟩,hx⟩ :=
    ((h F (fun _ hr => (hf hr).1) hc).and_eventually (rare hf hw)).exists
  exact (hx _ (seen_sub N)).not_ge hN

private theorem zero_score (F : Finset ℕ) :
    ∀ᶠ x in atTop, ∀ N, score 0 F (seen N) x ≤ mass (few F (seen N)) x := by
  filter_upwards [scale.eventually (eventually_gt_atTop 0)] with x hx N
  apply div_le_div_of_nonneg_right _ hx.le
  apply sum_le_sum
  intro p _
  dsimp only
  by_cases h : p ≡ 1 [MOD 2] ∧ seen N p
  · rw [ite_eq_left h]
    by_cases hc : count F p = 0
    · have hp : few F (seen N) p := by
        refine ⟨h.1,h.2,?_⟩
        rw [hc,Nat.cast_zero,weight]
        positivity
      rw [ite_eq_left hp,hc,pow_zero]
    rw [zero_pow hc,zero_div]
    split <;> positivity
  rw [ite_eq_right h,zero_div]
  split <;> positivity

theorem weak_iff_tolerance : WeakMullin ↔ Tolerance := by
  refine ⟨fun hw => ?_,weak_of_tolerance⟩
  obtain ⟨δ,hδ,hd⟩ := pass_of_weak hw
  refine ⟨-8 * Real.log δ,fun F hf hw' => ?_⟩
  have hb : Real.exp (-(weight F / 8)) < δ := by
    rw [← Real.exp_log hδ,Real.exp_lt_exp]
    linarith
  have hg : δ ≤ density 0 (missing F) := by
    have hu := pass_limit hw F hf
    simp only [density,missing,sub_zero]
    exact le_of_tendsto_of_tendsto_of_frequently tendsto_const_nhds hu (hd F hf)
  have hl := (limit hw (le_refl 0) zero_le_one hf).eventually_const_lt (hb.trans_le hg)
  apply Eventually.frequently
  filter_upwards [hl,zero_score F] with x hx hy
  obtain ⟨N,hN⟩ := prefix_max x 0 F
  exact ⟨N, hx.le.trans (hN ▸ hy N)⟩

end FirstSight
