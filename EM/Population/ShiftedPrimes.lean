import EM.Population.PredecessorSieve
import EM.Population.HarmonicBrun

/-!
# Primes one more than a divisor of a Euclid–Mullin product

Sample p when p-1 divides some actual prefix product. There is no
condition on p itself being hit or selected. Positive upper harmonic
density suffices for Weak Mullin using just fixed progressions.

For the converse and the exact density formula the only additional
input is the harmonic progression bound from HarmonicBrun.
-/

open Filter hiding seq
open Mullin EuclidClasses Finset PredecessorSieve
open scoped Classical Topology

noncomputable section
namespace ShiftedPrimes

variable {p r m N : ℕ} {R : Set ℕ} {F : Finset ℕ}

def available (N p : ℕ) := p-1 ∣ prod N

def generated (p : ℕ) := ∃ N, available N p

/-- R is the set of forbidden prime factors. Other prime factors
may occur once since the prefix products are squarefree. -/
def modulus (R : Set ℕ) (r : ℕ) := if r ∈ R then r else r^2

def allowed (R : Set ℕ) (p : ℕ) := ∀ r : ℕ, r.Prime → ¬p ≡ 1 [MOD modulus R r]

private theorem mod_gt (R : Set ℕ) (hr : Nat.Prime r) : 1 < modulus R r := by
  unfold modulus
  split
  · exact hr.one_lt
  exact one_lt_pow₀ hr.one_lt (by decide)

private theorem div_iff (hp : Nat.Prime p) (d : ℕ) :
    p ≡ 1 [MOD d] ↔ d ∣ p-1 :=
  Nat.ModEq.comm.trans (Nat.modEq_iff_dvd' hp.pos)

theorem generated_iff (hp : Nat.Prime p) : generated p ↔ allowed MissingPrimes p := by
  constructor
  · rintro ⟨N,hN⟩ r hr ha
    have hd := ((div_iff hp _).mp ha).trans hN
    by_cases h : r ∈ MissingPrimes
    · rw [modulus,ite_eq_left h] at hd
      exact missing_not_dvd_prod h N hd
    rw [modulus,ite_eq_right h,sq] at hd
    exact Nat.squarefree_iff_prime_squarefree.mp (prod_squarefree N) r hr hd
  intro h
  have ha (r : ℕ) (hr : Nat.Prime r) : ¬modulus MissingPrimes r ∣ p-1 :=
    fun hd => h r hr ((div_iff hp _).mpr hd)
  have hs : Squarefree (p-1) := by
    apply Nat.squarefree_iff_prime_squarefree.mpr
    intro r hr hd
    apply ha r hr
    unfold modulus
    split
    · exact dvd_trans (dvd_mul_right r r) hd
    rwa [sq]
  let S := (p-1).primeFactors
  have ht (r : ℕ) : ∃ i, r ∈ S → seq i = r := by
    by_cases hr : r ∈ S
    · have hp' := Nat.prime_of_mem_primeFactors hr
      have hh : ∃ i, seq i = r := by
        by_contra! hn
        apply ha r hp'
        rw [modulus,ite_eq_left (show r ∈ MissingPrimes from ⟨hp',hn⟩)]
        exact Nat.dvd_of_mem_primeFactors hr
      exact hh.imp (fun _ hi _ => hi)
    exact ⟨0,fun h' => (hr h').elim⟩
  choose f hf using ht
  let N := S.sup f
  have hn : prod N ≠ 0 := by have := prod_ge_two N; omega
  refine ⟨N,?_⟩
  unfold available
  have he := Nat.prod_primeFactors_dvd_iff (n := p-1) hn
  rw [Nat.prod_primeFactors_of_squarefree hs] at he
  apply he.mpr
  intro r hr
  have hd := seq_dvd_prod (f r) N (le_sup (f := f) (show r ∈ S from hr))
  rw [hf r hr] at hd
  exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hr,hd,hn⟩

private theorem scale : Tendsto (fun x => Real.log (Real.log x)) atTop atTop :=
  Real.tendsto_log_atTop.comp Real.tendsto_log_atTop

/-- Every finite sample of the union is realized in a single prefix. -/
theorem prefix_max (x : ℝ) : ∃ N, mass (available N) x = mass generated x := by
  have h (p : ℕ) : ∃ i, generated p → available i p := by
    by_cases h : generated p
    · obtain ⟨i,hi⟩ := h
      exact ⟨i,fun _ => hi⟩
    exact ⟨0,fun h' => (h h').elim⟩
  choose f hf using h
  let S := (Icc 2 ⌊x⌋₊).filter Nat.Prime
  refine ⟨S.sup f,?_⟩
  unfold mass
  congr 1
  apply sum_congr rfl
  intro p hp
  have he : available (S.sup f) p ↔ generated p := ⟨fun h => ⟨_,h⟩,fun h =>
    dvd_trans (hf p h) (HeadDynamics.prod_dvd_prod_of_le (le_sup (f := f) (show p ∈ S from hp)))⟩
  simp [he]

private theorem mass_le {x : ℝ} (hx : 0 < Real.log (Real.log x)) {A B : ℕ → Prop}
    (h : ∀ p : ℕ, Nat.Prime p → A p → B p) : mass A x ≤ mass B x := by
  simpa only [sum_empty,add_zero] using cover_at (A := A) (B := B) (F := ∅)
    (C := fun _ _ => False) hx (fun p _ hp ha => Or.inl (h p hp ha))

private theorem all_primes :
    Tendsto (mass (fun p => p ≡ 1 [MOD 1])) atTop (𝓝 1) := by
  have hl := progression 2 (by decide)
  rw [show Nat.totient 2 = 1 by decide,Nat.cast_one,div_one] at hl
  have h2 : Tendsto (mass (fun p => p = 2)) atTop (𝓝 0) := by
    apply zero_of_summable
    apply summable_of_ne_finset_zero (s := {2})
    intro p hp
    simp_all only [mem_singleton,ite_false]
  have hu := hl.add h2
  rw [add_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu ?_ ?_
  · filter_upwards [scale.eventually (eventually_gt_atTop 0)] with x hx
    exact mass_le hx fun _ _ _ => Nat.modEq_one
  filter_upwards [scale.eventually (eventually_gt_atTop 0)] with x hx
  simpa using cover_at (A := fun p => p ≡ 1 [MOD 1]) (B := fun p => p ≡ 1 [MOD 2])
    (F := {2}) (C := fun r p => p = r) hx (by
      intro p _ hp _
      rcases hp.eq_two_or_odd with h|h
      · exact Or.inr ⟨2,mem_singleton_self _,h⟩
      exact Or.inl h)

/-- Local loss at a prime. Nonprimes have zero cost. -/
def cost (R : Set ℕ) (r : ℕ) : ℝ :=
  if r.Prime then 1 / ((modulus R r).totient:ℝ) else 0

def rate (R : Set ℕ) (F : Finset ℕ) := ∏ r ∈ F, (1 - cost R r)

/-- Infinite product defined by the infimum of all finite products.
In particular a divergent sum of local losses gives value zero. -/
def density (R : Set ℕ) := ⨅ F : Finset ℕ, rate R F

private theorem nn (R : Set ℕ) (r : ℕ) : 0 ≤ cost R r := by
  unfold cost
  split <;> positivity

private theorem bound (R : Set ℕ) (r : ℕ) : cost R r ≤ 1 := by
  unfold cost
  split
  · next hr =>
      have hh : (1:ℝ) ≤ (modulus R r).totient := by
        exact_mod_cast Nat.totient_pos.mpr (lt_trans Nat.zero_lt_one (mod_gt R hr))
      exact (one_div_le_one_div_of_le one_pos hh).trans (by norm_num)
  exact zero_le_one

private theorem bdd (R : Set ℕ) : BddBelow (Set.range (rate R)) := by
  refine ⟨0,?_⟩
  rintro _ ⟨F,rfl⟩
  exact prod_nonneg (fun r _ => sub_nonneg.mpr (bound R r))

theorem rate_limit (R : Set ℕ) : Tendsto (rate R) atTop (𝓝 (density R)) := by
  refine tendsto_atTop_ciInf ?_ (bdd R)
  intro F G h
  exact prod_le_prod_of_subset_of_le_one₀ h (fun r _ => sub_nonneg.mpr (bound R r))
    (fun r _ _ => sub_le_self _ (nn R r))

private def keep (R : Set ℕ) (m : ℕ) (F : Finset ℕ) (p : ℕ) :=
  p ≡ 1 [MOD m] ∧ ∀ r ∈ F, Nat.Prime r → ¬p ≡ 1 [MOD modulus R r]

private theorem split_mass (hc : m.Coprime (modulus R r)) (hr : r.Prime)
    (F : Finset ℕ) (x : ℝ) :
    mass (keep R m (insert r F)) x = mass (keep R m F) x -
      mass (keep R (m * modulus R r) F) x := by
  unfold mass
  rw [← sub_div,← sum_sub_distrib]
  congr 1
  apply sum_congr rfl
  intro p _
  simp only [keep,forall_mem_insert,hr,true_implies,← Nat.modEq_and_modEq_iff_modEq_mul hc]
  by_cases h : p ≡ 1 [MOD modulus R r] <;> simp [h]

private theorem fixed_limit (R : Set ℕ) (F : Finset ℕ) (hm : 0 < m)
    (hc : ∀ r ∈ F, Nat.Prime r → m.Coprime (modulus R r)) :
    Tendsto (mass (keep R m F)) atTop (𝓝 ((1 / (m.totient:ℝ)) * rate R F)) := by
  induction F using Finset.induction_on generalizing m with
  | empty =>
    rw [show keep R m ∅ = fun p => p ≡ 1 [MOD m] by funext p; simp [keep],
      rate,prod_empty,mul_one]
    rcases eq_or_lt_of_le (show 1 ≤ m from hm) with h|h
    · subst m
      simpa using all_primes
    exact progression m h
  | insert r F hr ih =>
    have hc' := fun p (h : p ∈ F) => hc p (mem_insert_of_mem h)
    have hu := ih hm hc'
    rw [rate,prod_insert hr]
    by_cases hp : Nat.Prime r
    · have hmr := hc r (mem_insert_self _ _) hp
      have hv := ih (Nat.mul_pos hm (lt_trans Nat.zero_lt_one (mod_gt R hp))) (by
        intro p h hp'
        apply (hc' p h hp').mul_left
        have hcp := (Nat.coprime_primes hp hp').mpr (fun he => hr (he ▸ h))
        unfold modulus
        split <;> split
        · exact hcp
        · exact hcp.pow_right 2
        · exact hcp.pow_left 2
        exact hcp.pow 2 2)
      rw [show mass (keep R m (insert r F)) = _ from funext (split_mass hmr hp F)]
      convert hu.sub hv using 2
      rw [cost,ite_eq_left hp,Nat.totient_mul hmr,Nat.cast_mul]
      unfold rate
      ring
    have he : keep R m (insert r F) = keep R m F := by
      funext p
      simp only [keep,forall_mem_insert,hp,false_implies,true_and]
    rw [he,cost,ite_eq_right hp,sub_zero,one_mul]
    exact hu

private theorem truncation (R : Set ℕ) (F : Finset ℕ) :
    Tendsto (mass (keep R 1 F)) atTop (𝓝 (rate R F)) := by
  simpa using fixed_limit R F (by decide : 0 < 1) (fun _ _ _ => Nat.coprime_one_left _)

/-- Finite progressions alone suffice for this direction. -/
theorem upper (R : Set ℕ) {c : ℝ} (hc : density R < c) :
    ∀ᶠ x in atTop, mass (allowed R) x < c := by
  obtain ⟨F,hF⟩ := ((rate_limit R).eventually_lt_const hc).exists
  filter_upwards [scale.eventually (eventually_gt_atTop 0),
    (truncation R F).eventually_lt_const hF] with x hx h
  exact lt_of_le_of_lt (mass_le hx fun _ _ hp =>
    ⟨Nat.modEq_one,fun r _ hr => hp r hr⟩) h

theorem summable_of_pos (h : 0 < density R) : Summable (cost R) := by
  apply summable_of_sum_le (nn R) (c := -Real.log (density R))
  intro F
  have he : density R ≤ Real.exp (-(∑ r ∈ F, cost R r)) := by
    refine (ciInf_le (bdd R) F).trans ?_
    rw [← sum_neg_distrib,Real.exp_sum]
    apply prod_le_prod₀ (fun r _ => sub_nonneg.mpr (bound R r))
    intro r _
    exact le_trans (by linarith : 1 - cost R r ≤ -cost R r + 1) (Real.add_one_le_exp _)
  linarith [(Real.log_le_iff_le_exp h).mpr he]

private theorem at_prime (R : Set ℕ) (hr : r.Prime) :
    cost R r = if r ∈ R then 1 / ((r:ℝ)-1) else 1 / (r * ((r:ℝ)-1)) := by
  rw [cost,ite_eq_left hr,modulus]
  split
  · rw [Nat.totient_prime hr,Nat.cast_sub hr.pos,Nat.cast_one]
  rw [Nat.totient_prime_pow_succ hr 1,pow_one,Nat.cast_mul,Nat.cast_sub hr.pos,Nat.cast_one]

private theorem half (ht : 2 ∉ R) (r : ℕ) : cost R r ≤ 1/2 := by
  by_cases hr : r.Prime
  · rw [at_prime R hr]
    have h2 : (2:ℝ) ≤ r := by exact_mod_cast hr.two_le
    split
    · next h =>
        have hne : r ≠ 2 := by rintro rfl; exact ht h
        have h3 : (3:ℝ) ≤ r := by exact_mod_cast (show 3 ≤ r by have := hr.two_le; omega)
        exact one_div_le_one_div_of_le (by norm_num) (by linarith)
    exact one_div_le_one_div_of_le (by norm_num) (by nlinarith)
  simp [cost,hr]

private theorem local_lower {a : ℝ} (ha : 0 ≤ a) (hb : a ≤ 1/2) :
    Real.exp (-(2*a)) ≤ 1-a := by
  rw [Real.exp_neg,← one_div]
  refine (one_div_le_one_div_of_le (by positivity) (Real.add_one_le_exp _)).trans ?_
  rw [div_le_iff₀ (by positivity : 0 < 2*a+1)]
  nlinarith

theorem positive (ht : 2 ∉ R) (hs : Summable (cost R)) : 0 < density R := by
  refine lt_of_lt_of_le (Real.exp_pos (-(2 * ∑' r, cost R r))) (le_ciInf ?_)
  intro F
  refine le_trans (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left
    (hs.sum_le_tsum F (fun _ _ => nn _ _)) (by norm_num : (0:ℝ) ≤ 2)))) ?_
  rw [mul_sum,← sum_neg_distrib,Real.exp_sum]
  exact prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le) fun r _ =>
    local_lower (nn R r) (half ht r)

private theorem totient_sum (hs : Summable
    (Set.indicator R (fun r : ℕ => (1:ℝ)/r))) : Summable (cost R) := by
  have ht := (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).mul_left 2
  refine Summable.of_nonneg_of_le (nn R) ?_ ((hs.mul_left 2).add ht)
  intro r
  simp only [Set.indicator_apply]
  by_cases hr : r.Prime
  · rw [at_prime R hr]
    have h2 : (2:ℝ) ≤ r := by exact_mod_cast hr.two_le
    have h1 : (0:ℝ) < r-1 := by linarith
    have h0 : (0:ℝ) < r := by linarith
    split
    · refine le_add_of_le_of_nonneg ?_ (by positivity)
      field_simp
      linarith
    rw [mul_zero,zero_add]
    field_simp
    linarith
  rw [cost,ite_eq_right hr]
  split <;> positivity

private theorem captured_two : 2 ∉ MissingPrimes := fun h => h.2 0 seq_zero

theorem weak_iff_positive : WeakMullin ↔ 0 < density MissingPrimes := by
  refine ⟨fun h => positive captured_two (totient_sum h),fun h => ?_⟩
  apply Summable.of_nonneg_of_le _ _ (summable_of_pos h)
  · intro r
    simp only [Set.indicator_apply]
    split <;> positivity
  intro r
  rw [Set.indicator_apply]
  split
  · next hr =>
      have h2 : (2:ℝ) ≤ r := by exact_mod_cast hr.1.two_le
      rw [at_prime _ hr.1,ite_eq_left hr]
      exact one_div_le_one_div_of_le (by linarith) (by linarith)
  exact nn _ _

def reaches (δ : ℝ) : Prop := ∃ᶠ x in atTop, ∃ N, δ ≤ mass (available N) x

theorem upper_of_reaches {δ : ℝ} (h : reaches δ) : δ ≤ density MissingPrimes := by
  by_contra! hlt
  obtain ⟨x,⟨N,hN⟩,hx,hu⟩ := (h.and_eventually
    ((scale.eventually (eventually_gt_atTop 0)).and (upper _ hlt))).exists
  exact hu.not_ge (hN.trans (mass_le hx fun _ hp ha => (generated_iff hp).mp ⟨N,ha⟩))

/-- Only primality of p and divisibility of a prefix product by p-1
enter the sample. The time N is unrestricted. -/
def PositiveMass : Prop := ∃ δ : ℝ, 0 < δ ∧ reaches δ

theorem weak_of_positiveMass (h : PositiveMass) : WeakMullin := by
  obtain ⟨δ,hδ,hh⟩ := h
  exact weak_iff_positive.mpr (hδ.trans_le (upper_of_reaches hh))

/-- For every finite truncation, the contribution of the omitted
conditions is bounded by the cost of the omitted primes up to x. -/
private theorem remainder (hu : HarmonicBrun.Uniform) (R : Set ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ x in atTop, ∀ F : Finset ℕ,
      mass (keep R 1 F) x ≤ mass (allowed R) x +
        K * ∑ r ∈ ((range (⌊x⌋₊+1)).filter Nat.Prime) \ F, cost R r := by
  obtain ⟨K,hK,hh⟩ := hu
  refine ⟨K,hK,?_⟩
  filter_upwards [hh,scale.eventually (eventually_gt_atTop 0)] with x h hx F
  let T := ((range (⌊x⌋₊+1)).filter Nat.Prime) \ F
  have hc := cover_at (A := keep R 1 F) (B := allowed R) (F := T)
    (C := fun r p => p ≡ 1 [MOD modulus R r]) hx (by
      intro p hpx hp ha
      by_cases hw : allowed R p
      · exact Or.inl hw
      unfold allowed at hw
      push Not at hw
      obtain ⟨r,hr,hd⟩ := hw
      have hd' := (div_iff hp _).mp hd
      have hr' : r ∣ modulus R r := by
        unfold modulus
        split
        · exact dvd_refl _
        exact dvd_pow_self r (by decide)
      have hle := Nat.le_of_dvd (show 0 < p-1 by have := hp.one_lt; omega) (hr'.trans hd')
      refine Or.inr ⟨r,mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (by omega),hr⟩,?_⟩,hd⟩
      exact fun h => ha.2 r h hr hd)
  refine hc.trans (add_le_add le_rfl ?_)
  rw [mul_sum]
  apply sum_le_sum
  intro r hr
  have hp := (mem_filter.mp (mem_sdiff.mp hr).1).2
  rw [cost,ite_eq_left hp,← mul_div_assoc,mul_one]
  convert h _ (mod_gt R hp) using 1
  unfold mass
  congr 1
  apply sum_congr rfl
  intro p _
  by_cases ha : p ≡ 1 [MOD modulus R r] <;> simp [ha]

/-- Exact product for every fixed forbidden set R, including the
zero-density case. Only the positive-density case uses the uniform input. -/
theorem allowed_limit (hu : HarmonicBrun.Uniform) (R : Set ℕ) :
    Tendsto (mass (allowed R)) atTop (𝓝 (density R)) := by
  refine tendsto_order.mpr ⟨?_,fun _ => upper R⟩
  intro b hb
  by_cases hb' : b < 0
  · filter_upwards [scale.eventually (eventually_gt_atTop 0)] with x hx
    refine lt_of_lt_of_le hb' (div_nonneg ?_ hx.le)
    exact sum_nonneg fun _ _ => by split <;> positivity
  have hs := summable_of_pos ((not_lt.mp hb').trans_lt hb)
  obtain ⟨c,hbc,hc⟩ := exists_between hb
  obtain ⟨K,hK,he⟩ := remainder hu R
  obtain ⟨F,hF⟩ := (summable_iff_vanishing.mp hs) (Set.Iio ((c-b)/K))
    (Iio_mem_nhds (div_pos (sub_pos.mpr hbc) hK))
  have hl := (truncation R F).eventually_const_lt (hc.trans_le (ciInf_le (bdd R) F))
  filter_upwards [hl,he] with x hx h
  have ht := hF (((range (⌊x⌋₊+1)).filter Nat.Prime) \ F) disjoint_sdiff.symm
  rw [Set.mem_Iio,lt_div_iff₀ hK,mul_comm] at ht
  linarith [h F]

theorem formula (hu : HarmonicBrun.Uniform) :
    Tendsto (mass generated) atTop (𝓝 (density MissingPrimes)) := by
  have he : mass generated = mass (allowed MissingPrimes) := by
    funext x
    unfold mass
    congr 1
    apply sum_congr rfl
    intro p hp
    simp only [generated_iff (mem_filter.mp hp).2]
  rw [he]
  exact allowed_limit hu _

theorem weak_iff (hu : HarmonicBrun.Uniform) : WeakMullin ↔ PositiveMass := by
  refine ⟨fun hw => ?_,weak_of_positiveMass⟩
  have hd := weak_iff_positive.mp hw
  refine ⟨density MissingPrimes / 2,half_pos hd,?_⟩
  apply Eventually.frequently
  filter_upwards [(formula hu).eventually_const_lt (half_lt_self hd)] with x hx
  obtain ⟨N,hN⟩ := prefix_max x
  exact ⟨N,by rw [hN]; exact hx.le⟩

/-- Artin's product, the rate when all prime factors are available. -/
def artin := density ∅

theorem artin_pos : 0 < artin := by
  apply positive (by simp : 2 ∉ (∅ : Set ℕ))
  apply totient_sum
  simp

private theorem factor_le (R : Set ℕ) (r : ℕ) :
    1 - cost R r ≤ 1 - cost ∅ r := by
  by_cases hr : r.Prime
  · rw [at_prime _ hr,at_prime _ hr,ite_eq_right (Set.notMem_empty r)]
    split
    · have h2 : (2:ℝ) ≤ r := by exact_mod_cast hr.two_le
      exact sub_le_sub_left (one_div_le_one_div_of_le (by linarith)
        (le_mul_of_one_le_left (by linarith) (by linarith))) 1
    exact le_rfl
  simp [cost,hr]

private theorem penalty (hr : r ∈ MissingPrimes) :
    1 - cost MissingPrimes r ≤ (1 - cost ∅ r) * Real.exp (-(1/(r:ℝ))) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _)
    (sub_nonneg.mpr (bound _ _)))
  rw [at_prime _ hr.1,at_prime _ hr.1,ite_eq_left hr,ite_eq_right (Set.notMem_empty r)]
  have h2 : (2:ℝ) ≤ r := by exact_mod_cast hr.1.two_le
  have hr' : (0:ℝ) < r := by linarith
  have hm : (0:ℝ) < r - 1 := by linarith
  field_simp
  nlinarith

/-- Compared with the unrestricted squarefree-predecessor rate,
each missed prime r costs at least a factor exp(-1/r). -/
theorem density_le (hf : (F : Set ℕ) ⊆ MissingPrimes) :
    density MissingPrimes ≤ artin * Real.exp (-(∑ r ∈ F, (1:ℝ)/r)) := by
  refine le_of_tendsto_of_tendsto (rate_limit MissingPrimes)
    ((rate_limit ∅).mul_const _) ?_
  filter_upwards [eventually_ge_atTop F] with G hG
  have he : (∑ r ∈ F, (1:ℝ)/r) = ∑ r ∈ G, if r ∈ F then (1:ℝ)/r else 0 := by
    rw [← sum_filter,show G.filter (· ∈ F) = F by ext p; simp; exact fun h => hG h]
  rw [he,← sum_neg_distrib,Real.exp_sum,rate,rate,← prod_mul_distrib]
  apply prod_le_prod₀ (fun _ _ => sub_nonneg.mpr (bound _ _))
  intro r _
  split
  · next hr => exact penalty (hf hr)
  rw [neg_zero,Real.exp_zero,mul_one]
  exact factor_le _ _

/-- The lower estimate is the only dynamical input. No uniform
Brun–Titchmarsh bound is required for the quantitative conclusion. -/
theorem missing_bound {δ : ℝ} (hd : 0 < δ) (h : reaches δ)
    (hf : (F : Set ℕ) ⊆ MissingPrimes) :
    (∑ r ∈ F, (1:ℝ)/r) ≤ Real.log (artin / δ) := by
  have hh := (upper_of_reaches h).trans (density_le hf)
  rw [Real.exp_neg,← div_eq_mul_inv,le_div_iff₀ (Real.exp_pos _),mul_comm] at hh
  exact (Real.le_log_iff_exp_le (div_pos artin_pos hd)).mpr ((le_div_iff₀ hd).mpr hh)

/-- Sharp target for the full conjecture. -/
def FullMass : Prop := ∀ δ : ℝ, δ < artin → reaches δ

theorem mullin_of_fullMass (h : FullMass) : MullinConjecture := by
  intro r hr
  by_contra hn
  have hp := (MullinGroup.isPrime_iff_natPrime r).mp hr
  have hs : r ∈ MissingPrimes := ⟨hp,fun k he => hn ⟨k,he⟩⟩
  have he := density_le (F := {r}) (by simpa)
  rw [sum_singleton] at he
  have hl : density MissingPrimes < artin := by
    refine he.trans_lt (mul_lt_of_lt_one_right artin_pos ?_)
    exact Real.exp_lt_one_iff.mpr (neg_neg_of_pos (div_pos one_pos (Nat.cast_pos.mpr hp.pos)))
  obtain ⟨δ,h1,h2⟩ := exists_between hl
  exact h1.not_ge (upper_of_reaches (h δ h2))

theorem mullin_iff (hu : HarmonicBrun.Uniform) : MullinConjecture ↔ FullMass := by
  refine ⟨fun hm δ hd => ?_,mullin_of_fullMass⟩
  have hl := formula hu
  rw [mc_implies_missing_empty hm] at hl
  apply Eventually.frequently
  filter_upwards [hl.eventually_const_lt hd] with x hx
  obtain ⟨N,hN⟩ := prefix_max x
  exact ⟨N,by rw [hN]; exact hx.le⟩

end ShiftedPrimes
