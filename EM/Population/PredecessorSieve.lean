import EM.Population.SilentChoices
import EM.Population.HittingSetStructure

/-!
# A sieve using the selected prime and the discarded cofactor

At a stage with selected prime p and cofactor c, each prime r dividing
p-1 divides c-1 precisely when r is already in the product. Uniform
positive upper harmonic density passing finite lists of these tests is
equivalent to Weak Mullin. An additional strict gap in the failure rate
for each prime gives full Mullin. Both estimates remain open.
-/

open Filter Finset Mullin QuadraticStep
open scoped Classical Topology

noncomputable section
namespace PredecessorSieve

/-- Prime reciprocal mass up to x, normalized by log log x. -/
def mass (P : ℕ → Prop) (x : ℝ) : ℝ :=
  (∑ p ∈ (Icc 2 ⌊x⌋₊).filter Nat.Prime, if P p then (1:ℝ)/p else 0) /
    Real.log (Real.log x)

def selected (p : ℕ) : Prop := ∃ i : ℕ, Mullin.seq (i+1) = p

/-- A fixed prime r divides p-1 but fails the same test on c. -/
def mismatch (r p : ℕ) : Prop :=
  ∃ i : ℕ, Mullin.seq (i+1) = p ∧ p ≡ 1 [MOD r] ∧ ¬cofactor i ≡ 1 [MOD r]

theorem test {i r : ℕ} (h : Mullin.seq (i+1) ≡ 1 [MOD r]) :
    cofactor i ≡ 1 [MOD r] ↔ r ∣ prod i := by
  have he := h.mul_right (cofactor i)
  rw [seq_mul_cofactor,one_mul] at he
  rw [← Nat.modEq_zero_iff_dvd]
  exact ⟨fun hc => Nat.ModEq.add_right_cancel' 1 (he.trans hc),
    fun hp => he.symm.trans (hp.add_right 1)⟩

private theorem scale : Tendsto (fun x : ℝ => Real.log (Real.log x)) atTop atTop :=
  Real.tendsto_log_atTop.comp Real.tendsto_log_atTop

/-- The arithmetic input for the sieve, with the modulus fixed before the limit. -/
theorem progression (m : ℕ) (hm : 1 < m) :
    Tendsto (mass (fun p => p ≡ 1 [MOD m])) atTop (𝓝 (1 / (m.totient : ℝ))) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨b,_,h⟩ := IK.primesEquidistInAP_asymp_proved m 1 hm (Nat.coprime_one_left m)
    (ε/2) (by positivity)
  filter_upwards [eventually_ge_atTop b, scale.eventually (eventually_gt_atTop 0)] with x hx hx'
  have hu := h x hx
  have he : mass (fun p => p ≡ 1 [MOD m]) x =
      (∑ p ∈ ((Icc 2 ⌊x⌋₊).filter Nat.Prime).filter (fun p => p % m = 1 % m),
        (1:ℝ)/p) / Real.log (Real.log x) := by
    rw [mass]
    conv_rhs => rw [Finset.sum_filter]
    congr 1
    apply sum_congr rfl
    intro p _
    by_cases h : p % m = 1 % m <;> simp [Nat.ModEq,h]
  rw [Real.dist_eq,he]
  have hv : ∀ a b c : ℝ, 0 < b → |a - b / c| ≤ ε/2 * b → |a/b - 1/c| < ε := by
    intro a b c hb hu
    rw [show a/b - 1/c = (a-b/c)/b by rw [sub_div]; field_simp,abs_div,abs_of_pos hb,div_lt_iff₀ hb]
    exact hu.trans_lt (mul_lt_mul_of_pos_right (by linarith) hb)
  exact hv _ _ _ hx' hu

/-- Avoiding 1 modulo each prime in F, while requiring 1 modulo m. -/
def sift (m : ℕ) (F : Finset ℕ) (p : ℕ) : Prop :=
  p ≡ 1 [MOD m] ∧ ∀ r ∈ F, ¬p ≡ 1 [MOD r]

private theorem split_mass {r m : ℕ} (hc : m.Coprime r) (F : Finset ℕ) (x : ℝ) :
    mass (sift m (insert r F)) x = mass (sift m F) x - mass (sift (m*r) F) x := by
  unfold mass
  rw [← sub_div,← sum_sub_distrib]
  congr 1
  apply sum_congr rfl
  intro p _
  simp only [sift,forall_mem_insert,← Nat.modEq_and_modEq_iff_modEq_mul hc]
  by_cases h : p ≡ 1 [MOD r] <;> simp [h]

theorem sift_limit (F : Finset ℕ) {m : ℕ} (hm : 1 < m)
    (hF : ∀ r ∈ F, Nat.Prime r ∧ m.Coprime r) :
    Tendsto (mass (sift m F)) atTop
      (𝓝 ((1 / (m.totient:ℝ)) * ∏ r ∈ F, (1 - 1 / (r.totient:ℝ)))) := by
  induction F using Finset.induction_on generalizing m with
  | empty =>
    rw [show sift m ∅ = fun p => p ≡ 1 [MOD m] by funext p; simp [sift],prod_empty,mul_one]
    exact progression m hm
  | insert r F hr ih =>
    obtain ⟨hp,hc⟩ := hF r (mem_insert_self _ _)
    have hF' := fun p (h : p ∈ F) => hF p (mem_insert_of_mem h)
    have hu := ih hm hF'
    have hv := ih (show 1 < m*r from one_lt_mul_of_lt_of_le hm hp.pos) (by
      intro p h
      obtain ⟨hp',hc'⟩ := hF' p h
      exact ⟨hp',hc'.mul_left ((Nat.coprime_primes hp hp').mpr (fun he => hr (he ▸ h)))⟩)
    rw [show mass (sift m (insert r F)) = _ from funext (split_mass hc F),
      prod_insert hr]
    convert hu.sub hv using 2
    rw [Nat.totient_mul hc,Nat.cast_mul]
    ring

private theorem nn {p : ℕ} (P : ℕ → Prop) :
    0 ≤ (if P p then (1:ℝ)/p else 0) := by
  split <;> positivity

/-- A finite union bound allowing the covering set to depend on the cutoff. -/
theorem cover_at {A B : ℕ → Prop} {C : ℕ → ℕ → Prop} {F : Finset ℕ}
    {x : ℝ} (hx : 0 < Real.log (Real.log x))
    (h : ∀ p : ℕ, p ≤ ⌊x⌋₊ → Nat.Prime p → A p → B p ∨ ∃ r ∈ F, C r p) :
    mass A x ≤ mass B x + ∑ r ∈ F, mass (C r) x := by
  simp only [mass,← sum_div,← add_div]
  apply div_le_div_of_nonneg_right _ hx.le
  rw [sum_comm (s := F),← sum_add_distrib]
  apply sum_le_sum
  intro p hp
  have hn := sum_nonneg (s := F) (fun r _ => nn (p := p) (C r))
  by_cases ha : A p
  · rw [ite_eq_left ha]
    rcases h p (mem_Icc.mp (mem_filter.mp hp).1).2 (mem_filter.mp hp).2 ha with hb|⟨r,hr,hc⟩
    · rw [ite_eq_left hb]
      exact le_add_of_nonneg_right hn
    · apply le_add_of_nonneg_of_le (nn B)
      exact (show (1:ℝ)/p ≤ (if C r p then (1:ℝ)/p else 0) by rw [ite_eq_left hc]).trans
        (single_le_sum (f := fun s => if C s p then (1:ℝ)/p else 0) (fun s _ => nn (C s)) hr)
  rw [ite_eq_right ha]
  exact add_nonneg (nn B) hn

private theorem cover {A B : ℕ → Prop} {C : ℕ → ℕ → Prop} {F : Finset ℕ}
    (h : ∀ p : ℕ, Nat.Prime p → A p → B p ∨ ∃ r ∈ F, C r p) :
    ∀ᶠ x in atTop, mass A x ≤ mass B x + ∑ r ∈ F, mass (C r) x := by
  filter_upwards [scale.eventually (eventually_gt_atTop 0)] with x hx
  exact cover_at hx (fun p _ => h p)

theorem zero_of_summable {P : ℕ → Prop}
    (h : Summable (fun p => if P p then (1:ℝ)/p else 0)) :
    Tendsto (mass P) atTop (𝓝 0) := by
  have hu := tendsto_const_nhds (x := ∑' p, if P p then (1:ℝ)/p else 0) (f := atTop (α := ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (hu.div_atTop scale) ?_ ?_
  · filter_upwards [scale.eventually (eventually_gt_atTop 0)] with x hx
    exact div_nonneg (sum_nonneg fun _ _ => nn P) hx.le
  · filter_upwards [scale.eventually (eventually_gt_atTop 0)] with x hx
    exact div_le_div_of_nonneg_right (h.sum_le_tsum _ (fun _ _ => nn P)) hx.le

theorem finite_of_selected {r : ℕ} (h : r ∈ Set.range Mullin.seq) :
    {p : ℕ | mismatch r p}.Finite := by
  obtain ⟨k,rfl⟩ := h
  refine ((range k).image (fun i => Mullin.seq (i+1))).finite_toSet.subset ?_
  rintro p ⟨i,rfl,hr,hc⟩
  exact mem_image.mpr ⟨i,mem_range.mpr (lt_of_not_ge
    (fun hi => hc ((test hr).mpr (seq_dvd_prod k i hi)))),rfl⟩

theorem zero_of_selected {r : ℕ} (h : r ∈ Set.range Mullin.seq) :
    Tendsto (mass (mismatch r)) atTop (𝓝 0) := by
  apply zero_of_summable
  apply summable_of_ne_finset_zero (s := (finite_of_selected h).toFinset)
  intro p hp
  exact ite_eq_right (fun hh => hp ((finite_of_selected h).mem_toFinset.mpr hh))

/-- The selected primes are counted by size, independently of selection time.
Only a positive upper relative harmonic density is required. -/
def PositiveMass : Prop := ∃ δ : ℝ, 0 < δ ∧ ∃ᶠ x in atTop, δ ≤ mass selected x

/-- At each fixed prime, the failures contribute o(log log x). -/
def SparseMismatch : Prop := ∀ r : ℕ, r.Prime → Tendsto (mass (mismatch r)) atTop (𝓝 0)

private theorem odd_of_selected {p : ℕ} (h : selected p) : p ≡ 1 [MOD 2] := by
  obtain ⟨i,rfl⟩ := h
  exact Nat.odd_iff.mp (EuclidClasses.seq_odd (by omega : 1 ≤ i+1))

theorem bound (F : Finset ℕ) (hF : (F : Set ℕ) ⊆ MissingPrimes) :
    ∀ᶠ x in atTop, mass selected x ≤ mass (sift 2 F) x + ∑ r ∈ F, mass (mismatch r) x := by
  apply cover
  intro p _ hp
  by_cases h : ∀ r ∈ F, ¬p ≡ 1 [MOD r]
  · exact Or.inl ⟨odd_of_selected hp,h⟩
  push Not at h
  obtain ⟨r,hr,hp'⟩ := h
  obtain ⟨i,rfl⟩ := hp
  exact Or.inr ⟨r,hr,i,rfl,hp',fun he => missing_not_dvd_prod (hF hr) i ((test hp').mp he)⟩

/-- The good size cutoffs may depend on the finite list of tests. -/
def Joint : Prop := ∃ δ : ℝ, 0 < δ ∧
  ∀ F : Finset ℕ, (∀ r ∈ F, Nat.Prime r) → ∀ ε : ℝ, 0 < ε →
    ∃ᶠ x in atTop, δ ≤ mass selected x ∧ (∑ r ∈ F, mass (mismatch r) x) < ε

theorem joint (hp : PositiveMass) (hs : SparseMismatch) : Joint := by
  obtain ⟨δ,hδ,hd⟩ := hp
  refine ⟨δ,hδ,fun F hF ε hε => ?_⟩
  have ht := tendsto_finsetSum (f := fun r => mass (mismatch r)) (a := fun _ => (0:ℝ))
    F (fun r hr => hs r (hF r hr))
  rw [sum_const_zero] at ht
  exact hd.and_eventually (ht.eventually_lt_const hε)

private theorem odd_of_miss {r : ℕ} (h : r ∈ MissingPrimes) : Odd r :=
  Nat.odd_iff.mpr <| h.1.eq_two_or_odd.resolve_left (fun he => h.2 0 (seq_zero.trans he.symm))

private theorem small_sift (hw : ¬ WeakMullin) {ε : ℝ} (hε : 0 < ε) :
    ∃ F : Finset ℕ, (F : Set ℕ) ⊆ MissingPrimes ∧ ∀ᶠ x in atTop, mass (sift 2 F) x < ε := by
  obtain ⟨F,hF,h⟩ := not_wm_product_diverges hw (2/ε)
  have ht := sift_limit F (by decide : 1 < 2) (fun r hr =>
    ⟨(hF hr).1,Nat.coprime_two_left.mpr (odd_of_miss (hF hr))⟩)
  have he : (∏ r ∈ F, (1 - 1 / (r.totient:ℝ))) =
      (∏ r ∈ F, ((r:ℝ)-1) / ((r:ℝ)-2))⁻¹ := by
    rw [← prod_inv_distrib]
    apply prod_congr rfl
    intro r hr
    have hp := (hF hr).1
    have hv : 1 < (r:ℝ) := by exact_mod_cast hp.one_lt
    rw [Nat.totient_prime hp,Nat.cast_sub hp.pos,Nat.cast_one,inv_div]
    field_simp
    ring
  rw [he,show Nat.totient 2 = 1 by decide,Nat.cast_one,div_one,one_mul] at ht
  have hu : (∏ r ∈ F, ((r:ℝ)-1) / ((r:ℝ)-2))⁻¹ < ε := by
    have hh := inv_anti₀ (by positivity : 0 < 2/ε) h
    rw [inv_div] at hh
    linarith
  exact ⟨F,hF,ht.eventually_lt_const hu⟩

/-- If the missed primes have divergent reciprocal sum, a single finite
list of fixed tests accounts for all but ε of the normalized selected mass. -/
theorem obstruction (hw : ¬ WeakMullin) {ε : ℝ} (hε : 0 < ε) :
    ∃ F : Finset ℕ, (F : Set ℕ) ⊆ MissingPrimes ∧
      ∀ᶠ x in atTop, mass selected x < ε + ∑ r ∈ F, mass (mismatch r) x := by
  obtain ⟨F,hF,hs⟩ := small_sift hw hε
  refine ⟨F,hF,?_⟩
  filter_upwards [bound F hF,hs] with x hx hx'
  exact hx.trans_lt (add_lt_add_left hx' _)

theorem weak_of_joint (hj : Joint) : WeakMullin := by
  by_contra hw
  obtain ⟨δ,hδ,hd⟩ := hj
  obtain ⟨F,hF,h⟩ := obstruction hw (by positivity : 0 < δ/2)
  obtain ⟨x,⟨hx,hx'⟩,hx''⟩ :=
    ((hd F (fun r hr => (hF hr).1) (δ/2) (by positivity)).and_eventually h).exists
  linarith

private theorem lost_zero (hw : WeakMullin) :
    Tendsto (mass (fun p => p ∈ MissingPrimes)) atTop (𝓝 0) := by
  apply zero_of_summable
  exact hw.congr (fun p => by simp only [Set.indicator_apply])

/-- Under Weak Mullin, a missed prime forces asymptotically the full
progression to fail the cofactor test. -/
theorem missed_limit (hw : WeakMullin) {r : ℕ} (hr : r ∈ MissingPrimes) :
    Tendsto (mass (mismatch r)) atTop (𝓝 (1 / (r.totient:ℝ))) := by
  let A (p : ℕ) := p ≡ 1 [MOD r]
  have ht := progression r hr.1.one_lt
  have hl := cover (A := A) (B := fun p => p ∈ MissingPrimes)
    (C := mismatch) (F := {r}) (by
      intro p hp h
      by_cases hs : ∃ k, Mullin.seq k = p
      · obtain ⟨k,rfl⟩ := hs
        cases k with
        | zero =>
          change Mullin.seq 0 ≡ 1 [MOD r] at h
          rw [seq_zero,Nat.ModEq] at h
          have := hr.1.two_le
          have := Nat.odd_iff.mp (odd_of_miss hr)
          rw [Nat.mod_eq_of_lt (by omega : 2 < r),Nat.mod_eq_of_lt (by omega : 1 < r)] at h
          omega
        | succ k =>
          exact Or.inr ⟨r,mem_singleton_self _,k,rfl,h,
            fun hc => missing_not_dvd_prod hr k ((test h).mp hc)⟩
      exact Or.inl ⟨hp,fun k he => hs ⟨k,he⟩⟩)
  have hu := cover (A := mismatch r) (B := A) (C := mismatch) (F := ∅)
    (fun p _ ⟨i,hi,h,_⟩ => Or.inl h)
  have hb := ht.sub (lost_zero hw)
  rw [sub_zero] at hb
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hb ht ?_ ?_
  · filter_upwards [hl] with x hx
    rw [sum_singleton] at hx
    exact sub_le_iff_le_add'.mpr hx
  · simpa only [sum_empty,add_zero] using hu

theorem mullin_of_joint (hj : Joint) : MullinConjecture := by
  have hw := weak_of_joint hj
  obtain ⟨δ,_,hd⟩ := hj
  intro r hr
  have hp := (MullinGroup.isPrime_iff_natPrime r).mp hr
  by_contra ht
  have hm : r ∈ MissingPrimes := ⟨hp,fun k he => ht ⟨k,he⟩⟩
  let d : ℝ := 1 / r.totient
  have hpos : 0 < d := by
    have := Nat.totient_pos.mpr hp.pos
    unfold d
    positivity
  have hf := hd {r} (by simpa) (d/2) (by positivity)
  obtain ⟨x,⟨-,hx⟩,hx'⟩ := (hf.and_eventually
    ((missed_limit hw hm).eventually_const_lt (show d/2 < d by linarith))).exists
  rw [sum_singleton] at hx
  exact hx.not_ge hx'.le

theorem positive_of_mullin (h : MullinConjecture) : PositiveMass := by
  have he := cover (A := fun p => p ≡ 1 [MOD 2]) (B := selected) (C := mismatch) (F := ∅)
    (by
      intro p hp hodd
      obtain ⟨i,rfl⟩ := h p ((MullinGroup.isPrime_iff_natPrime _).mpr hp)
      cases i with
      | zero =>
        rw [seq_zero] at hodd
        exact ((by decide : ¬2 ≡ 1 [MOD 2]) hodd).elim
      | succ i => exact Or.inl ⟨i,rfl⟩)
  have ht := progression 2 (by decide)
  rw [show Nat.totient 2 = 1 by decide,Nat.cast_one,div_one] at ht
  refine ⟨1/2,by norm_num,Eventually.frequently ?_⟩
  filter_upwards [he,ht.eventually_const_lt (by norm_num : (1:ℝ)/2 < 1)] with x hx hx'
  rw [sum_empty,add_zero] at hx
  exact hx'.le.trans hx

theorem sparse_of_mullin (h : MullinConjecture) : SparseMismatch :=
  fun r hr => zero_of_selected (h r ((MullinGroup.isPrime_iff_natPrime _).mpr hr))

theorem mullin_iff : MullinConjecture ↔ PositiveMass ∧ SparseMismatch :=
  ⟨fun h => ⟨positive_of_mullin h,sparse_of_mullin h⟩,
    fun h => mullin_of_joint (joint h.1 h.2)⟩

theorem mullin_iff_joint : MullinConjecture ↔ Joint :=
  ⟨fun h => joint (positive_of_mullin h) (sparse_of_mullin h),mullin_of_joint⟩


/-- The test at every prime in F succeeds at the selection of p. -/
def passes (F : Finset ℕ) (p : ℕ) : Prop :=
  selected p ∧ ∀ r ∈ F, ¬mismatch r p

private theorem pass_le {F G : Finset ℕ} (h : G ⊆ F) (hg : (G : Set ℕ) ⊆ MissingPrimes) :
    ∀ᶠ x in atTop, mass (passes F) x ≤ mass (sift 2 G) x := by
  have he := cover (A := passes F) (B := sift 2 G) (C := mismatch) (F := ∅) (by
    rintro p _ ⟨hp,ht⟩
    refine Or.inl ⟨odd_of_selected hp,?_⟩
    obtain ⟨i,rfl⟩ := hp
    intro r hr he
    exact ht r (h hr) ⟨i,rfl,he,fun hc => missing_not_dvd_prod (hg hr) i ((test he).mp hc)⟩)
  simpa only [sum_empty,add_zero] using he

/-- Under Weak Mullin the exact pass rate is the Euler product over
only those primes of F which the original sequence misses. -/
theorem pass_limit (hw : WeakMullin) (F : Finset ℕ) (hf : ∀ r ∈ F, Nat.Prime r) :
    Tendsto (mass (passes F)) atTop
      (𝓝 (∏ r ∈ F with r ∈ MissingPrimes, (1 - 1 / (r.totient:ℝ)))) := by
  let G := F.filter fun r => r ∈ MissingPrimes
  let H := F.filter fun r => r ∈ Set.range Mullin.seq
  let A (p : ℕ) := sift 2 G p ∧ selected p
  have hg : (G : Set ℕ) ⊆ MissingPrimes := fun r hr => (mem_filter.mp hr).2
  have ht := sift_limit G (by decide : 1 < 2) (fun r hr =>
    ⟨(hg hr).1,Nat.coprime_two_left.mpr (odd_of_miss (hg hr))⟩)
  rw [show Nat.totient 2 = 1 by decide,Nat.cast_one,div_one,one_mul] at ht
  have hl := cover (A := sift 2 G) (B := A) (C := fun _ p => p ∈ MissingPrimes)
    (F := {2}) (by
      intro p hp hs
      by_cases ha : selected p
      · exact Or.inl ⟨hs,ha⟩
      refine Or.inr ⟨2,mem_singleton_self _,hp,?_⟩
      rintro (_|i) rfl
      · exact (by decide : ¬2 ≡ 1 [MOD 2]) (seq_zero ▸ hs.1)
      · exact ha ⟨i,rfl⟩)
  have he := cover (A := A) (B := passes F) (C := mismatch) (F := H) (by
    rintro p _ ⟨hs,ha⟩
    by_cases h : ∀ r ∈ F, ¬mismatch r p
    · exact Or.inl ⟨ha,h⟩
    push Not at h
    obtain ⟨r,hr,h⟩ := h
    refine Or.inr ⟨r,mem_filter.mpr ⟨hr,?_⟩,h⟩
    by_contra hn
    obtain ⟨i,hi,hp,-⟩ := h
    exact hs.2 r (mem_filter.mpr ⟨hr,hf r hr,fun i he => hn ⟨i,he⟩⟩) hp)
  have hz := tendsto_finsetSum (f := fun r => mass (mismatch r)) (a := fun _ => (0:ℝ))
    H (fun r hr => zero_of_selected (mem_filter.mp hr).2)
  rw [sum_const_zero] at hz
  have hu := (ht.sub (lost_zero hw)).sub hz
  rw [sub_zero,sub_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hu ht ?_ (pass_le (filter_subset _ _) hg)
  filter_upwards [hl,he] with x hx hx'
  rw [sum_singleton] at hx
  exact sub_le_iff_le_add.mpr ((sub_le_iff_le_add.mpr hx).trans hx')

/-- Positive pass rate, with the same lower bound for all finite tests.
The cutoffs can be arbitrarily far apart and depend on F. -/
def UniformPass : Prop := ∃ δ : ℝ, 0 < δ ∧
  ∀ F : Finset ℕ, (∀ r ∈ F, Nat.Prime r) → ∃ᶠ x in atTop, δ ≤ mass (passes F) x

theorem weak_of_pass (h : UniformPass) : WeakMullin := by
  obtain ⟨δ,hδ,hd⟩ := h
  by_contra hw
  obtain ⟨F,hF,hs⟩ := small_sift hw hδ
  obtain ⟨x,hx,hx',hx''⟩ := ((hd F (fun r hr => (hF hr).1)).and_eventually
    ((pass_le (Subset.refl F) hF).and hs)).exists
  exact hx''.not_ge (hx.trans hx')

private theorem factor_bound {r : ℕ} (hr : r ∈ MissingPrimes) :
    Real.exp (-3*(1/(r:ℝ))) ≤ 1 - 1 / (r.totient:ℝ) := by
  have h3 : 3 ≤ r := by
    have := hr.1.two_le
    have := Nat.odd_iff.mp (odd_of_miss hr)
    omega
  have h3' : (3:ℝ) ≤ r := by exact_mod_cast h3
  have hp : (0:ℝ) < r := by linarith
  have hm : (0:ℝ) < r-2 := by linarith
  have hn : (0:ℝ) < r-1 := by linarith
  have hh : ((r:ℝ)-1)/(r-2) ≤ Real.exp (3*(1/r)) := by
    apply le_trans _ (Real.add_one_le_exp _)
    field_simp
    linarith
  rw [neg_mul,Real.exp_neg,Nat.totient_prime hr.1,Nat.cast_sub hr.1.pos,Nat.cast_one]
  refine (inv_anti₀ (div_pos hn hm) hh).trans ?_
  rw [inv_div]
  field_simp
  linarith

theorem pass_of_weak (hw : WeakMullin) : UniformPass := by
  let w := Set.indicator MissingPrimes (fun r : ℕ => 1/(r:ℝ))
  have hs : Summable w := hw
  have hn (r : ℕ) : 0 ≤ w r := by unfold w; rw [Set.indicator_apply]; split <;> positivity
  let d := Real.exp (-3 * ∑' r, w r)
  have hd : 0 < d := Real.exp_pos _
  refine ⟨d/2,by positivity,?_⟩
  intro F hf
  let G := F.filter fun r => r ∈ MissingPrimes
  have hl : d ≤ ∏ r ∈ G, (1 - 1 / (r.totient:ℝ)) := calc
    _ ≤ Real.exp (-3 * ∑ r ∈ G, w r) := Real.exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left (hs.sum_le_tsum G (fun r _ => hn r)) (by norm_num))
    _ = ∏ r ∈ G, Real.exp (-3 * w r) := by rw [Finset.mul_sum,Real.exp_sum]
    _ ≤ _ := by
      apply prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le)
      intro r hr
      have hh := (mem_filter.mp hr).2
      unfold w
      rw [Set.indicator_of_mem hh]
      exact factor_bound hh
  exact ((pass_limit hw F hf).eventually_const_lt ((half_lt_self hd).trans_le hl)).frequently.mono
    (fun _ hx => hx.le)

theorem weak_iff_pass : WeakMullin ↔ UniformPass :=
  ⟨pass_of_weak,weak_of_pass⟩

/-- A strictly submaximal subsequence at each single test suffices once
there is uniform positive mass passing arbitrary finite lists. -/
def StrictGap : Prop := ∀ r : ℕ, r.Prime → ∃ d : ℝ, d < 1 / (r.totient:ℝ) ∧
  ∃ᶠ x in atTop, mass (mismatch r) x ≤ d

theorem mullin_iff_pass : MullinConjecture ↔ UniformPass ∧ StrictGap := by
  constructor
  · intro h
    refine ⟨pass_of_weak (mc_implies_wm h),fun r hr => ?_⟩
    have hp : 0 < 1 / (r.totient:ℝ) := by have := Nat.totient_pos.mpr hr.pos; positivity
    exact ⟨_,half_lt_self hp,((sparse_of_mullin h r hr).eventually_lt_const
      (half_pos hp)).frequently.mono (fun _ hx => hx.le)⟩
  rintro ⟨h,hg⟩ r hr
  have hp := (MullinGroup.isPrime_iff_natPrime _).mp hr
  by_contra ht
  have hm : r ∈ MissingPrimes := ⟨hp,fun k he => ht ⟨k,he⟩⟩
  obtain ⟨d,hd,hf⟩ := hg r hp
  obtain ⟨x,hx,hx'⟩ := (hf.and_eventually
    ((missed_limit (weak_of_pass h) hm).eventually_const_lt hd)).exists
  exact hx'.not_ge hx

/-- This predicate uses the first N actual choices after the seed. -/
def sample (T : ℕ → Prop) (N p : ℕ) : Prop :=
  ∃ i < N, Mullin.seq (i+1) = p ∧ T i

def success (F : Finset ℕ) (i : ℕ) : Prop :=
  ∀ r ∈ F, Mullin.seq (i+1) ≡ 1 [MOD r] → cofactor i ≡ 1 [MOD r]

def failure (r i : ℕ) : Prop :=
  Mullin.seq (i+1) ≡ 1 [MOD r] ∧ ¬cofactor i ≡ 1 [MOD r]

private theorem success_iff (F : Finset ℕ) (p : ℕ) :
    passes F p ↔ ∃ i, Mullin.seq (i+1) = p ∧ success F i := by
  constructor
  · rintro ⟨⟨i,rfl⟩,h⟩
    exact ⟨i,rfl,fun r hr he => by_contra fun hc => h r hr ⟨i,rfl,he,hc⟩⟩
  rintro ⟨i,rfl,h⟩
  refine ⟨⟨i,rfl⟩,?_⟩
  rintro r hr ⟨j,hj,hp,hc⟩
  obtain rfl : j = i := Nat.succ.inj (seq_injective _ _ hj)
  exact hc (h r hr hp)

private theorem failure_iff (r p : ℕ) :
    mismatch r p ↔ ∃ i, Mullin.seq (i+1) = p ∧ failure r i := by
  constructor
  · rintro ⟨i,rfl,h⟩
    exact ⟨i,rfl,h⟩
  rintro ⟨i,rfl,h⟩
  exact ⟨i,rfl,h⟩

/-- At each fixed size cutoff some finite prefix realizes the full
mass. There is no claim of an effective bound on this prefix. -/
private theorem sample_max {P T : ℕ → Prop}
    (hp : ∀ p : ℕ, P p ↔ ∃ i, Mullin.seq (i+1) = p ∧ T i)
    {x : ℝ} (hx : 0 < Real.log (Real.log x)) :
    (∃ N, mass P x = mass (sample T N) x) ∧ ∀ N, mass (sample T N) x ≤ mass P x := by
  have h (p : ℕ) : ∃ n : ℕ, P p → Mullin.seq (n+1) = p ∧ T n := by
    by_cases ha : P p
    · obtain ⟨i,hi⟩ := (hp p).mp ha
      exact ⟨i,fun _ => hi⟩
    exact ⟨0,fun h => (ha h).elim⟩
  choose n hn using h
  have sub (N p : ℕ) : sample T N p → P p :=
    fun ⟨i,_,hi⟩ => (hp p).mpr ⟨i,hi⟩
  constructor
  · let S := (Icc 2 ⌊x⌋₊).filter Nat.Prime
    refine ⟨S.sup n+1,?_⟩
    unfold mass
    congr 1
    apply sum_congr rfl
    intro p hmem
    have he : sample T (S.sup n+1) p ↔ P p :=
      ⟨sub _ _,fun h => ⟨n p,Nat.lt_succ_of_le (le_sup (f := n) (show p ∈ S from hmem)),hn p h⟩⟩
    simp [he]
  intro N
  apply div_le_div_of_nonneg_right _ hx.le
  apply sum_le_sum
  intro p _
  by_cases hh : sample T N p
  · rw [ite_eq_left hh,ite_eq_left (sub _ _ hh)]
  rw [ite_eq_right hh]
  exact nn P

/-- A version using only finite observations, with the length chosen
after the bound on prime size. -/
theorem weak_iff_samples : WeakMullin ↔
    ∃ δ : ℝ, 0 < δ ∧ ∀ F : Finset ℕ, (∀ r ∈ F, Nat.Prime r) →
      ∃ᶠ x in atTop, ∃ N, δ ≤ mass (sample (success F) N) x := by
  rw [weak_iff_pass]
  constructor
  · rintro ⟨δ,hδ,hd⟩
    refine ⟨δ,hδ,fun F hf => ?_⟩
    apply ((hd F hf).and_eventually (scale.eventually (eventually_gt_atTop 0))).mono
    rintro x ⟨hx,hp⟩
    obtain ⟨N,hN⟩ := (sample_max (success_iff F) hp).1
    exact ⟨N,hN ▸ hx⟩
  rintro ⟨δ,hδ,hd⟩
  refine ⟨δ,hδ,fun F hf => ?_⟩
  apply ((hd F hf).and_eventually (scale.eventually (eventually_gt_atTop 0))).mono
  rintro x ⟨⟨N,hx⟩,hp⟩
  -- A single prefix suffices for the lower bound.
  exact hx.trans ((sample_max (success_iff F) hp).2 N)

/-- The upper estimate must hold for every prefix at the chosen cutoff.
Otherwise a delayed selection can escape observation. -/
theorem gap_iff_samples : StrictGap ↔
    ∀ r : ℕ, r.Prime → ∃ d : ℝ, d < 1 / (r.totient:ℝ) ∧
      ∃ᶠ x in atTop, ∀ N, mass (sample (failure r) N) x ≤ d := by
  constructor
  · intro h r hr
    obtain ⟨d,hd,hf⟩ := h r hr
    refine ⟨d,hd,?_⟩
    apply (hf.and_eventually (scale.eventually (eventually_gt_atTop 0))).mono
    rintro x ⟨hx,hp⟩ N
    exact ((sample_max (failure_iff r) hp).2 N).trans hx
  intro h r hr
  obtain ⟨d,hd,hf⟩ := h r hr
  refine ⟨d,hd,?_⟩
  apply (hf.and_eventually (scale.eventually (eventually_gt_atTop 0))).mono
  rintro x ⟨hx,hp⟩
  obtain ⟨N,hN⟩ := (sample_max (failure_iff r) hp).1
  exact hN.symm ▸ hx N


/-! ## A local question about consecutive products -/

/-- Use the two actual successive products. There is no change to the orbit. -/
def repeatAt (b r i : ℕ) : Prop :=
  (b * prod i + 1).minFac = r ∧ (b * prod (i+1) + 1).minFac = r

def repeated (b r p : ℕ) : Prop := ∃ i, Mullin.seq (i+1) = p ∧ repeatAt b r i

theorem failure_of_repeat {r b i : ℕ} (hr : r.Prime) (hh : repeatAt b r i) : failure r i := by
  have ha : r ∣ b * prod i + 1 := hh.1 ▸ Nat.minFac_dvd _
  have hb : r ∣ b * prod (i+1) + 1 := hh.2 ▸ Nat.minFac_dvd _
  have hn : ¬r ∣ prod i := fun hd => hr.not_dvd_one
    ((Nat.dvd_add_right (dvd_mul_of_dvd_right hd b)).mp ha)
  have he : Mullin.seq (i+1) ≡ 1 [MOD r] := by
    rw [← ZMod.natCast_eq_zero_iff,Nat.cast_add,Nat.cast_one,← eq_neg_iff_add_eq_zero] at ha
    rw [prod_succ,← mul_assoc,← ZMod.natCast_eq_zero_iff,Nat.cast_add,Nat.cast_one,
      Nat.cast_mul,ha,neg_one_mul] at hb
    rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_one]
    exact (neg_add_eq_zero.mp hb)
  exact ⟨he,fun hc => hn ((test he).mp hc)⟩

theorem least {r a : ℕ} (hr : r.Prime) (hd : r ∣ a+1)
    (hs : ∀ s : ℕ, Nat.Prime s → s < r → s ∣ a) : (a+1).minFac = r := by
  have hn : a+1 ≠ 1 := fun he => hr.not_dvd_one (he ▸ hd)
  have hp := Nat.minFac_prime hn
  apply le_antisymm (Nat.minFac_le_of_dvd hr.two_le hd)
  by_contra! h
  exact hp.not_dvd_one ((Nat.dvd_add_right (hs _ hp h)).mp (Nat.minFac_dvd _))

/-- If d is prime to r and the smaller primes already divide d times
the product, one of the r-1 allowed dilations witnesses each failure. -/
theorem repeat_of_failure {r d i : ℕ} (hr : r.Prime) (hd : ¬r ∣ d)
    (hs : ∀ s : ℕ, Nat.Prime s → s < r → s ∣ d * prod i) (h : failure r i) :
    ∃ k ∈ Ico 1 r, repeatAt (d*k) r i := by
  let : Fact r.Prime := ⟨hr⟩
  let u := (↑(d*prod i) : ZMod r)
  have hu : u ≠ 0 := (ZMod.natCast_eq_zero_iff _ _).not.mpr
    (fun hv => h.2 ((test h.1).mpr ((hr.dvd_mul.mp hv).resolve_left hd)))
  let k := (-u⁻¹).val
  have hk : (k : ZMod r) = -u⁻¹ := ZMod.natCast_zmod_val _
  have hk' : 0 < k := Nat.pos_of_ne_zero (fun he =>
    (neg_ne_zero.mpr (inv_ne_zero hu)) (hk.symm.trans (by rw [he,Nat.cast_zero])))
  have ha : r ∣ d*k*prod i+1 := by
    rw [mul_right_comm,← ZMod.natCast_eq_zero_iff,Nat.cast_add,Nat.cast_one,Nat.cast_mul,hk]
    change u * -u⁻¹ + 1 = 0
    rw [mul_neg,mul_inv_cancel₀ hu,neg_add_cancel]
  have hb : r ∣ d*k*prod (i+1)+1 := by
    rw [prod_succ,← mul_assoc,← Nat.modEq_zero_iff_dvd]
    have he := (h.1.mul_left (d*k*prod i)).add_right 1
    rw [mul_one] at he
    exact he.trans (Nat.modEq_zero_iff_dvd.mpr ha)
  have hv (s : ℕ) (hp : s.Prime) (hl : s < r) : s ∣ d*k*prod i := by
    rw [mul_right_comm]
    exact dvd_mul_of_dvd_left (hs s hp hl) _
  refine ⟨k,mem_Ico.mpr ⟨hk',ZMod.val_lt _⟩,least hr ha hv,least hr hb ?_⟩
  intro s hp hl
  rw [prod_succ,← mul_assoc]
  exact dvd_mul_of_dvd_left (hv s hp hl) _

/-- At the least missing prime the unscaled representatives suffice. -/
theorem at_head {r i : ℕ} (h : HeadDynamics.head i = r) :
    failure r i ↔ ∃ k ∈ Ico 1 r, repeatAt k r i := by
  subst r
  have hp := HeadDynamics.head_prime i
  constructor
  · intro hf
    have hh := repeat_of_failure hp hp.not_dvd_one (i := i) (by
      intro s hs hl
      obtain ⟨j,hj,rfl⟩ := HeadDynamics.inBag_of_prime_lt_head hs hl
      rw [one_mul]
      exact seq_dvd_prod _ _ hj) hf
    simpa only [one_mul] using hh
  rintro ⟨k,_,hk⟩
  exact failure_of_repeat hp hk

theorem mismatch_iff_repeat {r p : ℕ} (hr : r.Prime) :
    mismatch r p ↔ ∃ k ∈ Ico 1 r, repeated ((r-1).factorial*k) r p := by
  rw [failure_iff]
  constructor
  · rintro ⟨i,rfl,h⟩
    have hd : ¬r ∣ (r-1).factorial := by rw [hr.dvd_factorial]; have := hr.pos; omega
    obtain ⟨k,hk,hv⟩ := repeat_of_failure hr hd (fun s hp hl =>
      dvd_mul_of_dvd_left (Nat.dvd_factorial hp.pos (by omega)) _) h
    exact ⟨k,hk,i,rfl,hv⟩
  rintro ⟨k,_,i,rfl,h⟩
  exact ⟨i,rfl,failure_of_repeat hr h⟩

/-- Under failure at the current head, b = 1 would mean immediate capture. -/
theorem short_repeat {r i : ℕ} (h : HeadDynamics.head i = r) (hf : failure r i) :
    ∃ b ∈ Ico 2 r, repeatAt b r i := by
  obtain ⟨b,hb,hv⟩ := (at_head h).mp hf
  by_cases he : b = 1
  · have hd : r ∣ prod i+1 := by
      have hh := hv.1
      rw [he,one_mul] at hh
      exact hh ▸ Nat.minFac_dvd _
    have hp := HeadDynamics.seq_succ_eq_head_of_dvd (n := i) (h.symm ▸ hd)
    have hmod := hf.1
    have hr := h ▸ HeadDynamics.head_prime i
    rw [hp,h,Nat.ModEq,Nat.mod_self,Nat.mod_eq_of_lt hr.one_lt] at hmod
    omega
  rw [mem_Ico] at hb
  exact ⟨b,mem_Ico.mpr ⟨by omega,hb.2⟩,hv⟩

private theorem early_zero (N : ℕ) :
    Tendsto (mass (fun p => p ∈ (range N).image (fun i => Mullin.seq (i+1)))) atTop (𝓝 0) := by
  apply zero_of_summable
  apply summable_of_ne_finset_zero (s := (range N).image (fun i => Mullin.seq (i+1)))
  exact fun p hp => ite_eq_right hp

/-- Restrict to a family of selected primes before summing over the
r-2 allowed repeat classes. The initial stages have vanishing mass. -/
theorem short_cover {r : ℕ} (hh : ∀ᶠ i in atTop, HeadDynamics.head i = r)
    (T : ℕ → Prop) :
    ∃ old : ℕ → Prop, Tendsto (mass old) atTop (𝓝 0) ∧
      ∀ᶠ x in atTop, mass (fun p => mismatch r p ∧ T p) x ≤ mass old x +
        ∑ b ∈ Ico 2 r, mass (fun p => repeated b r p ∧ T p) x := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp hh
  refine ⟨_,early_zero N,cover ?_⟩
  rintro p _ ⟨hp,ht⟩
  obtain ⟨i,rfl,hf⟩ := (failure_iff r p).mp hp
  rcases lt_or_ge i N with hi|hi
  · exact Or.inl (mem_image.mpr ⟨i,mem_range.mpr hi,rfl⟩)
  obtain ⟨b,hb,hb'⟩ := short_repeat (hN i hi) hf
  exact Or.inr ⟨b,hb,⟨i,rfl,hb'⟩,ht⟩

/-- The extra slot between r-2 and r-1 matters. This asks for a common
subsequence of cutoffs for the finitely many b at each prime r. -/
def RepeatBound : Prop := ∀ r : ℕ, r.Prime → 3 ≤ r →
  ∃ᶠ x in atTop, ∀ b ∈ Ico 2 r, mass (repeated b r) x ≤ 1 / ((r:ℝ)-1)^2

/-- At the eventual least miss, the total mass in the short list of
repeat classes eventually exceeds every constant below the progression limit. -/
theorem repeat_lower (hw : WeakMullin) (hn : ¬MullinConjecture) :
    ∃ r : ℕ, r ∈ MissingPrimes ∧ 3 ≤ r ∧ (∀ᶠ i in atTop, HeadDynamics.head i = r) ∧
      ∀ c : ℝ, c < 1 / ((r:ℝ)-1) → ∀ᶠ x in atTop, c < ∑ b ∈ Ico 2 r, mass (repeated b r) x := by
  rw [HeadDynamics.mullin_iff_head_captured_io] at hn
  push Not at hn
  obtain ⟨N,hN⟩ := hn
  let r := HeadDynamics.head N
  have hr : r.Prime := HeadDynamics.head_prime N
  have he (i : ℕ) (hi : N ≤ i) : HeadDynamics.head i = r :=
    HeadDynamics.head_eq_of_no_capture hi hN
  have hm : r ∈ MissingPrimes := by
    refine ⟨hr,fun i hi => ?_⟩
    exact (HeadDynamics.head_missing (N+i)).2 ⟨i,by omega,hi.trans (he _ (by omega)).symm⟩
  have h3 : 3 ≤ r := by have := hr.two_le; have := Nat.odd_iff.mp (odd_of_miss hm); omega
  let old (p : ℕ) := p ∈ (range N).image fun i => Mullin.seq (i+1)
  have hc := cover (A := mismatch r) (B := old) (C := fun b => repeated b r)
    (F := Ico 2 r) (by
      intro p _ hp
      obtain ⟨i,rfl,hf⟩ := (failure_iff r p).mp hp
      rcases lt_or_ge i N with hi|hi
      · exact Or.inl (mem_image.mpr ⟨i,mem_range.mpr hi,rfl⟩)
      obtain ⟨b,hb,hb'⟩ := short_repeat (he i hi) hf
      exact Or.inr ⟨b,hb,i,rfl,hb'⟩)
  have ht := (missed_limit hw hm).sub (early_zero N)
  rw [sub_zero,Nat.totient_prime hr,Nat.cast_sub hr.pos,Nat.cast_one] at ht
  refine ⟨r,hm,h3,eventually_atTop.2 ⟨N,he⟩,fun c hlt => ?_⟩
  filter_upwards [hc,ht.eventually_const_lt hlt] with x hx hx'
  exact hx'.trans_le (sub_le_iff_le_add'.mpr hx)

theorem mullin_of_repeats (hw : WeakMullin) (h : RepeatBound) : MullinConjecture := by
  by_contra hn
  obtain ⟨r,hm,h3,_,hl⟩ := repeat_lower hw hn
  have hr := hm.1
  have hv : ((Ico 2 r).card:ℝ) * (1 / ((r:ℝ)-1)^2) < 1 / ((r:ℝ)-1) := by
    rw [Nat.card_Ico,Nat.cast_sub hr.two_le,Nat.cast_ofNat]
    have hh : 1 < (r:ℝ) := by exact_mod_cast hr.one_lt
    have hpos : (0:ℝ) < r-1 := by linarith
    field_simp
    linarith
  obtain ⟨x,hx,hx'⟩ := ((h r hr h3).and_eventually (hl _ hv)).exists
  have hu := sum_le_sum hx
  rw [sum_const,nsmul_eq_mul] at hu
  exact hx'.not_ge hu

theorem repeats_of_mullin (h : MullinConjecture) : RepeatBound := by
  intro r hr _
  have hv : 0 < 1 / ((r:ℝ)-1)^2 := by
    have hh : 1 < (r:ℝ) := by exact_mod_cast hr.one_lt
    have : (0:ℝ) < r-1 := by linarith
    positivity
  apply Eventually.frequently
  rw [eventually_all_finset]
  intro b _
  have he := cover (A := repeated b r) (B := mismatch r) (F := ∅) (C := mismatch)
    (by
      rintro p _ ⟨i,rfl,hb⟩
      exact Or.inl ((failure_iff _ _).mpr ⟨i,rfl,failure_of_repeat hr hb⟩))
  filter_upwards [he,(sparse_of_mullin h r hr).eventually_lt_const hv] with x hx hx'
  rw [sum_empty,add_zero] at hx
  exact hx.trans hx'.le

theorem mullin_iff_repeats : MullinConjecture ↔ UniformPass ∧ RepeatBound :=
  ⟨fun h => ⟨pass_of_weak (mc_implies_wm h),repeats_of_mullin h⟩,
    fun h => mullin_of_repeats (weak_of_pass h.1) h.2⟩

end PredecessorSieve
