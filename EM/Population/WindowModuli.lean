import EM.Population.QuadraticWindows
import EM.Population.PowerPredecessor

/-!
# Detecting missed primes by varying an integer modulus

For a modulus m test joint coverage at its distinct prime divisors.
If a positive proportion of m pass a fixed positive coverage threshold,
the sum of reciprocals of the missing primes converges. If more than
half the grid is reached for a proportion arbitrarily close to one,
every prime appears. The lower bounds on coverage are open.
-/

open Finset Mullin MullinGroup QuadraticWindows
open scoped Classical

namespace WindowModuli

/-- At one common start, more than 2^(-b) of the nonzero vectors
modulo the distinct prime divisors of m occur. -/
def Rich (b m : ℕ) : Prop :=
  ∃ (n : ℕ) (S : Finset ℕ),
    (∏ r ∈ m.primeFactors, (r-1)) < 2 ^ b * (grid m.primeFactors n S).card

noncomputable def good (b X : ℕ) := (Ioc 0 X).filter (Rich b)

theorem few_missing {m b : ℕ} (h : Rich b m) :
    (m.primeFactors.filter fun r => r ∈ MissingPrimes).card < b := by
  obtain ⟨n,S,hh⟩ := h
  have hs : (m.primeFactors.filter fun r => r ∈ MissingPrimes) ⊆
      m.primeFactors.filter fun r => ¬ HeadDynamics.InBag n r := by
    intro r hr
    obtain ⟨hr,hm⟩ := mem_filter.mp hr
    exact mem_filter.mpr ⟨hr,fun ⟨i,_,he⟩ => hm.2 i he⟩
  by_contra! hle
  have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) (hle.trans (card_le_card hs))
  exact hh.not_ge ((Nat.mul_le_mul_right _ hpow).trans
    (grid_bound _ (fun _ hr => Nat.prime_of_mem_primeFactors hr) n S))

/-- A single permanent miss excludes *every* positive multiple. -/
theorem excluded {q m : ℕ} (hm : q ∈ MissingPrimes) (hpos : 0 < m) (hd : q ∣ m) :
    ¬ Rich 1 m := by
  intro h
  have he := few_missing h
  have hp := card_pos.mpr (show (m.primeFactors.filter fun r => r ∈ MissingPrimes).Nonempty from
    ⟨q,mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hm.1,hd,hpos.ne'⟩,hm⟩⟩)
  omega

theorem single_bound {q : ℕ} (hm : q ∈ MissingPrimes) (X : ℕ) :
    (good 1 X).card + X/q ≤ X := by
  rw [← Nat.Ioc_filter_dvd_card_eq_div]
  have hdis : Disjoint (good 1 X) ((Ioc 0 X).filter fun m => q ∣ m) := by
    apply disjoint_left.mpr
    intro m hg hd
    exact excluded hm (mem_Ioc.mp (mem_filter.mp hg).1).1 (mem_filter.mp hd).2 (mem_filter.mp hg).2
  rw [← card_union_of_disjoint hdis]
  exact (card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))).trans
    (by rw [Nat.card_Ioc, Nat.sub_zero])

/-- An elementary formulation of upper density one, allowing a subsequence. -/
def FullUpper : Prop :=
  ∀ C X₀ : ℕ, ∃ X ≥ X₀, C * (X - (good 1 X).card) < X

theorem mullin_of_fullUpper (h : FullUpper) : MullinConjecture := by
  intro q hq
  have hp := (isPrime_iff_natPrime _).mp hq
  by_contra! hmiss
  obtain ⟨X,hX,hh⟩ := h (2*q) q
  have hl := single_bound (q := q) ⟨hp,hmiss⟩ X
  have hf : 1 ≤ X/q := (Nat.le_div_iff_mul_le hp.pos).mpr (by simpa using hX)
  have hc := Nat.mul_le_mul_left (2*q) (show X/q ≤ X - (good 1 X).card by omega)
  have hu := Nat.lt_mul_div_succ X hp.pos
  nlinarith [Nat.mul_le_mul_left q hf]

/-! ## A finite second moment for prime divisors -/

noncomputable def weight (F : Finset ℕ) : ℝ := ∑ p ∈ F, 1/(p:ℝ)
noncomputable def hits (F : Finset ℕ) (m : ℕ) : ℝ :=
  ((F.filter fun p => p ∣ m).card : ℝ)

private def flag (p m : ℕ) : ℝ := if p ∣ m then 1 else 0

private theorem hits_eq (F : Finset ℕ) (m : ℕ) :
    hits F m = ∑ p ∈ F, flag p m := by
  simp [hits,flag]

private theorem flag_sum (p X : ℕ) :
    ∑ m ∈ Ioc 0 X, flag p m = ((X/p : ℕ) : ℝ) := by
  simp [flag,Nat.Ioc_filter_dvd_card_eq_div]

theorem firstMoment (F : Finset ℕ) (hf : ∀ p ∈ F, Nat.Prime p) (X : ℕ) :
    X * weight F ≤ ∑ m ∈ Ioc 0 X, hits F m + (F.card : ℝ) := by
  simp_rw [hits_eq]
  rw [sum_comm,weight,mul_sum]
  have hc : (F.card : ℝ) = ∑ _p ∈ F, (1 : ℝ) := by simp
  rw [hc, ← sum_add_distrib]
  apply sum_le_sum
  intro p hp
  rw [flag_sum, ← mul_div_assoc, mul_one, div_le_iff₀ (by exact_mod_cast (hf p hp).pos : 0 < (p:ℝ))]
  rw [mul_comm]
  exact_mod_cast (Nat.lt_mul_div_succ X (hf p hp).pos).le

private theorem flag_pair {p r : ℕ} (hp : p.Prime) (hr : r.Prime) (X : ℕ) :
    ∑ m ∈ Ioc 0 X, flag p m * flag r m ≤
      (X:ℝ) * (1/p) * (1/r) + if p = r then (X:ℝ) * (1/p) else 0 := by
  by_cases he : p = r
  · subst r
    have hh (m : ℕ) : flag p m * flag p m = flag p m := by unfold flag; split <;> simp
    simp_rw [hh]
    rw [flag_sum,ite_eq_left trivial,mul_one_div]
    simp only [mul_one_div]
    apply (Nat.cast_div_le (m := X) (n := p)).trans
    apply le_add_of_nonneg_left
    positivity
  have hc := (Nat.coprime_primes hp hr).mpr he
  have hh (m : ℕ) : flag p m * flag r m = flag (p*r) m := by
    have ha : p*r ∣ m ↔ p ∣ m ∧ r ∣ m := by
      exact ⟨fun h => ⟨(dvd_mul_right _ _).trans h,(dvd_mul_left _ _).trans h⟩,
        fun h => hc.mul_dvd_of_dvd_of_dvd h.1 h.2⟩
    unfold flag
    by_cases h : p ∣ m <;> by_cases k : r ∣ m <;> simp [ha,h,k]
  simp_rw [hh]
  rw [flag_sum,ite_eq_right he,add_zero]
  apply (Nat.cast_div_le (m := X) (n := p*r)).trans
  simp [div_eq_mul_inv,mul_assoc,mul_comm,mul_left_comm]

private theorem second (F : Finset ℕ) (hf : ∀ p ∈ F, Nat.Prime p) (X : ℕ) :
    ∑ m ∈ Ioc 0 X, hits F m ^ 2 ≤ X * weight F ^ 2 + X * weight F := by
  calc
    _ = ∑ p ∈ F, ∑ r ∈ F, ∑ m ∈ Ioc 0 X, flag p m * flag r m := by
      simp_rw [hits_eq,sq,sum_mul,mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      rw [sum_comm]
    _ ≤ ∑ p ∈ F, ∑ r ∈ F, ((X:ℝ)*(1/p)*(1/r) + if p = r then (X:ℝ)*(1/p) else 0) :=
      sum_le_sum fun p hp => sum_le_sum fun r hr => flag_pair (hf _ hp) (hf _ hr) X
    _ = ∑ p ∈ F, ((X:ℝ)*(1/p)*weight F + (X:ℝ)*(1/p)) := by
      apply sum_congr rfl
      intro p hp
      rw [sum_add_distrib, sum_ite_eq,ite_eq_left hp,weight,mul_sum]
    _ = _ := by rw [sum_add_distrib,← sum_mul,← mul_sum,weight]; ring

/-- Finite variance bound. The error is from rounding counts of multiples. -/
theorem variance (F : Finset ℕ) (hf : ∀ p ∈ F, Nat.Prime p) (X : ℕ) :
    ∑ m ∈ Ioc 0 X, (hits F m - weight F)^2 ≤ ((X:ℝ) + 2*F.card)*weight F := by
  have ha : 0 ≤ weight F := by unfold weight; positivity
  simp_rw [sub_sq, sum_add_distrib, sum_sub_distrib,sum_const,Nat.card_Ioc,
    Nat.sub_zero,nsmul_eq_mul,← sum_mul,← mul_sum]
  nlinarith only [second F hf X,mul_le_mul_of_nonneg_right (firstMoment F hf X) ha]

private theorem hits_small {F : Finset ℕ} (hm : (↑F : Set ℕ) ⊆ MissingPrimes)
    {b m X : ℕ} (hg : m ∈ good b X) : hits F m < b := by
  obtain ⟨hx,hh⟩ := mem_filter.mp hg
  have hs : (F.filter fun p => p ∣ m) ⊆ m.primeFactors.filter (fun r => r ∈ MissingPrimes) := by
    intro p hp
    obtain ⟨hp,hd⟩ := mem_filter.mp hp
    have hu := hm hp
    exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hu.1,hd,(mem_Ioc.mp hx).1.ne'⟩,hu⟩
  unfold hits
  exact_mod_cast (card_le_card hs).trans_lt (few_missing hh)

/-- A finite upper bound on the number of moduli passing the test. -/
theorem density_bound {F : Finset ℕ} (hm : (↑F : Set ℕ) ⊆ MissingPrimes)
    (b X : ℕ) (h : (b:ℝ) ≤ weight F) :
    (good b X).card * (weight F - b)^2 ≤ ((X:ℝ) + 2*F.card)*weight F := by
  apply le_trans _ (variance F (fun _ hp => (hm hp).1) X)
  calc
    _ = ∑ _m ∈ good b X, (weight F - b)^2 := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ m ∈ good b X, (hits F m - weight F)^2 := by
      apply sum_le_sum
      intro m hg
      rw [sub_sq_comm (hits F m)]
      exact pow_le_pow_left₀ (sub_nonneg.mpr h) (sub_le_sub_left (hits_small hm hg).le _) _
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)

/-- One fixed threshold passes on at least δX moduli up to X, for
arbitrarily large X. Each modulus can use its own start and sample. -/
def PositiveUpper (b : ℕ) (δ : ℝ) : Prop :=
  ∀ X₀ : ℕ, ∃ X ≥ X₀, δ*X ≤ ((good b X).card : ℝ)

theorem weight_bound {b : ℕ} {δ : ℝ} (hd : 0 < δ) (hg : PositiveUpper b δ)
    {F : Finset ℕ} (hm : (↑F : Set ℕ) ⊆ MissingPrimes) :
    weight F ≤ max (2*b : ℝ) (8/δ) := by
  rcases le_or_gt (weight F) (2*b : ℝ) with h|h
  · exact h.trans (le_max_left _ _)
  apply le_trans _ (le_max_right _ _)
  obtain ⟨X,hX,hgood⟩ := hg (2*F.card+1)
  have hx : 0 < (X:ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hu : 2*(F.card : ℝ) ≤ X := by exact_mod_cast (show 2*F.card ≤ X by omega)
  have hb : 0 ≤ (b:ℝ) := by positivity
  have ha : 0 < weight F := by linarith
  have hvar := density_bound hm b X (by linarith)
  have hh : δ*X*(weight F/2)^2 ≤ (2*X)*weight F := calc
    _ ≤ (good b X).card * (weight F-b)^2 := by
      exact mul_le_mul hgood (pow_le_pow_left₀ (by linarith) (by linarith) _)
        (sq_nonneg _) (by positivity)
    _ ≤ _ := hvar.trans (mul_le_mul_of_nonneg_right (by linarith) ha.le)
  rw [le_div_iff₀ hd]
  apply le_of_mul_le_mul_left _ (mul_pos hx ha)
  linarith only [hh]

theorem weakMullin_of_weight_bound {C : ℝ}
    (hbound : ∀ F : Finset ℕ, (↑F : Set ℕ) ⊆ MissingPrimes → weight F ≤ C) :
    WeakMullin := by
  unfold WeakMullin
  apply summable_of_sum_le (c := C)
  · intro i
    simp only [Pi.zero_apply,Set.indicator]
    split <;> positivity
  intro F
  have hs : (↑(F.filter fun p => p ∈ MissingPrimes) : Set ℕ) ⊆ MissingPrimes :=
    fun _ hp => (mem_filter.mp hp).2
  have h := hbound _ hs
  unfold weight at h
  rw [sum_filter] at h
  simpa only [Set.indicator] using h

theorem weakMullin_of_positiveUpper {b : ℕ} {δ : ℝ} (hd : 0 < δ)
    (hg : PositiveUpper b δ) : WeakMullin := by
  exact weakMullin_of_weight_bound (fun _ hm => weight_bound hd hg hm)

theorem branching_of_positiveUpper {b : ℕ} {δ : ℝ} (hd : 0 < δ)
    (hg : PositiveUpper b δ) :
    ∀ N, ∃ n ≥ N, (Mullin.prod n + 1).primeFactors.Nontrivial :=
  PowerPredecessor.branching_iff.mp
    (CompositeFloor.infinitelyManyComposite_of_weakMullin (weakMullin_of_positiveUpper hd hg))

end WindowModuli
