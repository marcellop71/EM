import EM.Population.GeometricCore
import EM.Population.WindowModuli
import EM.Population.CoverageLadder

/-!
# An arithmetic mean over geometric lengths

Only factors of 2^d - 1 need be inspected at length d. Count its
distinct prime factors shared with every tested pair of adjacent
normalized sums. Each missed prime p contributes on the entire
progression (p-1)ℕ, with no exceptions even at small starting indices.
-/

open Finset Mullin MullinGroup HeadDynamics GeometricCore

namespace GeometricDivisors

def common (d n : ℕ) := Nat.gcd (2^d - 1) (core d n * core d (n+1))

/-- Prime divisors of the gcd across all pairs through start t. -/
def remaining (d t : ℕ) :=
  @Finset.filter ℕ (fun p => ∀ n ∈ range (t+1), p ∣ common d n)
    (fun p => inferInstanceAs (Decidable (∀ n ∈ range (t+1), p ∣ common d n)))
    (2^d - 1).primeFactors

theorem mem_remaining {d t p : ℕ} (hd : 0 < d) :
    p ∈ remaining d t ↔ p.Prime ∧ ∀ n ≤ t, p ∣ common d n := by
  rw [remaining,mem_filter,Nat.mem_primeFactors]
  simp only [mem_range,Nat.lt_succ_iff]
  constructor
  · exact fun h => ⟨h.1.1,h.2⟩
  rintro ⟨hp,h⟩
  exact ⟨⟨hp,(h 0 (Nat.zero_le _)).trans (Nat.gcd_dvd_left _ _),
    (Nat.sub_pos_of_lt (Nat.one_lt_pow hd.ne' (by decide : 1 < 2))).ne'⟩,h⟩

theorem remaining_anti (d : ℕ) : Antitone (remaining d) := by
  intro t u ht p hp
  obtain ⟨hp,h⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨hp,fun n hn => h n (range_mono (Nat.succ_le_succ ht) hn)⟩

def cost (D : ℕ) (s : ℕ → ℕ) :=
  ∑ d ∈ Ioc 0 D, (remaining d (s d)).card

def budget (D : ℕ) (F : Finset ℕ) := ∑ p ∈ F, D / (p-1)

private theorem mersenne_pos {d : ℕ} (hd : 0 < d) : 0 < 2^d - 1 :=
  Nat.sub_pos_of_lt (Nat.one_lt_pow hd.ne' (by decide))

theorem common_pos {d : ℕ} (hd : 0 < d) (n : ℕ) : 0 < common d n :=
  Nat.gcd_pos_of_pos_left _ (mersenne_pos hd)

/-- A finite lower bound. It suffices that p be absent through n+1. -/
theorem forced {p d n : ℕ} (hp : p.Prime) (hd : 0 < d) (hm : p-1 ∣ d)
    (ha : ¬ InBag (n+1) p) : p ∈ (common d n).primeFactors := by
  let : Fact p.Prime := ⟨hp⟩
  have h2 : p ≠ 2 := fun h => ha ⟨0,Nat.zero_le _,seq_zero.trans h.symm⟩
  refine Nat.mem_primeFactors.mpr ⟨hp,Nat.dvd_gcd ?_ ?_,(common_pos hd n).ne'⟩
  · have hh : ((2 : ℕ) : ZMod p) ≠ 0 :=
      mt (ZMod.natCast_eq_zero_iff _ _).mp (mt (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2)
    apply (Nat.modEq_iff_dvd' (show 1 ≤ 2^d from (Nat.one_lt_pow hd.ne' (by decide : 1 < 2)).le)).mp
    rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_one,Nat.cast_pow,GeometricWindows.power_one hm hh]
  rw [hp.dvd_mul,dvd_core_iff h2 hd hm,dvd_core_iff h2 hd hm]
  by_cases hh : p ∣ prod n + 1
  · refine .inr ⟨ha,fun ht => ?_⟩
    have hu := Nat.dvd_gcd hh ht
    rw [(coprime_euclid_succ n).gcd_eq_one] at hu
    exact hp.not_dvd_one hu
  exact .inl ⟨fun hb => ha (inBag_mono hb),hh⟩

theorem survives {p d t : ℕ} (hp : p.Prime) (hd : 0 < d) (hm : p-1 ∣ d)
    (ha : ¬ InBag (t+1) p) : p ∈ remaining d t := by
  refine (mem_remaining hd).mpr ⟨hp,fun n hn => ?_⟩
  exact Nat.dvd_of_mem_primeFactors (forced hp hd hm (n := n)
    (fun ⟨i,hi,he⟩ => ha ⟨i,by omega,he⟩))

/-- Even an incidental factor has not been selected by the end
of the tested prefix. This also covers a selection at the last step. -/
theorem not_in_bag {d p t : ℕ} (hd : 0 < d) (hp : p ∈ remaining d t) :
    ¬ InBag (t+1) p := by
  obtain ⟨hp,hh⟩ := (mem_remaining hd).mp hp
  let : Fact p.Prime := ⟨hp⟩
  have hdvd := (hh t le_rfl).trans (Nat.gcd_dvd_right _ _)
  rw [hp.dvd_mul] at hdvd
  by_cases h2 : p = 2
  · subst p
    exact False.elim (hdvd.elim (core_odd hd _) (core_odd hd _))
  intro hb
  have hz := hdvd.resolve_right (after h2 hd hb)
  by_cases ha : InBag t p
  · exact after h2 hd ha hz
  obtain ⟨i,hi,he⟩ := hb
  have hi' : i = t+1 := by
    by_contra ht
    exact ha ⟨i,by omega,he⟩
  subst i
  have hh' : p ∣ prod t + 1 := he ▸ QuadraticStep.seq_succ_dvd_euclid t
  have hn : core d t ≠ 0 := fun h => core_odd hd t (h ▸ dvd_zero 2)
  have hu : ¬ p ∣ GeometricWindows.series d t := by
    rw [← ZMod.natCast_eq_zero_iff,GeometricWindows.hit hd hh']
    exact one_ne_zero
  rw [dvd_iff_padicValNat_ne_zero hn,val_core h2 hd,padicValNat.eq_zero_of_not_dvd hu] at hz
  exact hz (Nat.zero_sub _)

theorem exact_at_multiples {p d t : ℕ} (hp : p.Prime) (hd : 0 < d) (hm : p-1 ∣ d) :
    p ∈ remaining d t ↔ ¬ InBag (t+1) p :=
  ⟨not_in_bag hd,survives hp hd hm⟩

theorem budget_le {F : Finset ℕ} (D : ℕ) (s : ℕ → ℕ)
    (hp : ∀ p ∈ F, Nat.Prime p)
    (ha : ∀ d ∈ Ioc 0 D, ∀ p ∈ F, ¬ InBag (s d+1) p) :
    budget D F ≤ cost D s := by
  unfold budget
  simp_rw [← Nat.Ioc_filter_dvd_card_eq_div,card_filter]
  rw [sum_comm]
  apply sum_le_sum
  intro d hd
  rw [← card_filter]
  apply card_le_card
  intro p h
  obtain ⟨hf,hm⟩ := mem_filter.mp h
  exact survives (hp _ hf) (mem_Ioc.mp hd).1 hm (ha d hd p hf)

theorem missed_budget {F : Finset ℕ} (hm : (↑F : Set ℕ) ⊆ MissingPrimes)
    (D : ℕ) (s : ℕ → ℕ) : budget D F ≤ cost D s :=
  budget_le D s (fun _ hp => (hm hp).1) (fun _ _ _ hp ⟨i,_,he⟩ => (hm hp).2 i he)

/-- A single sufficiently late stage works at every length up to D,
assuming MC. -/
theorem cost_zero_of_mullin (h : MullinConjecture) (D : ℕ) :
    ∀ᶠ n in Filter.atTop, cost D (fun _ => n) = 0 := by
  filter_upwards [(mullin_iff_head_tendsto.mp h).eventually
    (Filter.eventually_gt_atTop (2^D))] with n hn
  apply sum_eq_zero
  intro d hd
  obtain ⟨hd,hD⟩ := mem_Ioc.mp hd
  rw [card_eq_zero,eq_empty_iff_forall_notMem]
  intro p hmem
  have hp := Nat.mem_primeFactors.mp (mem_filter.mp hmem).1
  have hlt : p < head n := lt_of_le_of_lt ((Nat.le_of_dvd (mersenne_pos hd) hp.2.1).trans
    ((Nat.sub_le _ _).trans (Nat.pow_le_pow_right (by decide : 0 < 2) hD))) hn
  exact not_in_bag hd hmem (inBag_mono (inBag_of_prime_lt_head hp.1 hlt))

/-- An upper bound along a subsequence. Each length may use a
different finite prefix of adjacent stages. -/
def MeanBound (C : ℝ) : Prop :=
  ∀ D₀ : ℕ, ∃ D ≥ D₀, ∃ s : ℕ → ℕ, (cost D s : ℝ) ≤ C*D

noncomputable def shiftedWeight (F : Finset ℕ) : ℝ := ∑ p ∈ F, 1/((p-1 : ℕ) : ℝ)

theorem mean_bound {C : ℝ} (h : MeanBound C) {F : Finset ℕ}
    (hm : (↑F : Set ℕ) ⊆ MissingPrimes) : shiftedWeight F ≤ C := by
  by_contra! hgt
  obtain ⟨D₀,h₀⟩ := exists_nat_gt ((F.card:ℝ)/(shiftedWeight F-C))
  obtain ⟨D,hD,s,hs⟩ := h D₀
  have hr := (div_lt_iff₀ (sub_pos.mpr hgt)).mp (h₀.trans_le (Nat.cast_le.mpr hD))
  have hb : (budget D F : ℝ) ≤ C*D := (Nat.cast_le.mpr (missed_budget hm D s)).trans hs
  have hw : D * shiftedWeight F ≤ (budget D F : ℝ) + F.card := by
    have he : (F.card : ℝ) = ∑ _p ∈ F, (1:ℝ) := by simp
    rw [shiftedWeight,mul_sum,budget,Nat.cast_sum,he,← sum_add_distrib]
    apply sum_le_sum
    intro p hp
    have hpos : 0 < p-1 := by have := (hm hp).1.two_le; omega
    rw [← mul_div_assoc,mul_one,div_le_iff₀ (by exact_mod_cast hpos : 0 < ((p-1:ℕ):ℝ)),mul_comm]
    exact_mod_cast (Nat.lt_mul_div_succ D hpos).le
  linarith only [hr,hw,hb]

theorem weakMullin_of_meanBound {C : ℝ} (h : MeanBound C) : WeakMullin := by
  apply WindowModuli.weakMullin_of_weight_bound (C := C)
  intro F hm
  apply le_trans _ (mean_bound h hm)
  apply sum_le_sum
  intro p hp
  have hh : 0 < p-1 := by have := (hm hp).1.two_le; omega
  exact one_div_le_one_div_of_le (by exact_mod_cast hh) (Nat.cast_le.mpr (Nat.sub_le _ _))

theorem mullin_iff_mean : MullinConjecture ↔ ∀ C : ℝ, 0 < C → MeanBound C := by
  constructor
  · intro hm C hC D₀
    obtain ⟨n,hn⟩ := (cost_zero_of_mullin hm D₀).exists
    exact ⟨D₀,le_rfl,fun _ => n,by rw [hn,Nat.cast_zero]; positivity⟩
  intro h q hq
  have hp := (isPrime_iff_natPrime _).mp hq
  by_contra! hmiss
  have hf : (↑({q} : Finset ℕ) : Set ℕ) ⊆ MissingPrimes := by
    simpa using (show q ∈ MissingPrimes from ⟨hp,hmiss⟩)
  have hc : 0 < 1 / ((q-1:ℕ):ℝ) := by
    have : 0 < q-1 := by have := hp.two_le; omega
    positivity
  have hu := mean_bound (h _ (half_pos hc)) hf
  rw [shiftedWeight,sum_singleton] at hu
  linarith only [hc,hu]

/-- Count all possible contributions from primes with p-1 ≤ D. -/
def benchmark (D : ℕ) := budget D ((range (D+2)).filter Nat.Prime)

open scoped Classical

/-- A finite saving against the benchmark gives a lower bound for the
reciprocal sum of selected primes. The inequality includes the seed 2. -/
theorem saving_le (D : ℕ) (s : ℕ → ℕ) :
    (benchmark D : ℝ) ≤ cost D s + 2*D *
      ∑ p ∈ range (D+2), Set.indicator (Set.range seq) (fun n : ℕ => 1/(n:ℝ)) p := by
  let F := (range (D+2)).filter Nat.Prime
  let H := F.filter fun p => p ∈ Set.range seq
  let M := F.filter fun p => p ∉ Set.range seq
  have hum : (↑M : Set ℕ) ⊆ MissingPrimes := by
    intro p hp
    obtain ⟨hp,ha⟩ := mem_filter.mp hp
    exact CoverageLadder.mem_missingPrimes_iff.mpr ⟨(mem_filter.mp hp).2,ha⟩
  have he : benchmark D = budget D M + budget D H := by
    rw [add_comm]
    exact (sum_filter_add_sum_filter_not F (fun p => p ∈ Set.range seq)
      (fun p => D/(p-1))).symm
  rw [he,Nat.cast_add]
  apply add_le_add (Nat.cast_le.mpr (missed_budget hum D s))
  have hs : (budget D H : ℝ) ≤ 2*D * ∑ p ∈ H, 1/(p:ℝ) := by
    rw [budget,Nat.cast_sum,mul_sum]
    apply sum_le_sum
    intro p hp
    have hu := (mem_filter.mp (mem_filter.mp hp).1).2.two_le
    have ht : 0 < ((p-1:ℕ):ℝ) := by exact_mod_cast (show 0 < p-1 by omega)
    have hv : (p:ℝ) ≤ 2*((p-1:ℕ):ℝ) := by exact_mod_cast (show p ≤ 2*(p-1) by omega)
    have hp' : 0 < (p:ℝ) := by exact_mod_cast (show 0 < p by omega)
    apply (Nat.cast_div_le (m := D) (n := p-1)).trans
    rw [mul_one_div,div_le_div_iff₀ ht hp']
    linarith only [mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg (α := ℝ) D)]
  apply hs.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have he' : ∑ p ∈ H, 1/(p:ℝ) = ∑ p ∈ F,
      Set.indicator (Set.range seq) (fun n : ℕ => 1/(n:ℝ)) p := by
    simp [H,sum_filter,Set.indicator]
  rw [he']
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    (fun p _ _ => Set.indicator_apply_nonneg fun _ => by positivity)

/-- Even unbounded savings per length would imply reciprocal divergence.
The cost itself is allowed to grow faster than linearly. -/
def UnboundedSaving : Prop :=
  ∀ C : ℝ, ∃ D : ℕ, ∃ s : ℕ → ℕ, (cost D s : ℝ) + C*D < benchmark D

theorem rd_of_saving (h : UnboundedSaving) : ReciprocalDivergence := by
  intro hsum
  let f := Set.indicator (Set.range seq) (fun n : ℕ => 1/(n:ℝ))
  have hf : Summable f := CoverageLadder.summable_indicator_appeared hsum
  obtain ⟨D,s,hs⟩ := h (2 * ∑' p, f p)
  have hh := hf.sum_le_tsum (range (D+2)) (fun p _ =>
    Set.indicator_apply_nonneg fun _ => by positivity)
  have hb := saving_le D s
  change (benchmark D : ℝ) ≤ cost D s + 2*D * ∑ p ∈ range (D+2), f p at hb
  linarith only [hs,hb,mul_le_mul_of_nonneg_left hh (show 0 ≤ (2:ℝ)*D by positivity)]

theorem branching_of_saving (h : UnboundedSaving) :
    ∀ B, ∃ n ≥ B, (prod n + 1).primeFactors.Nontrivial :=
  PowerPredecessor.branching_iff.mp
    (CompositeFloor.infinitelyManyComposite_of_reciprocalDivergence (rd_of_saving h))

end GeometricDivisors
