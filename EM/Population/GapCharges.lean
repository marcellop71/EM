import EM.Population.Uncovered
import EM.Population.ShortReturns

/-!
# Reciprocal gaps between consecutive factors of a greedy candidate

An occurrence of p earns w units if there is no smaller prime divisor
above p/(1+w). The same prime can earn units at many different times.
At a loss, w/p is paid by a gap between reciprocals inside the candidate.
The gaps telescope to at most the reciprocal of the selected prime, and
that prime is never selected again.
-/

open Filter hiding seq
open Mullin EuclidClasses Finset PredecessorSieve
open scoped Classical Topology

noncomputable section
namespace GapCharges

variable {i p t X : ℕ} {F : Finset ℕ} {a : ℝ}

/-- No restriction on larger divisors or on multiplicities. -/
def isolated (i p : ℕ) (w : ℝ) : Prop :=
  p ∣ prod i+1 ∧ 0 ≤ w ∧
  ∀ t : ℕ, t.Prime → t ∣ prod i+1 → t < p → (1+w) * t ≤ (p:ℝ)

/-- The finite set I prevents counting an occurrence more than once. -/
def earns (p : ℕ) (a : ℝ) : Prop :=
  ∃ (I : Finset ℕ) (w : ℕ → ℝ), (∀ i ∈ I, isolated i p (w i)) ∧ a ≤ ∑ i ∈ I, w i

private theorem least {p i : ℕ} (hp : p.Prime) (hd : p ∣ prod i+1) :
    seq (i+1) ≤ p :=
  guardian_min_candidate_factor (Nat.mem_primeFactors.mpr ⟨hp,hd,by omega⟩)

theorem one (h : isolated i p a) : earns p a := by
  exact ⟨{i},fun _ => a,fun _ hi => (mem_singleton.mp hi).symm ▸ h,by simp⟩

theorem winner (i : ℕ) {a : ℝ} (ha : 0 ≤ a) : earns (seq (i+1)) a := by
  refine one (i := i) ⟨QuadraticStep.seq_succ_dvd_euclid i,ha,?_⟩
  intro t ht hd hl
  exact (hl.not_ge (least ht hd)).elim

private theorem payment (h : isolated i p a) (ht : t.Prime) (hd : t ∣ prod i+1)
    (hlt : t < p) : a / p ≤ 1 / (t:ℝ) - 1 / (p:ℝ) := by
  have ht' : (0:ℝ) < t := by exact_mod_cast ht.pos
  have hp' : (0:ℝ) < p := by exact_mod_cast ht.pos.trans hlt
  have hh := h.2.2 t ht hd hlt
  field_simp
  linarith

/-- The selected prime and each recorded loss contribute consecutive
endpoints to a telescoping inequality. Unrecorded factors can be skipped. -/
private theorem telescope (i : ℕ) (F : Finset ℕ) (w : ℕ → ℝ)
    (hf : ∀ p ∈ F, p.Prime ∧ seq (i+1) < p ∧ isolated i p (w p)) :
    ∃ t, (t = seq (i+1) ∨ t ∈ F) ∧
      ∑ p ∈ F, w p / p ≤ 1 / (seq (i+1):ℝ) - 1 / (t:ℝ) := by
  induction F using Finset.induction_on_max with
  | empty => exact ⟨_,Or.inl rfl,by simp⟩
  | insert p F hlt ih =>
    have hf' := fun t (ht : t ∈ F) => hf t (mem_insert_of_mem ht)
    obtain ⟨t,ht,hh⟩ := ih hf'
    obtain ⟨_,hp,hi⟩ := hf p (mem_insert_self _ _)
    have hne : p ∉ F := fun h => (hlt p h).false
    have hc : w p / p ≤ 1 / (t:ℝ) - 1 / (p:ℝ) := by
      rcases ht with rfl|ht
      · exact payment hi (seq_nat_prime _) (QuadraticStep.seq_succ_dvd_euclid i) hp
      exact payment hi (hf' t ht).1 (hf' t ht).2.2.1 (hlt t ht)
    refine ⟨p,Or.inr (mem_insert_self _ _),?_⟩
    rw [sum_insert hne]
    linarith

def choice (i : ℕ) := seq (i+1)

/-- This bounds all losses at one stage, irrespective of how many
prime factors the candidate has. -/
theorem stage (i : ℕ) (F : Finset ℕ) (w : ℕ → ℝ)
    (hf : ∀ p ∈ F, p.Prime ∧ choice i < p ∧ isolated i p (w p)) :
    ∑ p ∈ F, w p / p ≤ 1 / (choice i:ℝ) := by
  obtain ⟨t,_,ht⟩ := telescope i F w hf
  exact ht.trans (sub_le_self _ (by positivity))

/-- Charge any finite family of losses to a set of distinct selected
primes, all strictly smaller than one of the recorded losses.
The discount f can be any nonnegative decreasing function. -/
theorem transfer (F : Finset ℕ) (a f : ℕ → ℝ) (hf : ∀ p, 0 ≤ f p)
    (hm : Antitone f) (h : ∀ p ∈ F, p ∈ MissingPrimes ∧ earns p (a p)) :
    ∃ Q : Finset ℕ, (∀ q ∈ Q, q ∈ Set.range seq ∧ ∃ p ∈ F, q < p) ∧
      ∑ p ∈ F, f p * a p / p ≤ ∑ q ∈ Q, f q / q := by
  choose! I w hh using fun p hp => (h p hp).2
  let S := F.biUnion I
  refine ⟨S.image choice,?_,?_⟩
  · intro q hq
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hq
    obtain ⟨p,hp,hi⟩ := mem_biUnion.mp hi
    have hu := (h p hp).1
    exact ⟨⟨_,rfl⟩,p,hp,lt_of_le_of_ne (least hu.1 ((hh p hp).1 i hi).1) (hu.2 _)⟩
  rw [sum_image (by
    intro i _ j _ he
    exact Nat.succ.inj (seq_injective _ _ he))]
  calc
    _ ≤ ∑ p ∈ F, ∑ i ∈ S, if i ∈ I p then f p * w p i / p else 0 := by
      apply sum_le_sum
      intro p hp
      rw [← sum_filter,show S.filter (· ∈ I p) = I p by
        ext i
        exact mem_filter.trans (and_iff_right_of_imp fun hi => mem_biUnion.mpr ⟨p,hp,hi⟩),
        ← sum_div,← mul_sum]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hh p hp).2 (hf p))
        (Nat.cast_nonneg _)
    _ ≤ _ := by
      rw [sum_comm]
      apply sum_le_sum
      intro i _
      let G := F.filter fun p => i ∈ I p
      have hg (p : ℕ) (hp : p ∈ G) :
          p.Prime ∧ choice i < p ∧ isolated i p (w p i) := by
        obtain ⟨hp,hi⟩ := mem_filter.mp hp
        have hu := (h p hp).1
        have ha := (hh p hp).1 i hi
        exact ⟨hu.1,lt_of_le_of_ne (least hu.1 ha.1) (hu.2 _),ha⟩
      rw [← sum_filter]
      refine le_trans (b := f (choice i) * ∑ p ∈ G, w p i / p) ?_ ?_
      · rw [mul_sum]
        apply sum_le_sum
        intro p hp
        have ha := hg p hp
        rw [← mul_div_assoc]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hm ha.2.1.le)
          ha.2.2.2.1) (Nat.cast_nonneg _)
      simpa only [← mul_div_assoc,mul_one] using mul_le_mul_of_nonneg_left
        (stage i G (fun p => w p i) hg) (hf _)

/-- The extra 1 regularizes the empty sum. -/
def budget (p : ℕ) := 1 + ∑ q ∈ (Icc 2 p).filter Nat.Prime, (1:ℝ)/q

def discount (p : ℕ) := 1 / (budget p)^2

theorem budget_pos (p : ℕ) : 0 < budget p := by
  unfold budget
  positivity

theorem discount_anti : Antitone discount := by
  intro p q hpq
  have hh : budget p ≤ budget q := by
    apply add_le_add le_rfl
    apply sum_le_sum_of_subset_of_nonneg
    · exact filter_subset_filter _ (Icc_subset_Icc le_rfl hpq)
    intros
    positivity
  exact one_div_le_one_div_of_le (pow_pos (budget_pos _) 2)
    (pow_le_pow_left₀ (budget_pos _).le hh 2)

private theorem step {x y : ℝ} (hx : 0 < x) (hy : 0 ≤ y) :
    1 / (x+y)^2 * y ≤ 1/x - 1/(x+y) := by
  field_simp
  nlinarith

/-- A second telescoping sum, this time over the numerical order
of the selected primes. No prime number theorem is needed. -/
theorem discounted (Q : Finset ℕ) (hq : ∀ q ∈ Q, Nat.Prime q) :
    ∑ q ∈ Q, discount q / q ≤ 1 - 1 / (1 + ∑ q ∈ Q, (1:ℝ)/q) := by
  induction Q using Finset.induction_on_max with
  | empty => simp
  | insert p Q hlt ih =>
    have hn : p ∉ Q := fun h => (hlt p h).false
    have hh := fun q (h : q ∈ Q) => hq q (mem_insert_of_mem h)
    let x := 1 + ∑ q ∈ Q, (1:ℝ)/q
    have hx : 0 < x := by unfold x; positivity
    have hb : x + 1/(p:ℝ) ≤ budget p := by
      unfold x budget
      rw [add_assoc,add_comm (∑ q ∈ Q, (1:ℝ)/q),← sum_insert (f := fun q : ℕ => (1:ℝ)/q) hn]
      apply add_le_add le_rfl
      apply sum_le_sum_of_subset_of_nonneg
      · intro q hq'
        refine mem_filter.mpr ⟨mem_Icc.mpr ⟨(hq q hq').two_le,?_⟩,hq q hq'⟩
        rcases mem_insert.mp hq' with rfl|h
        · exact le_rfl
        exact (hlt q h).le
      intros
      positivity
    have hh' : discount p / p ≤ 1/x - 1/(x+1/(p:ℝ)) := by
      refine le_trans ?_ (step hx (by positivity : 0 ≤ 1/(p:ℝ)))
      rw [← mul_div_assoc,mul_one]
      exact div_le_div_of_nonneg_right (one_div_le_one_div_of_le (by positivity)
        (pow_le_pow_left₀ (by positivity) hb 2)) (Nat.cast_nonneg _)
    rw [sum_insert hn,sum_insert hn,add_comm (1/(p:ℝ)),← add_assoc]
    exact (add_le_add hh' (ih hh)).trans (by unfold x; linarith)

/-- A collection of occurrences with enough total isolation.
Both this predicate and the budget can be tested using only finite
candidate factorizations and primes up to p. -/
def good (p : ℕ) := earns p ((budget p)^2)

theorem loss_bound (F : Finset ℕ) (hf : ∀ p ∈ F, p ∈ MissingPrimes ∧ good p) :
    ∑ p ∈ F, (1:ℝ)/p ≤ 1 := by
  obtain ⟨Q,hq,ht⟩ := transfer F (fun p => (budget p)^2) discount
    (by intro p; unfold discount; positivity) discount_anti hf
  have hp (q : ℕ) (h : q ∈ Q) : q.Prime := by
    obtain ⟨i,rfl⟩ := (hq q h).1
    exact seq_nat_prime i
  calc
    _ = ∑ p ∈ F, discount p * (budget p)^2 / p := by
      apply sum_congr rfl
      intro p _
      rw [discount,div_mul_cancel₀ _ (pow_pos (budget_pos p) 2).ne']
    _ ≤ _ := ht.trans ((discounted Q hp).trans (sub_le_self _ (by positivity)))

theorem summable_losses :
    Summable fun p => if p ∈ MissingPrimes ∧ good p then (1:ℝ)/p else 0 := by
  apply summable_of_sum_le (c := 1)
  · intro p
    simp only [Pi.zero_apply]
    split <;> positivity
  intro F
  rw [← sum_filter]
  exact loss_bound _ fun _ h => (mem_filter.mp h).2

def unresolved (p : ℕ) := p.Prime ∧ p ≠ 2 ∧ ¬good p

theorem unresolved_missed {p : ℕ} (h : unresolved p) : p ∈ MissingPrimes := by
  refine ⟨h.1,?_⟩
  rintro (_|i) rfl
  · exact h.2.1 seq_zero
  exact h.2.2 (winner i (sq_nonneg _))

/-- The remaining sum involves no condition that a chosen prime
equals p. The total weight of false positives is at most one. -/
theorem weak_iff : WeakMullin ↔
    Summable (fun p => if unresolved p then (1:ℝ)/p else 0) := by
  constructor
  · intro hw
    refine Summable.of_nonneg_of_le ?_ ?_ hw
    · intro p; split <;> positivity
    intro p
    rw [Set.indicator_apply]
    by_cases h : unresolved p
    · rw [ite_eq_left h,ite_eq_left (unresolved_missed h)]
    rw [ite_eq_right h]
    split <;> positivity
  intro h
  refine (h.add summable_losses).congr ?_
  intro p
  rw [Set.indicator_apply]
  by_cases hm : p ∈ MissingPrimes
  · have hn : p ≠ 2 := fun he => hm.2 0 (seq_zero.trans he.symm)
    simp only [unresolved,hm.1,hm,true_and,ite_true]
    by_cases hg : good p <;> simp [hg,hn]
  have hu : ¬unresolved p := fun h => hm (unresolved_missed h)
  simp [hu,hm]

/-- A single hit with no competitor in (p/2,p).
Smaller factors up to p/2 are allowed. -/
def separated (p : ℕ) := p.Prime ∧ ∃ i, isolated i p 1

def picked (p : ℕ) := p ∈ Set.range seq

/-- At every cutoff, isolated losses cost no more than the weight
of the primes actually selected below the same cutoff. -/
theorem separated_bound (F : Finset ℕ) (h : ∀ p ∈ F, separated p) :
    ∃ Q : Finset ℕ, (∀ q ∈ Q, picked q ∧ ∃ p ∈ F, q ≤ p) ∧
      ∑ p ∈ F, (1:ℝ)/p ≤ 2 * ∑ q ∈ Q, (1:ℝ)/q := by
  let G := F.filter fun p => ¬picked p
  let H := F.filter picked
  obtain ⟨Q,hq,ht⟩ := transfer G (fun _ => 1) (fun _ => 1)
    (fun _ => zero_le_one) (fun _ _ _ => le_rfl) (by
      intro p hp
      obtain ⟨hp,hn⟩ := mem_filter.mp hp
      obtain ⟨hp',i,hi⟩ := h p hp
      exact ⟨⟨hp',fun k he => hn ⟨k,he⟩⟩,one hi⟩)
  simp only [one_mul] at ht
  refine ⟨Q ∪ H,?_,?_⟩
  · intro q hh
    rcases mem_union.mp hh with hq'|hh'
    · obtain ⟨ha,p,hp,hb⟩ := hq q hq'
      exact ⟨ha,p,(mem_filter.mp hp).1,hb.le⟩
    exact ⟨(mem_filter.mp hh').2,q,(mem_filter.mp hh').1,le_rfl⟩
  have he : (∑ p ∈ F, (1:ℝ)/p) = (∑ p ∈ H, (1:ℝ)/p) + ∑ p ∈ G, (1:ℝ)/p :=
    (sum_filter_add_sum_filter_not F picked _).symm
  rw [he,two_mul]
  exact add_le_add (sum_le_sum_of_subset_of_nonneg subset_union_right (by intros; positivity))
    (ht.trans (sum_le_sum_of_subset_of_nonneg subset_union_left (by intros; positivity)))

theorem mass_bound :
    ∀ᶠ x in atTop, mass separated x ≤ 2 * mass picked x := by
  have hl := Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  filter_upwards [hl.eventually (eventually_gt_atTop 0)] with x hx
  let S := (Icc 2 ⌊x⌋₊).filter Nat.Prime
  obtain ⟨Q,hq,hh⟩ := separated_bound (S.filter separated) (fun _ hp => (mem_filter.mp hp).2)
  simp only [mass,← mul_div_assoc,← sum_filter]
  apply div_le_div_of_nonneg_right _ hx.le
  refine hh.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  apply sum_le_sum_of_subset_of_nonneg _ (by intros; positivity)
  intro q hq'
  obtain ⟨hp,p,hp',hle⟩ := hq q hq'
  have hu := (mem_Icc.mp (mem_filter.mp (mem_filter.mp hp').1).1).2
  obtain ⟨i,rfl⟩ := hp
  have hi := seq_nat_prime i
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hi.two_le,hle.trans hu⟩,hi⟩,⟨i,rfl⟩⟩

private theorem picked_sum (hh : Summable (fun k : ℕ => (1:ℝ)/seq k)) :
    Summable (fun p => if picked p then (1:ℝ)/p else 0) := by
  have hi : Function.Injective seq := fun _ _ h => seq_injective _ _ h
  refine (hi.summable_iff ?_).mp ?_
  · intro p hp
    exact ite_eq_right hp
  exact hh.congr (by intro k; simp [picked])

theorem divergence_iff : ReciprocalDivergence ↔
    ¬Summable (fun p => if separated p then (1:ℝ)/p else 0) := by
  constructor
  · intro hd hs
    have hi : Function.Injective (fun i => seq (i+1)) :=
      fun _ _ h => Nat.succ.inj (seq_injective _ _ h)
    apply hd
    rw [← summable_nat_add_iff 1]
    refine (hs.comp_injective hi).congr ?_
    intro i
    have he : separated (seq (i+1)) :=
      ⟨seq_nat_prime _,i,QuadraticStep.seq_succ_dvd_euclid _,zero_le_one,
        fun _ ht hd hl => (hl.not_ge (least ht hd)).elim⟩
    simp only [Function.comp_apply,ite_eq_left he]
  intro hn hs
  have h := picked_sum hs
  apply hn
  apply summable_of_sum_le (c := 2 * ∑' p, if picked p then (1:ℝ)/p else 0)
  · intro p
    simp only [Pi.zero_apply]
    split <;> positivity
  intro F
  rw [← sum_filter]
  obtain ⟨Q,hq,hh⟩ := separated_bound (F.filter separated) (fun _ hp => (mem_filter.mp hp).2)
  have he : (∑ q ∈ Q, (1:ℝ)/q) = ∑ q ∈ Q, if picked q then (1:ℝ)/q else 0 :=
    sum_congr rfl fun q h => (ite_eq_left (hq q h).1).symm
  rw [he] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left (h.sum_le_tsum Q
    (by intro i _; split <;> positivity)) (by norm_num))

/-- Every unresolved prime must have a nearby smaller competitor
at each hit, even at its first hit. -/
theorem competition (hu : unresolved p) (hi : p ∣ prod i+1) :
    ∃ t : ℕ, t.Prime ∧ t ∣ prod i+1 ∧ t < p ∧ (p:ℝ) < (1+(budget p)^2)*t := by
  by_contra! h
  exact hu.2.2 (one (i := i) ⟨hi,sq_nonneg _,h⟩)

/-- At an unresolved prime only a limited number of hits can be
isolated from the next smaller factor by a prescribed ratio. -/
theorem few (hu : unresolved p) (I : Finset ℕ) (h : ∀ i ∈ I, isolated i p a) :
    (I.card:ℝ) * a < (budget p)^2 := by
  by_contra! hh
  exact hu.2.2 ⟨I,fun _ => a,h,by simpa using hh⟩

/-- Only the factorization of candidates is tested. For each odd
r dividing p-1, arbitrary finite collections of hits may be used. -/
def sample (B Y p : ℕ) : Prop :=
  p ≡ 1 [MOD 2] ∧ ((p-1).primeFactors.filter (fun r => r ≤ Y ∧ unresolved r)).card ≤ B

def Frequent (B : ℕ) (δ : ℝ) :=
  ∀ Y : ℕ, ∃ᶠ x in atTop, δ ≤ mass (sample B Y) x

theorem frequent_of_selected {B : ℕ} {δ : ℝ} (h : Uncovered.Frequent B δ) :
    Frequent B δ := by
  intro Y
  have hl := Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  apply ((h Y).and_eventually (hl.eventually (eventually_gt_atTop 0))).mono
  rintro x ⟨⟨N,hN⟩,hx⟩
  refine hN.trans ?_
  apply div_le_div_of_nonneg_right _ hx.le
  apply sum_le_sum
  intro p _
  by_cases ha : Uncovered.sample B Y N p
  · have hs : sample B Y p := by
      refine ⟨ha.1,(card_le_card ?_).trans ha.2⟩
      intro r hr
      obtain ⟨hr,hy,hu⟩ := mem_filter.mp hr
      exact mem_filter.mpr ⟨hr,hy,missing_not_dvd_prod (unresolved_missed hu) N⟩
    rw [ite_eq_left ha,ite_eq_left hs]
  rw [ite_eq_right ha]
  split <;> positivity

theorem residual_bound {B : ℕ} {δ : ℝ} (hd : 0 < δ) (h : Frequent B δ)
    (hf : ∀ r ∈ F, unresolved r) :
    FirstSight.weight F ≤ -2 * Real.log ((1/2:ℝ)^B * δ) := by
  let Y := F.sup id
  refine Uncovered.bound_of_sample hd (F := F)
    (fun r hr => unresolved_missed (hf r hr)) ((h Y).mono ?_)
  intro x hx
  refine ⟨sample B Y,hx,?_⟩
  intro p hp hs
  refine ⟨hs.1,(card_le_card ?_).trans hs.2⟩
  intro r hr
  obtain ⟨hr,ha⟩ := mem_filter.mp hr
  have hd' := (Nat.modEq_iff_dvd' hp.pos).mp ha.symm
  exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨(hf r hr).1,hd',
    by have := hp.one_lt; omega⟩,le_sup (f := id) hr,hf r hr⟩

/-- The extra constant 1 pays for *all* permanent misses that
succeeded in the isolation test. -/
theorem missing_bound {B : ℕ} {δ : ℝ} (hd : 0 < δ) (h : Frequent B δ)
    (hf : (F : Set ℕ) ⊆ MissingPrimes) :
    FirstSight.weight F ≤ 1 - 2 * Real.log ((1/2:ℝ)^B * δ) := by
  have ha := loss_bound (F.filter good) (by
    intro p hp
    obtain ⟨hp,hp'⟩ := mem_filter.mp hp
    exact ⟨hf hp,hp'⟩)
  have hb := residual_bound (F := F.filter fun p => ¬good p) hd h (by
    intro p hp
    obtain ⟨hp,hp'⟩ := mem_filter.mp hp
    exact ⟨(hf hp).1,fun he => (hf hp).2 0 (seq_zero.trans he.symm),hp'⟩)
  unfold FirstSight.weight at *
  rw [← sum_filter_add_sum_filter_not F good]
  linarith

theorem weak_iff_samples : WeakMullin ↔ ∃ B δ, 0 < δ ∧ Frequent B δ := by
  constructor
  · intro h
    obtain ⟨B,δ,hd,hh⟩ := Uncovered.weak_iff.mp h
    exact ⟨B,δ,hd,frequent_of_selected hh⟩
  rintro ⟨B,δ,hd,h⟩
  apply weak_iff.mpr
  apply summable_of_sum_le (c := -2 * Real.log ((1/2:ℝ)^B * δ))
  · intro p
    simp only [Pi.zero_apply]
    split <;> positivity
  intro F
  rw [← sum_filter]
  exact residual_bound hd h (fun _ hr => (mem_filter.mp hr).2)


/-- The factor budget is asymptotic to log log p. -/
theorem budget_limit :
    Tendsto (fun p : ℕ => budget p / Real.log (Real.log p)) atTop (𝓝 1) := by
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  have hl := Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp ht)
  have hh := (tendsto_const_nhds (x := (1:ℝ)) (f := atTop (α := ℕ))).div_atTop hl
  have hs := hh.add (ShiftedPrimes.all_primes.comp ht)
  rw [zero_add] at hs
  refine hs.congr fun p => ?_
  simp only [Function.comp_apply,mass,Nat.modEq_one,ite_true,Nat.floor_natCast,budget,add_div]

/-- Joint obstruction on the actual orbit. Every finite collection
of hits has bounded total isolation and obeys the short-return bound. -/
def crowded (p : ℕ) : Prop :=
  p.Prime ∧ p ≠ 2 ∧
  (∀ (I : Finset ℕ) (w : ℕ → ℝ), (∀ i ∈ I, isolated i p (w i)) →
    ∑ i ∈ I, w i < (budget p)^2) ∧
  ∀ (u v : ℕ) (S : Finset ℕ), S ⊆ Icc u v → (∀ i ∈ S, p ∣ prod i+1) →
    (S.card-1)^3 ≤ 72*(Nat.log 16 p + 1)^2 * (Nat.log 2 (WindowEscape.segment u v))^2

theorem weak_iff_crowded : WeakMullin ↔
    Summable (fun p => if crowded p then (1:ℝ)/p else 0) := by
  rw [weak_iff]
  constructor
  · intro h
    apply Summable.of_nonneg_of_le _ _ h
    · intro p; split <;> positivity
    intro p
    by_cases hc : crowded p
    · have hu : unresolved p := by
        refine ⟨hc.1,hc.2.1,?_⟩
        rintro ⟨I,w,hw,hh⟩
        exact (hc.2.2.1 I w hw).not_ge hh
      rw [ite_eq_left hc,ite_eq_left hu]
    rw [ite_eq_right hc]
    split <;> positivity
  intro h
  apply Summable.of_nonneg_of_le _ _ (h.add ShortReturns.summable)
  · intro p; split <;> positivity
  intro p
  by_cases hu : unresolved p
  · rw [ite_eq_left hu]
    by_cases he : ShortReturns.exceptional p
    · rw [ite_eq_left he]
      exact le_add_of_nonneg_left (by split <;> positivity)
    have hc : crowded p := by
      refine ⟨hu.1,hu.2.1,?_,fun _ _ _ => ShortReturns.cubic hu.1 he⟩
      intro I w hi
      exact lt_of_not_ge fun h => hu.2.2 ⟨I,w,hi,h⟩
    rw [ite_eq_left hc]
    exact le_add_of_nonneg_right (by split <;> positivity)
  rw [ite_eq_right hu]
  exact add_nonneg (by split <;> positivity) (by split <;> positivity)

end GapCharges
