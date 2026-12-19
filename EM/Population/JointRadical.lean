import EM.Population.HeadDynamics
import Mathlib.Algebra.MvPolynomial.SchwartzZippel

/-!
# Joint radical estimates for Euclid numbers

Apply a joint radical inequality on the marked lines at the points
`-P_i`. The inputs `P_i` all divide the last running product. The output
counts each prime once even if it divides several Euclid numbers.
The external input below is checked separately in the PF1 environment.
-/

open Finset MvPolynomial Mullin

namespace EuclidRadical

/-- Rational integer specialization of the joint radical bound.
The integer R need only contain the primes of the marked values. -/
def JointBound : Prop :=
  ∀ (k : ℕ) (η : ℝ), 0 < η →
    ∃ (F : MvPolynomial (Fin k) ℚ) (C : ℝ), F ≠ 0 ∧
    ∀ x : Fin k → ℕ, (∀ i, 0 < x i) → eval (fun i => -(x i : ℚ)) F ≠ 0 →
    ∀ R : ℕ, 0 < R → (∀ i p, Nat.Prime p → p ∣ x i * (x i + 1) → p ∣ R) →
      (1 - η) * (∑ i, Real.log (x i)) ≤ Real.log R + C

/-- The exceptional equation cannot contain a whole grid of side longer
than its total degree. Repetitions in a tuple are allowed here. -/
theorem off_grid {k : ℕ} {F : MvPolynomial (Fin k) ℚ} (hF : F ≠ 0)
    (S : Finset ℚ) (hS : F.totalDegree < S.card) :
    ∃ z : Fin k → ℚ, (∀ i, z i ∈ S) ∧ eval z F ≠ 0 := by
  by_contra! h
  have he : {z ∈ Fintype.piFinset (fun _ : Fin k => S) | eval z F = 0} =
      Fintype.piFinset (fun _ : Fin k => S) :=
    filter_true_of_mem fun z hz => h z (Fintype.mem_piFinset.mp hz)
  have hs := schwartz_zippel_totalDegree hF S
  have hp : (0 : ℚ≥0) < S.card := by exact_mod_cast (Nat.zero_le _).trans_lt hS
  rw [he, Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin,
    Nat.cast_pow, div_self (pow_ne_zero _ hp.ne')] at hs
  exact hs.not_gt ((div_lt_one hp).mpr (by exact_mod_cast hS))

/-- Product of the distinct primes of m that do not divide M. -/
def outside (M m : ℕ) : ℕ := ∏ p ∈ m.primeFactors.filter (fun p => ¬ p ∣ M), p

/-- Only simple primes, still excluding all primes of M. -/
def simple (M m : ℕ) : ℕ :=
  ∏ p ∈ m.primeFactors.filter (fun p => ¬ p ∣ M ∧ ¬ p^2 ∣ m), p

theorem outside_pos (M m : ℕ) : 0 < outside M m :=
  prod_pos fun _ hp => (Nat.mem_primeFactors.mp (mem_filter.mp hp).1).1.pos

theorem simple_pos (M m : ℕ) : 0 < simple M m :=
  prod_pos fun _ hp => (Nat.mem_primeFactors.mp (mem_filter.mp hp).1).1.pos

theorem cover {p M m : ℕ} (hm : 0 < m) (hp : p.Prime) (hd : p ∣ m) :
    p ∣ M ∨ p ∣ outside M m := by
  by_cases h : p ∣ M
  · exact Or.inl h
  exact Or.inr (dvd_prod_of_mem id (mem_filter.mpr
    ⟨Nat.mem_primeFactors.mpr ⟨hp,hd,hm.ne'⟩,h⟩))

/-- The extra copy needed to square the radical comes only from simple primes. -/
theorem square_outside (M m : ℕ) (hm : 0 < m) :
    outside M m ^ 2 ≤ m * simple M m := by
  unfold outside
  rw [← prod_pow]
  apply Nat.le_of_dvd (Nat.mul_pos hm (simple_pos _ _))
  refine prod_dvd_of_isRelPrime ?_ ?_
  · intro p hp q hq hne
    exact Nat.coprime_iff_isRelPrime.mp (((Nat.coprime_primes
      (Nat.mem_primeFactors.mp (mem_filter.mp hp).1).1
      (Nat.mem_primeFactors.mp (mem_filter.mp hq).1).1).mpr hne).pow 2 2)
  intro p hp
  obtain ⟨h,hM⟩ := mem_filter.mp hp
  by_cases hd : p^2 ∣ m
  · exact dvd_mul_of_dvd_left hd _
  rw [sq]
  exact mul_dvd_mul (Nat.mem_primeFactors.mp h).2.1
    (dvd_prod_of_mem id (mem_filter.mpr ⟨h,hM,hd⟩))

open Real

private theorem log_outside {δ : ℝ} {M x : ℕ} (hx : 0 < x)
    (hs : log (simple M (x+1)) ≤ (1-δ) * log x) :
    log (outside M (x+1)) ≤ (1-δ/2) * log x + log 2 := by
  have hp := simple_pos M (x+1)
  have ho := outside_pos M (x+1)
  have h : ((outside M (x+1) : ℝ) ^ 2) ≤ ((x+1 : ℕ) : ℝ) * simple M (x+1) := by
    exact_mod_cast square_outside M (x+1) (by omega)
  have hl := log_le_log (by positivity) h
  rw [log_pow, log_mul (by positivity) (by positivity), Nat.cast_ofNat] at hl
  have h2 : ((x+1 : ℕ) : ℝ) ≤ 2 * x := by exact_mod_cast (show x+1 ≤ 2*x by omega)
  have hl2 := log_le_log (by positivity) h2
  rw [log_mul (by norm_num) (by positivity)] at hl2
  linarith [log_nonneg (by norm_num : (1:ℝ) ≤ 2)]

private theorem log_cover {k M : ℕ} (hM : 0 < M) (x : Fin k → ℕ) :
    log ((M * ∏ i, outside M (x i+1) : ℕ) : ℝ) =
    log M + ∑ i, log (outside M (x i+1)) := by
  have hp : 0 < ∏ i, outside M (x i+1) := prod_pos fun _ _ => outside_pos _ _
  rw [Nat.cast_mul, log_mul (by positivity) (by positivity), Nat.cast_prod, log_prod]
  intro i _
  exact_mod_cast (outside_pos M (x i+1)).ne'

/-- For any M, only boundedly many of its large divisors x have x+1
with few simple factors outside M. Both constants A and δ are fixed,
while M and the set of divisors can vary. -/
theorem few_divisors (hj : JointBound) {A δ : ℝ} (hA : 0 < A) (hδ : 0 < δ) :
    ∃ B : ℕ, ∀ (M : ℕ), 0 < M → ∀ S : Finset ℕ,
      (∀ x ∈ S, 0 < x ∧ x ∣ M ∧ log M ≤ A * log x ∧
        log (simple M (x+1)) ≤ (1-δ) * log x) → S.card ≤ B := by
  obtain ⟨k,hk⟩ := exists_nat_gt (8*A/δ)
  obtain ⟨F,C,hF,h⟩ := hj k (δ/4) (by positivity)
  obtain ⟨L,hL⟩ := exists_nat_gt (exp (C + k * log 2))
  refine ⟨max F.totalDegree L, ?_⟩
  intro M hM S hS
  by_cases hsmall : M ≤ L
  · have hs : S ⊆ Icc 1 M := fun x hx => mem_Icc.mpr
      ⟨(hS x hx).1, Nat.le_of_dvd hM (hS x hx).2.1⟩
    have hc := card_le_card hs
    rw [Nat.card_Icc] at hc
    omega
  by_contra! hbig
  let T := S.image fun x : ℕ => -(x : ℚ)
  have ht : T.card = S.card :=
    card_image_of_injective _ (fun _ _ he => Nat.cast_injective (R := ℚ) (neg_injective he))
  obtain ⟨z,hz,hne⟩ := off_grid hF T (by omega)
  choose x hxs he using fun i => mem_image.mp (hz i)
  have hx (i : Fin k) := hS (x i) (hxs i)
  let R := M * ∏ i, outside M (x i+1)
  have hp : 0 < R := Nat.mul_pos hM (prod_pos fun _ _ => outside_pos _ _)
  have hcov (i : Fin k) (p : ℕ) (hpr : p.Prime) (hd : p ∣ x i * (x i + 1)) : p ∣ R := by
    rcases hpr.dvd_mul.mp hd with h1|h1
    · exact dvd_mul_of_dvd_left (h1.trans (hx i).2.1) _
    rcases cover (M := M) (Nat.succ_pos _) hpr h1 with h2|h2
    · exact dvd_mul_of_dvd_left h2 _
    exact dvd_mul_of_dvd_right (h2.trans (dvd_prod_of_mem
      (fun j => outside M (x j+1)) (mem_univ i))) _
  have hb := h x (fun i => (hx i).1) (by rwa [funext he]) R hp hcov
  rw [log_cover hM x] at hb
  have hs := sum_le_sum (s := univ) fun i _ =>
    log_outside (hx i).1 (hx i).2.2.2
  rw [sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
  have hh := sum_le_sum (s := univ) fun i _ => (hx i).2.2.1
  rw [← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hh
  have hcost : C + k * log 2 < log M :=
    (lt_log_iff_exp_lt (by positivity)).mpr (hL.trans (by exact_mod_cast lt_of_not_ge hsmall))
  have hk' := (div_lt_iff₀ hδ).mp hk
  have hgain : 2 * log M ≤ δ/4 * ∑ i, log (x i) := by
    apply le_of_mul_le_mul_left _ hA
    linarith only [mul_le_mul_of_nonneg_right hk'.le (log_natCast_nonneg M),
      mul_le_mul_of_nonneg_left hh hδ.le]
  linarith only [hb,hs,hgain,hcost]

theorem prod_pos' (i : ℕ) : 0 < prod i := by have := prod_ge_two i; omega

/-- At stage N, inspect earlier Euclid numbers with accumulator height
at least a fixed fraction of the present height. With boundedly many
exceptions, their simple factors outside the current bag still have
almost the full height of their original accumulator. -/
theorem few_depleted (hj : JointBound) {A δ : ℝ} (hA : 0 < A) (hδ : 0 < δ) :
    ∃ B : ℕ, ∀ N : ℕ, ∀ S : Finset ℕ,
      (∀ i ∈ S, i ≤ N ∧ log (prod N) ≤ A * log (prod i) ∧
        log (simple (prod N) (prod i+1)) ≤ (1-δ) * log (prod i)) → S.card ≤ B := by
  obtain ⟨B,hB⟩ := few_divisors hj hA hδ
  refine ⟨B,fun N S hs => ?_⟩
  rw [← card_image_of_injective S prod_injective]
  apply hB (prod N) (prod_pos' N)
  intro x hx
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  exact ⟨prod_pos' i, HeadDynamics.prod_dvd_prod_of_le (hs i hi).1,(hs i hi).2⟩

/-- The factor lies beyond the greedy choice and is still unselected at N. -/
theorem unselected {N i r : ℕ} (hi : i < N)
    (hr : r ∈ (prod i+1).primeFactors.filter (fun p => ¬ p ∣ prod N ∧ ¬ p^2 ∣ prod i+1)) :
    r.Prime ∧ r ∣ prod i+1 ∧ ¬ r^2 ∣ prod i+1 ∧ seq (i+1) < r ∧
      ∀ j ≤ N, seq j ≠ r := by
  obtain ⟨h,hrN,h2⟩ := mem_filter.mp hr
  obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp h
  have hn : ∀ j ≤ N, seq j ≠ r := by
    intro j hj he
    exact hrN (he ▸ seq_dvd_prod j N hj)
  refine ⟨hp,hd,h2,lt_of_le_of_ne ?_ (hn _ hi),hn⟩
  rw [seq_succ]
  exact Euclid.minFac_min' _ _ (by have := prod_ge_two i; omega) hp.two_le hd

/-- For any fixed power A, a sufficiently long block either grows by
more than that power, or some step retains large simple factors outside
both the final bag and any prescribed multiplier M of bounded height. -/
theorem growth_or_simple (hj : JointBound) (A : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    ∃ L : ℕ, 0 < L ∧ ∀ n M : ℕ, 0 < M → M ≤ prod n ^ A →
      prod n ^ A < prod (n+L) ∨ ∃ i ∈ Ico n (n+L),
        (1-δ) * log (prod i) < log (simple (M * prod (n+L)) (prod i+1)) := by
  obtain ⟨B,hB⟩ := few_divisors hj (show 0 < 2*(A:ℝ)+1 by positivity) hδ
  refine ⟨B+1, Nat.succ_pos _, ?_⟩
  intro n M hM hm
  let N := n + (B+1)
  by_contra! h
  have hp := prod_pos' n
  have hn := prod_pos' N
  have hheight : log ((M * prod N : ℕ) : ℝ) ≤ 2*(A:ℝ) * log (prod n) := by
    have hu : M * prod N ≤ (prod n ^ A)^2 := by rw [sq]; exact Nat.mul_le_mul hm h.1
    have hlog := log_le_log (by positivity : 0 < ((M * prod N : ℕ) : ℝ))
      (Nat.cast_le.mpr hu)
    rw [Nat.cast_pow, Nat.cast_pow, log_pow, log_pow, Nat.cast_ofNat] at hlog
    linarith
  have hc : ((Ico n N).image prod).card ≤ B := by
    apply hB (M * prod N) (Nat.mul_pos hM hn)
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨hni,hin⟩ := mem_Ico.mp hi
    refine ⟨prod_pos' i,dvd_mul_of_dvd_right (HeadDynamics.prod_dvd_prod_of_le hin.le) _,
      hheight.trans ?_,h.2 i hi⟩
    exact mul_le_mul (by linarith) (log_le_log (by positivity)
      (Nat.cast_le.mpr (prod_strictMono.monotone hni))) (log_natCast_nonneg _) (by positivity)
  rw [card_image_of_injective _ prod_injective,Nat.card_Ico] at hc
  unfold N at hc
  omega

end EuclidRadical
