import EM.Population.Confinement
import EM.Population.HeadDynamics

/-!
Arithmetic companion to `pf1_2026-12-17.md`. This file can be checked separately with
`lake env lean docs/analysis/ConfinedSpacing.lean`. The external height estimate is an
explicit hypothesis. The separation of the three targets is unconditional.
-/

namespace ConfinedSpacing

open Mullin QuadraticStep Confinement

/-- At stage i write P_i = a X and p = seq (i + 1). -/
def Value (X B a p : ℕ) : Prop :=
  0 < a ∧ a ≤ B ∧ 0 < p ∧ p ≤ B ∧
  ∃ s : ℕ, 0 < s ∧ 4 * (a * X + 1) = p + 3 * p * s ^ 2

/-- Distinct roots of 4aT + 4 - p and 4bT + 4 - q. -/
def Apart (a p b q : ℕ) : Prop := p * b + 4 * a ≠ q * a + 4 * b

/-- A uniform height estimate for three distinct affine forms. -/
def ThreeForms : Prop :=
  ∃ K : ℕ, 0 < K ∧ ∀ X B a p b q c r : ℕ, 2 ≤ B →
    Value X B a p → Value X B b q → Value X B c r →
    Apart a p b q → Apart a p c r → Apart b q c r → X ≤ B ^ K

private theorem next_not_dvd (j : ℕ) : ¬ seq (j + 1) ∣ prod j := by
  intro h
  exact ((MullinGroup.isPrime_iff_natPrime _).mp (seq_isPrime (j + 1))).ne_one
    (Nat.dvd_one.mp ((Nat.dvd_add_right h).mp (seq_succ_dvd_euclid j)))

private theorem val_even {a p s q : ℕ} (ha : 0 < a) (hp : 0 < p) (hs : 0 < s)
    (hqa : ¬ q ∣ a) (hqp : ¬ q ∣ p) :
    (a * p * s ^ 2).factorization q = 2 * s.factorization q := by
  rw [Nat.factorization_mul (by positivity) (by positivity), Nat.factorization_mul ha.ne' hp.ne',
    Nat.factorization_pow]
  simp [Nat.factorization_eq_zero_of_not_dvd hqa, Nat.factorization_eq_zero_of_not_dvd hqp]

/-- At the later multiplier the two square identities have opposite valuation parity
if their targets coincide. No bound on the distance between the stages is needed. -/
theorem apart_of_stages {i j X B a b : ℕ} (hij : i < j)
    (hia : prod i = a * X) (hjb : prod j = b * X)
    (hi : Value X B a (seq (i + 1))) (hj : Value X B b (seq (j + 1))) :
    Apart a (seq (i + 1)) b (seq (j + 1)) := by
  obtain ⟨ha, _, hp, _, s, hs, he⟩ := hi
  obtain ⟨hb, _, hq, _, t, ht, hf⟩ := hj
  intro h
  have heq : b * seq (i + 1) * s ^ 2 = a * seq (j + 1) * t ^ 2 := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < 3 by decide)
    nlinarith only [congrArg (fun z : ℕ => b * z) he, congrArg (fun z : ℕ => a * z) hf, h]
  have hqa : ¬ seq (j + 1) ∣ a := fun hd => next_not_dvd j
    ((hd.trans (show a ∣ prod i from ⟨X, hia⟩)).trans
      (HeadDynamics.prod_dvd_prod_of_le hij.le))
  have hqb : ¬ seq (j + 1) ∣ b := fun hd => next_not_dvd j (hd.trans ⟨X, hjb⟩)
  have hqp : ¬ seq (j + 1) ∣ seq (i + 1) :=
    fun hd => next_not_dvd j (hd.trans (seq_dvd_prod _ _ hij))
  have hval := val_even hb hp hs hqb hqp
  have prime := (MullinGroup.isPrime_iff_natPrime _).mp (seq_isPrime (j + 1))
  rw [heq, Nat.factorization_mul (by positivity) (by positivity),
    Nat.factorization_mul ha.ne' hq.ne', Nat.factorization_pow] at hval
  simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
    Nat.factorization_eq_zero_of_not_dvd hqa, prime.factorization_self] at hval
  omega

private theorem stage {n i k B : ℕ} (hni : n ≤ i) (hik : i ≤ k)
    (hB : prod (k + 1) = prod n * B) (hc : Confined i) :
    ∃ a, prod i = a * prod n ∧ Value (prod n) B a (seq (i + 1)) := by
  obtain ⟨a, ha⟩ := HeadDynamics.prod_dvd_prod_of_le hni
  rw [mul_comm] at ha
  have hprod : ∀ j, 0 < prod j := fun j => lt_of_lt_of_le (by decide) (prod_ge_two j)
  have ha0 : 0 < a := Nat.pos_of_ne_zero (by
    intro hz
    have := hprod i
    rw [ha, hz, zero_mul] at this
    omega)
  have hp := (MullinGroup.isPrime_iff_natPrime _).mp (seq_isPrime (i + 1))
  have hd := HeadDynamics.prod_dvd_prod_of_le (Nat.succ_le_succ hik)
  rw [hB, prod_succ i, ha, mul_comm a, mul_assoc] at hd
  have hB0 : 0 < B := Nat.pos_of_ne_zero (by
    intro hz
    have := hprod (k + 1)
    rw [hB, hz, mul_zero] at this
    omega)
  have hle := Nat.le_of_dvd hB0 ((Nat.mul_dvd_mul_iff_left (hprod n)).mp hd)
  refine ⟨a, ha, ha0, le_trans (Nat.le_mul_of_pos_right _ hp.pos) hle, hp.pos,
    le_trans (Nat.le_mul_of_pos_left _ ha0) hle, ?_⟩
  obtain ⟨s, hs⟩ := hc
  unfold disc at hs
  have hs0 : s ≠ 0 := by
    intro hz
    rw [hz] at hs
    have := cofactor_pos i
    omega
  refine ⟨s.natAbs, Int.natAbs_pos.mpr hs0, ?_⟩
  rw [← ha, ← seq_mul_cofactor]
  have hc' : 4 * cofactor i = 1 + 3 * s.natAbs ^ 2 := by
    zify
    rw [sq_abs]
    linarith
  nlinarith only [congrArg (fun z : ℕ => seq (i + 1) * z) hc']

/-- For any three confined stages i < j < k, the accumulated multiplier from
i through k must be at least a fixed positive power of P_i. -/
theorem spacing (h : ThreeForms) :
    ∃ K : ℕ, 0 < K ∧ ∀ i j k B : ℕ, i < j → j < k →
      Confined i → Confined j → Confined k →
      prod (k + 1) = prod i * B → prod i ≤ B ^ K := by
  obtain ⟨K, hK, bound⟩ := h
  refine ⟨K, hK, ?_⟩
  intro i j k B hij hjk hi hj hk hB
  obtain ⟨a, ha, va⟩ := stage le_rfl (hij.trans hjk).le hB hi
  obtain ⟨b, hb, vb⟩ := stage hij.le hjk.le hB hj
  obtain ⟨c, hc, vc⟩ := stage (hij.trans hjk).le le_rfl hB hk
  have h2 := ((MullinGroup.isPrime_iff_natPrime _).mp (seq_isPrime (i + 1))).two_le
  exact bound _ _ _ _ _ _ _ _ (h2.trans va.2.2.2.1) va vb vc
    (apart_of_stages hij ha hb va vb) (apart_of_stages (hij.trans hjk) ha hc va vc)
    (apart_of_stages hjk hb hc vb vc)

end ConfinedSpacing
