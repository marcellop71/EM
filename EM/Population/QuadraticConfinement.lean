import EM.Population.QuadraticPattern
import EM.Population.CompositeFloor
import EM.Population.ClassInfinitude
import EM.Population.QuadraticStep

/-!
# Quadratic confinement of the Euclid–Mullin multipliers is rare

Call an odd prime `q` *confined* if every multiplier after the seed,
`seq 1, seq 2, …`, is a nonzero square modulo `q`. For `q ≡ 7 (mod 8)`
confinement keeps the running product among the squares, which never
contain `-1`, so such a prime is missed forever (`missed`).

Assuming a Brun–Titchmarsh bound, the confined primes up to `2^j`
number at most `32 C 2^j / (j^2 log 2)` (`block`), and the sum of their
reciprocals converges (`summable`). Outside this thin set every prime
is selected or sees some multiplier `p` with `p^((q-1)/2) = -1`
(`trichotomy`). The same count holds for every prescribed pattern
of symbols on the first `k` multipliers (`pattern_count`).

Reciprocity moves the conditions to `q` modulo `4 seq 1 ⋯ seq k`,
which is at most `2^(2^(k+1)+1)` by the tower bound. Each multiplier
halves the admissible classes, and `k` of order `log j` is available
at height `2^j`.
-/

open Finset Mullin MullinGroup EuclidClasses QuadraticPattern
open scoped NumberTheorySymbols

namespace QuadraticConfinement

/-- The multipliers `seq 1, …, seq k`. -/
def mults (k : ℕ) : Finset ℕ := (Icc 1 k).image seq

theorem seq_inj : Function.Injective seq := fun _ _ => seq_injective _ _

theorem mults_card (k : ℕ) : (mults k).card = k := by
  rw [mults, card_image_of_injective _ seq_inj, Nat.card_Icc]; omega

theorem mults_spec (k : ℕ) : ∀ p ∈ mults k, p.Prime ∧ p ≠ 2 := by
  intro p hp
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hp
  refine ⟨seq_nat_prime i, fun h => ?_⟩
  have := seq_injective i 0 (h.trans seq_zero.symm)
  rw [mem_Icc] at hi
  omega

theorem two_mul_prod_mults (k : ℕ) : 2 * ∏ p ∈ mults k, p = prod k := by
  rw [mults, prod_image (fun _ _ _ _ h => seq_inj h)]
  induction k with
  | zero => simp [prod_zero]
  | succ k ih => rw [prod_Icc_succ_top (by omega), ← mul_assoc, ih, prod_succ]

theorem modulus_le (k : ℕ) : 4 * ∏ p ∈ mults k, p ≤ 2 ^ (2 ^ (k + 1) + 1) := by
  have h := CompositeFloor.prod_add_one_le_three_pow k
  have h3 : 3 ^ 2 ^ k ≤ 2 ^ 2 ^ (k + 1) := by
    calc
      3 ^ 2 ^ k ≤ (2 ^ 2) ^ 2 ^ k := Nat.pow_le_pow_left (by decide) _
      _ = 2 ^ 2 ^ (k + 1) := by rw [← pow_mul, ← pow_succ']
  have h2 := two_mul_prod_mults k
  rw [pow_succ]
  omega

/-- An odd prime modulo which every multiplier after the seed is a
nonzero square. -/
def Confined (q : ℕ) : Prop := q.Prime ∧ q ≠ 2 ∧ ∀ i, 1 ≤ i → J((seq i : ℤ) | q) = 1

/-- **Any pattern of symbols on the first `k` multipliers.** -/
theorem pattern_count {C B : ℝ} (hBT : BrunTitchmarsh C B) (hC : 0 ≤ C) (hB : 1 < B)
    (k X : ℕ) (σ : ℕ → ℤ) (hσ : ∀ i ∈ Icc 1 k, σ (seq i) = 1 ∨ σ (seq i) = -1)
    (hX : B ≤ (X : ℝ) / ((4 * ∏ p ∈ mults k, p : ℕ) : ℝ)) (F : Finset ℕ)
    (hF : ∀ q ∈ F, q.Prime ∧ q ≠ 2 ∧ q ≤ X ∧ ∀ i ∈ Icc 1 k, J((seq i : ℤ) | q) = σ (seq i)) :
    (F.card : ℝ) ≤
      C * X / (2 ^ k * Real.log ((X : ℝ) / ((4 * ∏ p ∈ mults k, p : ℕ) : ℝ))) := by
  have hsub : F ⊆ good (mults k) σ X := by
    intro q hq
    obtain ⟨hp, h2, hX', hs⟩ := hF q hq
    rw [good, mem_filter, mem_Icc]
    refine ⟨⟨hp.pos, hX'⟩, hp, h2, ?_⟩
    intro p hp'
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hp'
    exact hs i hi
  have hσ' : ∀ p ∈ mults k, σ p = 1 ∨ σ p = -1 := by
    intro p hp
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hp
    exact hσ i hi
  have h := good_card hBT hC hB (mults k) (mults_spec k) σ hσ' X hX
  rw [mults_card] at h
  exact (Nat.cast_le.mpr (card_le_card hsub)).trans h

/-- **Confined primes up to `X`**, using the first `k` multipliers. -/
theorem confined_count {C B : ℝ} (hBT : BrunTitchmarsh C B) (hC : 0 ≤ C) (hB : 1 < B)
    (k X : ℕ) (hX : B ≤ (X : ℝ) / ((4 * ∏ p ∈ mults k, p : ℕ) : ℝ)) (F : Finset ℕ)
    (hF : ∀ q ∈ F, Confined q ∧ q ≤ X) :
    (F.card : ℝ) ≤
      C * X / (2 ^ k * Real.log ((X : ℝ) / ((4 * ∏ p ∈ mults k, p : ℕ) : ℝ))) := by
  apply pattern_count hBT hC hB k X (fun _ => 1) (fun _ _ => Or.inl rfl) hX F
  intro q hq
  obtain ⟨⟨hp, h2, hs⟩, hX'⟩ := hF q hq
  exact ⟨hp, h2, hX', fun i hi => hs i (mem_Icc.mp hi).1⟩

/-- **Confined primes up to `2^j`.** The saving over the trivial bound
is a factor of order `j^2`. -/
theorem block {C B : ℝ} (hBT : BrunTitchmarsh C B) (hC : 0 ≤ C) (hB : 1 < B)
    (j : ℕ) (hj : 8 ≤ j) (hjB : 2 * ⌈B⌉₊ ≤ j) (F : Finset ℕ)
    (hF : ∀ q ∈ F, Confined q ∧ q ≤ 2 ^ j) :
    (F.card : ℝ) ≤ 32 * C * 2 ^ j / (Real.log 2 * (j : ℝ) ^ 2) := by
  set k := Nat.log 2 j - 3 with hk
  have hlog3 : 3 ≤ Nat.log 2 j := by
    exact Nat.le_log_of_pow_le (by decide) hj
  have hk1 : 2 ^ (k + 3) ≤ j := by
    rw [hk, Nat.sub_add_cancel hlog3]
    exact Nat.pow_log_le_self 2 (by omega)
  have hk2 : j < 2 ^ (k + 4) := by
    have := Nat.lt_pow_succ_log_self (by decide : 1 < 2) j
    rw [hk, show Nat.log 2 j - 3 + 4 = Nat.log 2 j + 1 by omega]
    exact this
  set M := 4 * ∏ p ∈ mults k, p with hM
  have hMpos : 0 < M := Nat.mul_pos (by decide)
    (Finset.prod_pos fun t ht => ((mults_spec k) t ht).1.pos)
  have hMle : M ≤ 2 ^ (j / 2) := by
    apply (modulus_le k).trans
    apply Nat.pow_le_pow_right (by decide)
    have : 2 ^ (k + 3) = 4 * 2 ^ (k + 1) := by rw [pow_add, pow_add]; ring
    omega
  set e := j - j / 2 with he
  have hXM : (2 : ℝ) ^ e ≤ ((2 ^ j : ℕ) : ℝ) / (M : ℝ) := by
    rw [le_div_iff₀ (by exact_mod_cast hMpos)]
    calc
      (2 : ℝ) ^ e * M ≤ 2 ^ e * 2 ^ (j / 2) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact_mod_cast hMle
      _ = ((2 ^ j : ℕ) : ℝ) := by
        rw [← pow_add, he, Nat.sub_add_cancel (Nat.div_le_self _ _)]; push_cast; rfl
  have hBe : B ≤ (2 : ℝ) ^ e := by
    calc
      B ≤ (⌈B⌉₊ : ℝ) := Nat.le_ceil B
      _ ≤ (e : ℝ) := by exact_mod_cast (by omega : ⌈B⌉₊ ≤ e)
      _ ≤ (2 : ℝ) ^ e := by exact_mod_cast (Nat.lt_two_pow_self (n := e)).le
  have hcount := confined_count hBT hC hB k (2 ^ j) (hBe.trans hXM) F hF
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hjpos : (0 : ℝ) < j := by exact_mod_cast (by omega : 0 < j)
  have hloglow : (j : ℝ) / 2 * Real.log 2 ≤ Real.log (((2 ^ j : ℕ) : ℝ) / (M : ℝ)) := by
    calc
      (j : ℝ) / 2 * Real.log 2 ≤ (e : ℝ) * Real.log 2 := by
        apply mul_le_mul_of_nonneg_right _ hl2.le
        have : (j : ℝ) ≤ 2 * (e : ℝ) := by exact_mod_cast (by omega : j ≤ 2 * e)
        linarith
      _ = Real.log ((2 : ℝ) ^ e) := by rw [Real.log_pow]
      _ ≤ _ := Real.log_le_log (by positivity) hXM
  have hpow : (j : ℝ) / 16 ≤ (2 : ℝ) ^ k := by
    have : (j : ℝ) ≤ 2 ^ (k + 4) := by exact_mod_cast hk2.le
    rw [pow_add] at this
    linarith
  have hden : (j : ℝ) / 16 * ((j : ℝ) / 2 * Real.log 2) ≤
      2 ^ k * Real.log (((2 ^ j : ℕ) : ℝ) / (M : ℝ)) :=
    mul_le_mul hpow hloglow (by positivity) (by positivity)
  calc
    (F.card : ℝ) ≤ C * ((2 ^ j : ℕ) : ℝ) /
        (2 ^ k * Real.log (((2 ^ j : ℕ) : ℝ) / (M : ℝ))) := hcount
    _ ≤ C * ((2 ^ j : ℕ) : ℝ) / ((j : ℝ) / 16 * ((j : ℝ) / 2 * Real.log 2)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hden
    _ = _ := by
      push_cast
      field_simp
      ring

/-! ### The reciprocal sum -/

theorem inv_sq_sum_succ (L : ℕ) :
    ∑ j ∈ range (L + 1), 1 / ((j : ℝ) + 1) ^ 2 ≤ 2 - 1 / ((L : ℝ) + 1) := by
  induction L with
  | zero => norm_num
  | succ L ih =>
      rw [sum_range_succ]
      have hL : (0 : ℝ) < (L : ℝ) + 1 := by positivity
      have key : 1 / ((L : ℝ) + 1 + 1) ^ 2 ≤ 1 / ((L : ℝ) + 1) - 1 / ((L : ℝ) + 1 + 1) := by
        rw [div_sub_div _ _ hL.ne' (by positivity : ((L : ℝ) + 1 + 1) ≠ 0),
          div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      push_cast
      linarith

theorem inv_sq_sum (L : ℕ) : ∑ j ∈ range L, 1 / ((j : ℝ) + 1) ^ 2 ≤ 2 := by
  cases L with
  | zero => norm_num
  | succ L =>
      have h := inv_sq_sum_succ L
      have : (0 : ℝ) ≤ 1 / ((L : ℝ) + 1) := by positivity
      linarith

/-- **The reciprocals of the confined primes have a bounded sum.** -/
theorem summable {C B : ℝ} (hBT : BrunTitchmarsh C B) (hC : 0 ≤ C) (hB : 1 < B) :
    ∀ F : Finset ℕ, (∀ q ∈ F, Confined q) →
      ∑ q ∈ F, (1 : ℝ) / q ≤ 2 * ⌈B⌉₊ + 8 + 128 * C / Real.log 2 := by
  intro F hF
  classical
  set j0 := 2 * ⌈B⌉₊ + 8 with hj0
  set K := 64 * C / Real.log 2 with hK
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hKnn : 0 ≤ K := by positivity
  set L := F.sup (Nat.log 2) + 1 with hL
  have hmaps : ∀ q ∈ F, Nat.log 2 q ∈ range L := by
    intro q hq
    rw [mem_range, hL]
    exact Nat.lt_succ_of_le (le_sup (f := Nat.log 2) hq)
  have hfibre : ∀ j ∈ range L, ∑ q ∈ F.filter (fun q => Nat.log 2 q = j), (1 : ℝ) / q ≤
      (if j < j0 then 1 else 0) + K * (1 / ((j : ℝ) + 1) ^ 2) := by
    intro j _
    set G := F.filter (fun q => Nat.log 2 q = j) with hG
    have hGq : ∀ q ∈ G, 2 ^ j ≤ q ∧ q < 2 ^ (j + 1) ∧ Confined q := by
      intro q hq
      rw [hG, mem_filter] at hq
      have hq0 : q ≠ 0 := (hF q hq.1).1.ne_zero
      refine ⟨?_, ?_, hF q hq.1⟩
      · rw [← hq.2]; exact Nat.pow_log_le_self 2 hq0
      · rw [← hq.2]; exact Nat.lt_pow_succ_log_self (by decide) q
    have hterm : ∑ q ∈ G, (1 : ℝ) / q ≤ G.card * (1 / 2 ^ j) := by
      rw [← nsmul_eq_mul, ← sum_const]
      apply sum_le_sum
      intro q hq
      apply one_div_le_one_div_of_le (by positivity)
      exact_mod_cast (hGq q hq).1
    by_cases hj : j < j0
    · rw [ite_eq_left hj]
      have hcard : G.card ≤ 2 ^ j := by
        have hsub : G ⊆ Ico (2 ^ j) (2 ^ (j + 1)) := by
          intro q hq
          rw [mem_Ico]
          exact ⟨(hGq q hq).1, (hGq q hq).2.1⟩
        have := card_le_card hsub
        rw [Nat.card_Ico, pow_succ] at this
        omega
      have h1 : (G.card : ℝ) * (1 / 2 ^ j) ≤ 1 := by
        rw [mul_one_div, div_le_one (by positivity)]
        exact_mod_cast hcard
      have : 0 ≤ K * (1 / ((j : ℝ) + 1) ^ 2) := by positivity
      linarith
    · rw [ite_eq_right hj, zero_add]
      have hj1 : 8 ≤ j + 1 := by omega
      have hj2 : 2 * ⌈B⌉₊ ≤ j + 1 := by omega
      have hb := block hBT hC hB (j + 1) hj1 hj2 G
        (fun q hq => ⟨(hGq q hq).2.2, (hGq q hq).2.1.le⟩)
      calc
        ∑ q ∈ G, (1 : ℝ) / q ≤ G.card * (1 / 2 ^ j) := hterm
        _ ≤ 32 * C * 2 ^ (j + 1) / (Real.log 2 * ((j + 1 : ℕ) : ℝ) ^ 2) * (1 / 2 ^ j) :=
          mul_le_mul_of_nonneg_right hb (by positivity)
        _ = K * (1 / ((j : ℝ) + 1) ^ 2) := by
          rw [hK, pow_succ]
          push_cast
          field_simp
          ring
  calc
    ∑ q ∈ F, (1 : ℝ) / q
        = ∑ j ∈ range L, ∑ q ∈ F.filter (fun q => Nat.log 2 q = j), (1 : ℝ) / q :=
      (sum_fiberwise_of_maps_to hmaps _).symm
    _ ≤ ∑ j ∈ range L, ((if j < j0 then (1 : ℝ) else 0) + K * (1 / ((j : ℝ) + 1) ^ 2)) :=
      sum_le_sum hfibre
    _ = ∑ j ∈ range L, (if j < j0 then (1 : ℝ) else 0) +
        K * ∑ j ∈ range L, 1 / ((j : ℝ) + 1) ^ 2 := by
      rw [sum_add_distrib, mul_sum]
    _ ≤ (j0 : ℝ) + K * 2 := by
      apply add_le_add
      · rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
        have : ((range L).filter fun j => j < j0).card ≤ j0 := by
          calc
            _ ≤ (range j0).card := card_le_card (fun j hj => by
              rw [mem_filter] at hj; exact mem_range.mpr hj.2)
            _ = j0 := card_range j0
        exact_mod_cast this
      · apply mul_le_mul_of_nonneg_left _ hKnn
        exact inv_sq_sum L
    _ = _ := by
      rw [hj0, hK]
      push_cast
      ring

/-- The same conclusion from the existential form of the input, as
proved in the OpenAI library. -/
theorem summable_of_exists
    (h : ∃ C B : ℝ, 0 < C ∧ 1 < B ∧ BrunTitchmarsh C B) :
    ∃ K : ℝ, ∀ F : Finset ℕ, (∀ q ∈ F, Confined q) → ∑ q ∈ F, (1 : ℝ) / q ≤ K := by
  obtain ⟨C, B, hC, hB, hBT⟩ := h
  exact ⟨_, summable hBT hC.le hB⟩

/-! ### What confinement means for the walk -/

/-- Outside the confined set a prime is selected, or some multiplier
is a quadratic non-residue, so that a power of it is `-1`. -/
theorem trichotomy {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) :
    Confined q ∨ (∃ i, seq i = q) ∨ ∃ i, 1 ≤ i ∧ ((seq i : ℕ) : ZMod q) ^ (q / 2) = -1 := by
  by_cases hc : Confined q
  · exact Or.inl hc
  right
  have hne : ∃ i, 1 ≤ i ∧ J((seq i : ℤ) | q) ≠ 1 := by
    by_contra h
    exact hc ⟨hq, hq2, fun i hi => by_contra fun hJ => h ⟨i, hi, hJ⟩⟩
  obtain ⟨i, hi, hJ⟩ := hne
  have : Fact q.Prime := ⟨hq⟩
  rw [← jacobiSym.legendreSym.to_jacobiSym] at hJ
  by_cases hz : ((seq i : ℤ) : ZMod q) = 0
  · left
    refine ⟨i, ?_⟩
    rw [Int.cast_natCast, ZMod.natCast_eq_zero_iff] at hz
    exact ((Nat.prime_dvd_prime_iff_eq hq (seq_nat_prime i)).mp hz).symm
  · right
    refine ⟨i, hi, ?_⟩
    have hpow := legendreSym.eq_pow q (seq i : ℤ)
    rcases legendreSym.eq_one_or_neg_one q hz with h | h
    · exact absurd h hJ
    · rw [h] at hpow
      rw [← Int.cast_natCast (R := ZMod q), ← hpow]
      push_cast
      rfl

theorem symbol_prod {q : ℕ} (hc : Confined q) (h2 : J(2 | q) = 1) (n : ℕ) :
    J((prod n : ℤ) | q) = 1 := by
  induction n with
  | zero => rw [prod_zero]; exact_mod_cast h2
  | succ n ih =>
      rw [prod_succ, Nat.cast_mul, jacobiSym.mul_left, ih, hc.2.2 (n + 1) (by omega), mul_one]

/-- **A confined prime that is 7 modulo 8 is never selected.** The
running product stays among the squares, and `-1` is not a square. -/
theorem missed {q : ℕ} (hc : Confined q) (h8 : q % 8 = 7) (n : ℕ) : seq n ≠ q := by
  have hodd : Odd q := Nat.odd_iff.mpr (by omega)
  have h2 : J(2 | q) = 1 := by
    have h2' : q % 2 = 1 := by omega
    rw [jacobiSym.at_two hodd, ZMod.χ₈_nat_eq_if_mod_eight]
    simp [h8, h2']
  intro hn
  cases n with
  | zero => rw [seq_zero] at hn; omega
  | succ n =>
      have hdvd : q ∣ prod n + 1 := hn ▸ QuadraticStep.seq_succ_dvd_euclid n
      have hmod : J((prod n : ℤ) | q) = J(-1 | q) := by
        apply jacobiSym.mod_left'
        have hd : (q : ℤ) ∣ (prod n : ℤ) + 1 := by exact_mod_cast hdvd
        obtain ⟨c, hc'⟩ := hd
        exact Int.modEq_iff_dvd.mpr ⟨-c, by rw [mul_neg, ← hc']; ring⟩
      rw [symbol_prod hc h2 n, jacobiSym.at_neg_one hodd,
        ZMod.χ₄_nat_three_mod_four (by omega)] at hmod
      norm_num at hmod

end QuadraticConfinement
