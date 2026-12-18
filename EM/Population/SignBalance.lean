import EM.Population.QuadraticConfinement

/-!
# The signs of the multipliers are balanced at almost every prime

At a prime `q` of height `j = log₂ q + 1` look at the symbols of the
first `k = depth j` multipliers. Call `q` *lopsided* for a sign `s` if
none of these symbols vanishes and at most `k/4` of them equal `s`.
Confinement is the extreme case `s = -1` with no exception at all.

The patterns with at most `k/4` entries equal to `s` number at most
`(16/9)^k` (`few_card`), a proportion `(8/9)^k` of all patterns. Since
`k` is of order `log j`, `QuadraticConfinement.pattern_sum` bounds the
reciprocal sum of the lopsided primes (`lopsided_sum`). Outside a set
of primes with convergent reciprocal sum, more than a quarter of the
visible multipliers are non-residues and more than a quarter are
residues.
-/

open Finset Mullin MullinGroup EuclidClasses QuadraticPattern QuadraticConfinement
open scoped NumberTheorySymbols

namespace SignBalance

/-- Subsets of the first `k` positions with at most `k/4` elements. -/
def few (k : ℕ) : Finset (Finset ℕ) := (Icc 1 k).powerset.filter fun A => 4 * A.card ≤ k

theorem few_card (k : ℕ) : (few k).card * 9 ^ k ≤ 16 ^ k := by
  set m := k / 4 with hm
  have hcard : (Icc 1 k).card = k := by rw [Nat.card_Icc]; omega
  have hsum := Finset.sum_pow_mul_eq_add_pow (1 : ℕ) 3 (Icc 1 k)
  rw [hcard] at hsum
  have h1 : (few k).card * 3 ^ (k - m) ≤ 4 ^ k := by
    calc
      (few k).card * 3 ^ (k - m) = ∑ _A ∈ few k, 3 ^ (k - m) := by
        rw [sum_const, smul_eq_mul]
      _ ≤ ∑ A ∈ few k, 1 ^ A.card * 3 ^ (k - A.card) := by
        apply sum_le_sum
        intro A hA
        rw [one_pow, one_mul]
        apply Nat.pow_le_pow_right (by decide)
        have := (mem_filter.mp hA).2
        omega
      _ ≤ ∑ A ∈ (Icc 1 k).powerset, 1 ^ A.card * 3 ^ (k - A.card) :=
        sum_le_sum_of_subset (filter_subset _ _)
      _ = 4 ^ k := hsum
  have h2 : 3 ^ m * 3 ^ k ≤ 4 ^ k := by
    apply (Nat.pow_le_pow_iff_left (n := 4) (by decide)).mp
    calc
      (3 ^ m * 3 ^ k) ^ 4 = 3 ^ (4 * m) * 81 ^ k := by
        rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm m 4, show (81 : ℕ) = 3 ^ 4 by norm_num,
          ← pow_mul, mul_comm 4 k]
      _ ≤ 3 ^ k * 81 ^ k :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
      _ = 243 ^ k := by rw [← mul_pow]; norm_num
      _ ≤ 256 ^ k := Nat.pow_le_pow_left (by decide) _
      _ = (4 ^ k) ^ 4 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have h3 : 3 ^ (k - m) * 3 ^ m = 3 ^ k := by
    rw [← pow_add, Nat.sub_add_cancel (by omega : m ≤ k)]
  have h9 : 9 ^ k = 3 ^ (k - m) * 3 ^ m * 3 ^ k := by
    rw [h3, ← mul_pow]; norm_num
  calc
    (few k).card * 9 ^ k = (few k).card * 3 ^ (k - m) * (3 ^ m * 3 ^ k) := by
      rw [h9]; ring
    _ ≤ 4 ^ k * 4 ^ k := Nat.mul_le_mul h1 h2
    _ = 16 ^ k := by rw [← mul_pow]; norm_num

/-- The pattern equal to `s` on the multipliers with positions in `A`
and to `-s` elsewhere. -/
def pat (s : ℤ) (A : Finset ℕ) : ℕ → ℤ := fun p => if p ∈ A.image seq then s else -s

/-- The patterns with at most `k/4` entries equal to `s`. -/
noncomputable def family (s : ℤ) (k : ℕ) : Finset (ℕ → ℤ) := by
  classical exact (few k).image (pat s)

theorem pat_sign {s : ℤ} (hs : s = 1 ∨ s = -1) (A : Finset ℕ) (p : ℕ) :
    pat s A p = 1 ∨ pat s A p = -1 := by
  unfold pat
  split_ifs <;> rcases hs with rfl | rfl <;> simp

theorem family_ratio (s : ℤ) (k : ℕ) :
    ((family s k).card : ℝ) / 2 ^ k ≤ (8 / 9 : ℝ) ^ k := by
  classical
  have h1 : (family s k).card ≤ (few k).card := card_image_le
  have h2 : ((few k).card : ℝ) * 9 ^ k ≤ 16 ^ k := by exact_mod_cast few_card k
  rw [div_le_iff₀ (by positivity), div_pow]
  have h3 : ((family s k).card : ℝ) ≤ (few k).card := by exact_mod_cast h1
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  calc
    ((family s k).card : ℝ) * 9 ^ k ≤ (few k).card * 9 ^ k :=
      mul_le_mul_of_nonneg_right h3 (by positivity)
    _ ≤ 16 ^ k := h2
    _ = 8 ^ k * 2 ^ k := by rw [← mul_pow]; norm_num

/-- The number of multipliers visible at the prime `q`. -/
def visible (q : ℕ) : ℕ := depth (Nat.log 2 q + 1)

/-- At most a quarter of the visible symbols at `q` equal `s`, and
none vanishes. -/
def Lopsided (s : ℤ) (q : ℕ) : Prop :=
  q.Prime ∧ q ≠ 2 ∧ (∀ i ∈ Icc 1 (visible q), J((seq i : ℤ) | q) ≠ 0) ∧
    4 * ((Icc 1 (visible q)).filter fun i => J((seq i : ℤ) | q) = s).card ≤ visible q

theorem lopsided_pattern {s : ℤ} (hs : s = 1 ∨ s = -1) {q : ℕ} (h : Lopsided s q) :
    ∃ σ ∈ family s (visible q), ∀ i ∈ Icc 1 (visible q), J((seq i : ℤ) | q) = σ (seq i) := by
  classical
  obtain ⟨_, _, hne, hcard⟩ := h
  set A := (Icc 1 (visible q)).filter fun i => J((seq i : ℤ) | q) = s with hA
  refine ⟨pat s A, ?_, ?_⟩
  · rw [family]
    exact mem_image_of_mem _ (mem_filter.mpr ⟨mem_powerset.mpr (filter_subset _ _), hcard⟩)
  · intro i hi
    unfold pat
    by_cases hiA : i ∈ A
    · rw [ite_eq_left (mem_image_of_mem _ hiA)]
      exact (mem_filter.mp hiA).2
    · have hnot : seq i ∉ A.image seq := by
        intro hmem
        obtain ⟨i', hi', he⟩ := mem_image.mp hmem
        exact hiA (seq_inj he ▸ hi')
      rw [ite_eq_right hnot]
      have hJs : J((seq i : ℤ) | q) ≠ s := fun hJ => hiA (mem_filter.mpr ⟨hi, hJ⟩)
      rcases jacobiSym.trichotomy (seq i : ℤ) q with h0 | h1 | h1
      · exact absurd h0 (hne i hi)
      · rcases hs with rfl | rfl
        · exact absurd h1 hJs
        · rw [h1]; norm_num
      · rcases hs with rfl | rfl
        · exact h1
        · exact absurd h1 hJs

/-! ### Two elementary sums -/

theorem geom_sum (n : ℕ) : ∑ l ∈ range n, (8 / 9 : ℝ) ^ l = 9 - 9 * (8 / 9 : ℝ) ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih => rw [sum_range_succ, ih, pow_succ]; ring

theorem shifted_le (l : ℕ) : (8 / 9 : ℝ) ^ (l - 3) ≤ (9 / 8) ^ 3 * (8 / 9) ^ l := by
  by_cases h : 3 ≤ l
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.add_sub_cancel_left, pow_add]
    have : (0 : ℝ) ≤ (8 / 9) ^ m := by positivity
    nlinarith
  · have hl : l - 3 = 0 := by omega
    rw [hl, pow_zero]
    have h1 : (1 : ℝ) ≤ (9 / 8) ^ 3 * (8 / 9) ^ 3 := by norm_num
    have h2 : (8 / 9 : ℝ) ^ 3 ≤ (8 / 9) ^ l :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    nlinarith

/-- Summing `f (log₂ j) / j` costs at most the sum of `f`. -/
theorem log_sum (f : ℕ → ℝ) (hf : ∀ l, 0 ≤ f l) (L : ℕ) :
    ∑ j ∈ range L, f (Nat.log 2 (j + 1)) / ((j : ℝ) + 1) ≤ ∑ l ∈ range (L + 1), f l := by
  classical
  have hmaps : ∀ j ∈ range L, Nat.log 2 (j + 1) ∈ range (L + 1) := by
    intro j hj
    rw [mem_range] at hj ⊢
    have := Nat.log_le_self 2 (j + 1)
    omega
  rw [← sum_fiberwise_of_maps_to hmaps]
  apply sum_le_sum
  intro l _
  set G := (range L).filter fun j => Nat.log 2 (j + 1) = l with hG
  have hGj : ∀ j ∈ G, 2 ^ l ≤ j + 1 ∧ j + 1 < 2 ^ (l + 1) := by
    intro j hj
    rw [hG, mem_filter] at hj
    rw [← hj.2]
    exact ⟨Nat.pow_log_le_self 2 (Nat.succ_ne_zero j), Nat.lt_pow_succ_log_self (by decide) _⟩
  have hcard : G.card ≤ 2 ^ l := by
    have hsub : G ⊆ Ico (2 ^ l - 1) (2 ^ (l + 1) - 1) := by
      intro j hj
      have := hGj j hj
      rw [mem_Ico]
      omega
    have := card_le_card hsub
    rw [Nat.card_Ico, pow_succ] at this
    have : 1 ≤ 2 ^ l := Nat.one_le_two_pow
    omega
  calc
    ∑ j ∈ G, f (Nat.log 2 (j + 1)) / ((j : ℝ) + 1) ≤ ∑ _j ∈ G, f l / 2 ^ l := by
      apply sum_le_sum
      intro j hj
      rw [(mem_filter.mp hj).2]
      apply div_le_div_of_nonneg_left (hf l) (by positivity)
      exact_mod_cast (hGj j hj).1
    _ = G.card * (f l / 2 ^ l) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ 2 ^ l * (f l / 2 ^ l) := by
      apply mul_le_mul_of_nonneg_right _ (div_nonneg (hf l) (by positivity))
      exact_mod_cast hcard
    _ = f l := by field_simp

/-- **Lopsided primes have a bounded reciprocal sum.** -/
theorem lopsided_sum {C B : ℝ} (hBT : BrunTitchmarsh C B) (hC : 0 ≤ C) (hB : 1 < B)
    {s : ℤ} (hs : s = 1 ∨ s = -1) (F : Finset ℕ) (hF : ∀ q ∈ F, Lopsided s q) :
    ∑ q ∈ F, (1 : ℝ) / q ≤ 2 * ⌈B⌉₊ + 8 + 52 * C / Real.log 2 := by
  classical
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h := pattern_sum hBT hC hB (fun j => family s (depth j))
    (fun j σ hσ i _ => by
      rw [family] at hσ
      obtain ⟨A, _, rfl⟩ := mem_image.mp hσ
      exact pat_sign hs A _) F
    (fun q hq => ⟨(hF q hq).1, (hF q hq).2.1, lopsided_pattern hs (hF q hq)⟩)
  set L := F.sup (Nat.log 2) + 1 with hL
  have hsum : ∑ j ∈ range L, ((family s (depth (j + 1))).card : ℝ) /
      (((j : ℝ) + 1) * 2 ^ depth (j + 1)) ≤ 13 := by
    calc
      _ ≤ ∑ j ∈ range L, (8 / 9 : ℝ) ^ (Nat.log 2 (j + 1) - 3) / ((j : ℝ) + 1) := by
        apply sum_le_sum
        intro j _
        have hr := family_ratio s (depth (j + 1))
        have hj : (0 : ℝ) < (j : ℝ) + 1 := by positivity
        rw [mul_comm, ← div_div]
        exact div_le_div_of_nonneg_right hr hj.le
      _ ≤ ∑ l ∈ range (L + 1), (8 / 9 : ℝ) ^ (l - 3) :=
        log_sum (fun l => (8 / 9 : ℝ) ^ (l - 3)) (fun l => by positivity) L
      _ ≤ ∑ l ∈ range (L + 1), (9 / 8 : ℝ) ^ 3 * (8 / 9) ^ l :=
        sum_le_sum fun l _ => shifted_le l
      _ = (9 / 8 : ℝ) ^ 3 * (9 - 9 * (8 / 9 : ℝ) ^ (L + 1)) := by rw [← mul_sum, geom_sum]
      _ ≤ 13 := by
        have : (0 : ℝ) ≤ (8 / 9 : ℝ) ^ (L + 1) := by positivity
        nlinarith
  have hK : 0 ≤ 4 * C / Real.log 2 := by positivity
  calc
    ∑ q ∈ F, (1 : ℝ) / q ≤ _ := h
    _ ≤ 2 * ⌈B⌉₊ + 8 + 4 * C / Real.log 2 * 13 := by
      have := mul_le_mul_of_nonneg_left hsum hK
      linarith
    _ = _ := by ring

/-- The existential form, for the joint check. -/
theorem lopsided_bounded (h : ∃ C B : ℝ, 0 < C ∧ 1 < B ∧ BrunTitchmarsh C B) :
    ∃ K : ℝ, ∀ F : Finset ℕ, (∀ q ∈ F, Lopsided 1 q ∨ Lopsided (-1) q) →
      ∑ q ∈ F, (1 : ℝ) / q ≤ K := by
  classical
  obtain ⟨C, B, hC, hB, hBT⟩ := h
  refine ⟨2 * (2 * ⌈B⌉₊ + 8 + 52 * C / Real.log 2), fun F hF => ?_⟩
  have h1 := lopsided_sum hBT hC.le hB (Or.inl rfl) (F.filter fun q => Lopsided 1 q)
    (fun q hq => (mem_filter.mp hq).2)
  have h2 := lopsided_sum hBT hC.le hB (Or.inr rfl) (F.filter fun q => ¬ Lopsided 1 q)
    (fun q hq => (hF q (mem_filter.mp hq).1).resolve_left (mem_filter.mp hq).2)
  have hsplit := sum_filter_add_sum_filter_not F (fun q => Lopsided 1 q) (fun q => (1 : ℝ) / q)
  linarith

end SignBalance
