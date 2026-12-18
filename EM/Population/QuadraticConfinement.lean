import EM.Population.QuadraticPattern
import EM.Population.CompositeFloor
import EM.Population.ClassInfinitude
import EM.Population.QuadraticStep
import EM.Population.WeakMullin

/-!
# Quadratic confinement of the Euclid–Mullin multipliers is rare

Call an odd prime `q` *confined* if every multiplier after the seed,
`seq 1, seq 2, …`, is a nonzero square modulo `q`. For `q ≡ 7 (mod 8)`
confinement keeps the running product among the squares, which never
contain `-1`, so such a prime is missed forever (`missed`).

Assuming a Brun–Titchmarsh bound, the confined primes up to `2^j`
number at most `32 C 2^j / (j^2 log 2)` (`block`), and the sum of their
reciprocals converges (`summable`). Weak Mullin is therefore a statement
about the missed primes that are not confined (`weakMullin_iff`). Outside
the confined set every prime is selected or sees some multiplier `p`
with `p^((q-1)/2) = -1` (`trichotomy`).

The general statement is `pattern_sum`. Reciprocity moves a pattern of
symbols on the first `k` multipliers to a condition on `q` modulo
`4 seq 1 ⋯ seq k`, which is at most `2^(2^(k+1)+1)` by the tower bound.
Each multiplier halves the admissible classes, and `k = depth j` of
order `log j` is available at height `2^j`. A family of patterns that is
thin among all `2^k` patterns therefore carries a thin set of primes.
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

/-- **A family of patterns on the first `k` multipliers.** Each pattern
accounts for a proportion `2^-k` of the primes, up to the constant of
the Brun–Titchmarsh bound. -/
theorem pattern_count {C B : ℝ} (hBT : BrunTitchmarsh C B) (hC : 0 ≤ C) (hB : 1 < B)
    (k X : ℕ) (Φ : Finset (ℕ → ℤ))
    (hΦ : ∀ σ ∈ Φ, ∀ i ∈ Icc 1 k, σ (seq i) = 1 ∨ σ (seq i) = -1)
    (hX : B ≤ (X : ℝ) / ((4 * ∏ p ∈ mults k, p : ℕ) : ℝ)) (F : Finset ℕ)
    (hF : ∀ q ∈ F, q.Prime ∧ q ≠ 2 ∧ q ≤ X ∧
      ∃ σ ∈ Φ, ∀ i ∈ Icc 1 k, J((seq i : ℤ) | q) = σ (seq i)) :
    (F.card : ℝ) ≤ Φ.card *
      (C * X / (2 ^ k * Real.log ((X : ℝ) / ((4 * ∏ p ∈ mults k, p : ℕ) : ℝ)))) := by
  have hΦ' : ∀ σ ∈ Φ, ∀ p ∈ mults k, σ p = 1 ∨ σ p = -1 := by
    intro σ hσ p hp
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hp
    exact hΦ σ hσ i hi
  have hF' : ∀ q ∈ F, ∃ σ ∈ Φ, q ∈ good (mults k) σ X := by
    intro q hq
    obtain ⟨hp, h2, hX', σ, hσ, hs⟩ := hF q hq
    refine ⟨σ, hσ, ?_⟩
    rw [good, mem_filter, mem_Icc]
    refine ⟨⟨hp.pos, hX'⟩, hp, h2, ?_⟩
    intro p hp'
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hp'
    exact hs i hi
  have h := family_card hBT hC hB (mults k) (mults_spec k) Φ hΦ' X hX F hF'
  rwa [mults_card] at h

/-- The number of multipliers used at height `2^j`. -/
def depth (j : ℕ) : ℕ := Nat.log 2 j - 3

theorem depth_spec {j : ℕ} (hj : 8 ≤ j) : 2 ^ (depth j + 3) ≤ j := by
  have hlog3 : 3 ≤ Nat.log 2 j := Nat.le_log_of_pow_le (by decide) hj
  rw [depth, Nat.sub_add_cancel hlog3]
  exact Nat.pow_log_le_self 2 (by omega)

theorem lt_depth (j : ℕ) : (j : ℝ) < 16 * 2 ^ depth j := by
  have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) j
  have h2 : 2 ^ (Nat.log 2 j + 1) ≤ 16 * 2 ^ depth j := by
    rw [show (16 : ℕ) = 2 ^ 4 by norm_num, ← pow_add]
    apply Nat.pow_le_pow_right (by decide)
    rw [depth]
    omega
  exact_mod_cast h.trans_le h2

/-- At height `2^j` the modulus built from `depth j` multipliers is
below the square root, so the logarithm in the bound is of order `j`. -/
theorem scale {B : ℝ} {j : ℕ} (hj : 8 ≤ j) (hjB : 2 * ⌈B⌉₊ ≤ j) :
    B ≤ ((2 ^ j : ℕ) : ℝ) / ((4 * ∏ p ∈ mults (depth j), p : ℕ) : ℝ) ∧
    (j : ℝ) / 2 * Real.log 2 ≤
      Real.log (((2 ^ j : ℕ) : ℝ) / ((4 * ∏ p ∈ mults (depth j), p : ℕ) : ℝ)) := by
  set k := depth j with hk
  have hk1 : 2 ^ (k + 3) ≤ j := depth_spec hj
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
  refine ⟨hBe.trans hXM, ?_⟩
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  calc
    (j : ℝ) / 2 * Real.log 2 ≤ (e : ℝ) * Real.log 2 := by
      apply mul_le_mul_of_nonneg_right _ hl2.le
      have : (j : ℝ) ≤ 2 * (e : ℝ) := by exact_mod_cast (by omega : j ≤ 2 * e)
      linarith
    _ = Real.log ((2 : ℝ) ^ e) := by rw [Real.log_pow]
    _ ≤ _ := Real.log_le_log (by positivity) hXM

/-- **A family of patterns at height `2^j`.** -/
theorem family_block {C B : ℝ} (hBT : BrunTitchmarsh C B) (hC : 0 ≤ C) (hB : 1 < B)
    (j : ℕ) (hj : 8 ≤ j) (hjB : 2 * ⌈B⌉₊ ≤ j) (Φ : Finset (ℕ → ℤ))
    (hΦ : ∀ σ ∈ Φ, ∀ i ∈ Icc 1 (depth j), σ (seq i) = 1 ∨ σ (seq i) = -1) (F : Finset ℕ)
    (hF : ∀ q ∈ F, q.Prime ∧ q ≠ 2 ∧ q ≤ 2 ^ j ∧
      ∃ σ ∈ Φ, ∀ i ∈ Icc 1 (depth j), J((seq i : ℤ) | q) = σ (seq i)) :
    (F.card : ℝ) ≤ Φ.card * (2 * C * 2 ^ j / (Real.log 2 * j * 2 ^ depth j)) := by
  obtain ⟨hX, hlog⟩ := scale (B := B) hj hjB
  have hcount := pattern_count hBT hC hB (depth j) (2 ^ j) Φ hΦ hX F hF
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hjpos : (0 : ℝ) < j := by exact_mod_cast (by omega : 0 < j)
  refine hcount.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  calc
    C * ((2 ^ j : ℕ) : ℝ) / (2 ^ depth j * Real.log (((2 ^ j : ℕ) : ℝ) /
        ((4 * ∏ p ∈ mults (depth j), p : ℕ) : ℝ)))
        ≤ C * ((2 ^ j : ℕ) : ℝ) / (2 ^ depth j * ((j : ℝ) / 2 * Real.log 2)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_left hlog (by positivity))
    _ = _ := by
      push_cast
      field_simp

/-- **Confined primes up to `2^j`.** The saving over the trivial bound
is a factor of order `j^2`. -/
theorem block {C B : ℝ} (hBT : BrunTitchmarsh C B) (hC : 0 ≤ C) (hB : 1 < B)
    (j : ℕ) (hj : 8 ≤ j) (hjB : 2 * ⌈B⌉₊ ≤ j) (F : Finset ℕ)
    (hF : ∀ q ∈ F, Confined q ∧ q ≤ 2 ^ j) :
    (F.card : ℝ) ≤ 32 * C * 2 ^ j / (Real.log 2 * (j : ℝ) ^ 2) := by
  have h := family_block hBT hC hB j hj hjB {fun _ => 1}
    (fun σ hσ i _ => by rw [mem_singleton.mp hσ]; exact Or.inl rfl) F
    (fun q hq => ⟨(hF q hq).1.1, (hF q hq).1.2.1, (hF q hq).2, fun _ => 1,
      mem_singleton_self _, fun i hi => (hF q hq).1.2.2 i (mem_Icc.mp hi).1⟩)
  rw [card_singleton, Nat.cast_one, one_mul] at h
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hjpos : (0 : ℝ) < j := by exact_mod_cast (by omega : 0 < j)
  have hd := lt_depth j
  apply h.trans
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hpos : 0 ≤ C * 2 ^ j * Real.log 2 * j := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hd.le hpos]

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

/-- **Thin families of sign prefixes carry thin sets of primes.** Give
each height `j` a family `Φ j` of patterns on the first `depth j`
multipliers. The primes `q` in `[2^(j-1), 2^j)` whose symbols follow
some pattern of `Φ j` have reciprocal sum at most the displayed series,
in which `|Φ j| / 2^(depth j)` is the proportion of patterns allowed. -/
theorem pattern_sum {C B : ℝ} (hBT : BrunTitchmarsh C B) (hC : 0 ≤ C) (hB : 1 < B)
    (Φ : ℕ → Finset (ℕ → ℤ))
    (hΦ : ∀ j, ∀ σ ∈ Φ j, ∀ i ∈ Icc 1 (depth j), σ (seq i) = 1 ∨ σ (seq i) = -1)
    (F : Finset ℕ)
    (hF : ∀ q ∈ F, q.Prime ∧ q ≠ 2 ∧ ∃ σ ∈ Φ (Nat.log 2 q + 1),
      ∀ i ∈ Icc 1 (depth (Nat.log 2 q + 1)), J((seq i : ℤ) | q) = σ (seq i)) :
    ∑ q ∈ F, (1 : ℝ) / q ≤ 2 * ⌈B⌉₊ + 8 + 4 * C / Real.log 2 *
      ∑ j ∈ range (F.sup (Nat.log 2) + 1),
        ((Φ (j + 1)).card : ℝ) / (((j : ℝ) + 1) * 2 ^ depth (j + 1)) := by
  classical
  set j0 := 2 * ⌈B⌉₊ + 8 with hj0
  set K := 4 * C / Real.log 2 with hK
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hKnn : 0 ≤ K := by positivity
  set L := F.sup (Nat.log 2) + 1 with hL
  have hmaps : ∀ q ∈ F, Nat.log 2 q ∈ range L := by
    intro q hq
    rw [mem_range, hL]
    exact Nat.lt_succ_of_le (le_sup (f := Nat.log 2) hq)
  have hfibre : ∀ j ∈ range L, ∑ q ∈ F.filter (fun q => Nat.log 2 q = j), (1 : ℝ) / q ≤
      (if j < j0 then 1 else 0) +
        K * (((Φ (j + 1)).card : ℝ) / (((j : ℝ) + 1) * 2 ^ depth (j + 1))) := by
    intro j _
    set G := F.filter (fun q => Nat.log 2 q = j) with hG
    have hGq : ∀ q ∈ G, 2 ^ j ≤ q ∧ q < 2 ^ (j + 1) ∧ q ∈ F ∧ Nat.log 2 q = j := by
      intro q hq
      rw [hG, mem_filter] at hq
      have hq0 : q ≠ 0 := (hF q hq.1).1.ne_zero
      refine ⟨?_, ?_, hq.1, hq.2⟩
      · rw [← hq.2]; exact Nat.pow_log_le_self 2 hq0
      · rw [← hq.2]; exact Nat.lt_pow_succ_log_self (by decide) q
    have hterm : ∑ q ∈ G, (1 : ℝ) / q ≤ G.card * (1 / 2 ^ j) := by
      rw [← nsmul_eq_mul, ← sum_const]
      apply sum_le_sum
      intro q hq
      apply one_div_le_one_div_of_le (by positivity)
      exact_mod_cast (hGq q hq).1
    have htail : 0 ≤ K * (((Φ (j + 1)).card : ℝ) / (((j : ℝ) + 1) * 2 ^ depth (j + 1))) := by
      positivity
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
      linarith
    · rw [ite_eq_right hj, zero_add]
      have hj1 : 8 ≤ j + 1 := by omega
      have hj2 : 2 * ⌈B⌉₊ ≤ j + 1 := by omega
      have hb := family_block hBT hC hB (j + 1) hj1 hj2 (Φ (j + 1)) (hΦ (j + 1)) G
        (fun q hq => by
          obtain ⟨_, hlt, hqF, hlog⟩ := hGq q hq
          obtain ⟨hp, h2, hs⟩ := hF q hqF
          rw [hlog] at hs
          exact ⟨hp, h2, hlt.le, hs⟩)
      calc
        ∑ q ∈ G, (1 : ℝ) / q ≤ G.card * (1 / 2 ^ j) := hterm
        _ ≤ (Φ (j + 1)).card * (2 * C * 2 ^ (j + 1) /
            (Real.log 2 * ((j + 1 : ℕ) : ℝ) * 2 ^ depth (j + 1))) * (1 / 2 ^ j) :=
          mul_le_mul_of_nonneg_right hb (by positivity)
        _ = K * (((Φ (j + 1)).card : ℝ) / (((j : ℝ) + 1) * 2 ^ depth (j + 1))) := by
          rw [hK, pow_succ]
          push_cast
          field_simp
          ring
  calc
    ∑ q ∈ F, (1 : ℝ) / q
        = ∑ j ∈ range L, ∑ q ∈ F.filter (fun q => Nat.log 2 q = j), (1 : ℝ) / q :=
      (sum_fiberwise_of_maps_to hmaps _).symm
    _ ≤ ∑ j ∈ range L, ((if j < j0 then (1 : ℝ) else 0) +
          K * (((Φ (j + 1)).card : ℝ) / (((j : ℝ) + 1) * 2 ^ depth (j + 1)))) :=
      sum_le_sum hfibre
    _ = ∑ j ∈ range L, (if j < j0 then (1 : ℝ) else 0) +
        K * ∑ j ∈ range L, ((Φ (j + 1)).card : ℝ) / (((j : ℝ) + 1) * 2 ^ depth (j + 1)) := by
      rw [sum_add_distrib, mul_sum]
    _ ≤ (j0 : ℝ) + K * ∑ j ∈ range L,
          ((Φ (j + 1)).card : ℝ) / (((j : ℝ) + 1) * 2 ^ depth (j + 1)) := by
      refine add_le_add ?_ le_rfl
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
      have : ((range L).filter fun j => j < j0).card ≤ j0 := by
        calc
          _ ≤ (range j0).card := card_le_card (fun j hj => by
            rw [mem_filter] at hj; exact mem_range.mpr hj.2)
          _ = j0 := card_range j0
      exact_mod_cast this
    _ = _ := by
      rw [hj0]
      push_cast
      ring

/-- **The reciprocals of the confined primes have a bounded sum.** -/
theorem summable {C B : ℝ} (hBT : BrunTitchmarsh C B) (hC : 0 ≤ C) (hB : 1 < B) :
    ∀ F : Finset ℕ, (∀ q ∈ F, Confined q) →
      ∑ q ∈ F, (1 : ℝ) / q ≤ 2 * ⌈B⌉₊ + 8 + 128 * C / Real.log 2 := by
  intro F hF
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h := pattern_sum hBT hC hB (fun _ => {fun _ => 1})
    (fun _ σ hσ i _ => by rw [mem_singleton.mp hσ]; exact Or.inl rfl) F
    (fun q hq => ⟨(hF q hq).1, (hF q hq).2.1, fun _ => 1, mem_singleton_self _,
      fun i hi => (hF q hq).2.2 i (mem_Icc.mp hi).1⟩)
  have hsum : ∑ j ∈ range (F.sup (Nat.log 2) + 1),
      (((({fun _ => 1} : Finset (ℕ → ℤ)).card : ℕ) : ℝ)) /
        (((j : ℝ) + 1) * 2 ^ depth (j + 1)) ≤ 32 := by
    calc
      _ ≤ ∑ j ∈ range (F.sup (Nat.log 2) + 1), 16 * (1 / ((j : ℝ) + 1) ^ 2) := by
        apply sum_le_sum
        intro j _
        have hd := lt_depth (j + 1)
        have hj : (0 : ℝ) < (j : ℝ) + 1 := by positivity
        rw [card_singleton, Nat.cast_one, mul_one_div,
          div_le_div_iff₀ (by positivity) (by positivity)]
        push_cast at hd
        nlinarith
      _ = 16 * ∑ j ∈ range (F.sup (Nat.log 2) + 1), 1 / ((j : ℝ) + 1) ^ 2 := by
        rw [mul_sum]
      _ ≤ 16 * 2 := mul_le_mul_of_nonneg_left (inv_sq_sum _) (by norm_num)
      _ = 32 := by norm_num
  have hK : 0 ≤ 4 * C / Real.log 2 := by positivity
  calc
    ∑ q ∈ F, (1 : ℝ) / q ≤ _ := h
    _ ≤ 2 * ⌈B⌉₊ + 8 + 4 * C / Real.log 2 * 32 := by
      have := mul_le_mul_of_nonneg_left hsum hK
      linarith
    _ = _ := by ring

/-- The same conclusion from the existential form of the input, as
proved in the OpenAI library. -/
theorem summable_of_exists
    (h : ∃ C B : ℝ, 0 < C ∧ 1 < B ∧ BrunTitchmarsh C B) :
    ∃ K : ℝ, ∀ F : Finset ℕ, (∀ q ∈ F, Confined q) → ∑ q ∈ F, (1 : ℝ) / q ≤ K := by
  obtain ⟨C, B, hC, hB, hBT⟩ := h
  exact ⟨_, summable hBT hC.le hB⟩

/-- The confined primes form a set with summable reciprocals, in the
form used for Weak Mullin. -/
theorem summable_indicator (h : ∃ C B : ℝ, 0 < C ∧ 1 < B ∧ BrunTitchmarsh C B) :
    Summable (Set.indicator {q | Confined q} (fun n : ℕ => (1 : ℝ) / n)) := by
  classical
  obtain ⟨K, hK⟩ := summable_of_exists h
  apply summable_of_sum_le (c := K)
  · intro n
    exact Set.indicator_nonneg (fun _ _ => by positivity) n
  · intro u
    rw [sum_indicator_eq_sum_filter]
    exact hK _ fun q hq => (mem_filter.mp hq).2

/-- **Confined primes can be discarded in Weak Mullin.** The reciprocal
sum of the missed primes converges if and only if it converges over
the missed primes at which some multiplier is not a nonzero square. -/
theorem weakMullin_iff (h : ∃ C B : ℝ, 0 < C ∧ 1 < B ∧ BrunTitchmarsh C B) :
    WeakMullin ↔ Summable
      (Set.indicator (MissingPrimes \ {q | Confined q}) (fun n : ℕ => (1 : ℝ) / n)) := by
  classical
  have hc := summable_indicator h
  have hpoint : ∀ n : ℕ, 0 ≤ (1 : ℝ) / n := fun n => by positivity
  constructor
  · intro hw
    apply Summable.of_nonneg_of_le (fun n => Set.indicator_nonneg (fun m _ => hpoint m) n) _ hw
    intro n
    exact Set.indicator_le_indicator_of_subset (fun _ hx => hx.1) (fun m => hpoint m) n
  · intro hd
    apply Summable.of_nonneg_of_le (fun n => Set.indicator_nonneg (fun m _ => hpoint m) n) _
      (hd.add hc)
    intro n
    by_cases hm : n ∈ MissingPrimes
    · by_cases hn : Confined n
      · rw [Set.indicator_of_mem hm, Set.indicator_of_notMem (fun hx => hx.2 hn),
          Set.indicator_of_mem (show n ∈ {q | Confined q} from hn), zero_add]
      · rw [Set.indicator_of_mem hm,
          Set.indicator_of_mem (show n ∈ MissingPrimes \ {q | Confined q} from ⟨hm, hn⟩)]
        have := Set.indicator_nonneg (s := {q | Confined q}) (fun m _ => hpoint m) n
        linarith
    · rw [Set.indicator_of_notMem hm]
      exact add_nonneg (Set.indicator_nonneg (fun m _ => hpoint m) n)
        (Set.indicator_nonneg (fun m _ => hpoint m) n)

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

/-! ### Square classes of Euclid numbers

The same count for symbols of the Euclid numbers `prod n + 1` would
need their square classes to be independent. Two Euclid numbers can
share a prime, since a discarded factor may return. The only possible
dependencies are located by the selected prime of the earliest stage. -/

/-- **A square product of Euclid numbers forces an even valuation.**
If the Euclid numbers with indices in `T` multiply to a square, the
prime selected at the earliest stage of `T` divides its own Euclid
number to an even power. -/
theorem even_valuation {T : Finset ℕ} (hT : T.Nonempty)
    (hsq : IsSquare (∏ n ∈ T, (prod n + 1))) :
    Even ((prod (T.min' hT) + 1).factorization (seq (T.min' hT + 1))) := by
  classical
  set a := T.min' hT with ha
  set p := seq (a + 1) with hp
  have hpp : p.Prime := seq_nat_prime _
  have hrest : ¬ p ∣ ∏ n ∈ T.erase a, (prod n + 1) := by
    apply (Nat.Prime.coprime_iff_not_dvd hpp).mp
    apply Nat.Coprime.prod_right
    intro n hn
    apply (Nat.Prime.coprime_iff_not_dvd hpp).mpr
    intro hdiv
    have hlt : a < n :=
      lt_of_le_of_ne (min'_le T n (mem_of_mem_erase hn)) (Ne.symm (ne_of_mem_erase hn))
    have hdvd : p ∣ prod n := seq_dvd_prod (a + 1) n hlt
    have h1 : p ∣ 1 := (Nat.dvd_add_right hdvd).mp hdiv
    exact hpp.one_lt.ne' (Nat.dvd_one.mp h1)
  have hfac : (∏ n ∈ T, (prod n + 1)).factorization p = (prod a + 1).factorization p := by
    rw [← mul_prod_erase T _ (min'_mem T hT),
      Nat.factorization_mul (Nat.succ_ne_zero _)
        (Finset.prod_pos fun n _ => Nat.succ_pos _).ne',
      Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hrest, add_zero]
  obtain ⟨r, hr⟩ := hsq
  have hr0 : r ≠ 0 := by
    rintro rfl
    have hpos : 0 < ∏ n ∈ T, (prod n + 1) := Finset.prod_pos fun n _ => Nat.succ_pos _
    omega
  rw [← hfac, hr, Nat.factorization_mul hr0 hr0]
  exact ⟨r.factorization p, rfl⟩

/-- **A square product has an even number of factors.** Every Euclid
number is `3` modulo `4`. -/
theorem even_card {T : Finset ℕ} (hsq : IsSquare (∏ n ∈ T, (prod n + 1))) : Even T.card := by
  by_contra hodd
  obtain ⟨m, hm⟩ := Nat.not_even_iff_odd.mp hodd
  have h3 : (∏ n ∈ T, (prod n + 1)) % 4 = 3 := by
    rw [Finset.prod_nat_mod, Finset.prod_congr rfl (fun n _ => euclid_mod_four n),
      Finset.prod_const, hm, pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod]
    norm_num
  obtain ⟨r, hr⟩ := hsq
  rw [hr, Nat.mul_mod] at h3
  have := Nat.mod_lt r (by decide : 0 < 4)
  interval_cases h : r % 4 <;> simp at h3

end QuadraticConfinement
