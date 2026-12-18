import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.ChineseRemainder

/-!
# Primes with a prescribed pattern of quadratic symbols

Fix distinct odd primes `p ∈ S` and signs `σ p = ±1`. Quadratic
reciprocity turns the conditions `(p/q) = σ p` on a prime `q` into
a condition on `q` modulo `M = 4 ∏ p`. The Chinese remainder theorem
shows that exactly a proportion `2^{-|S|}` of the reduced residues
qualifies. A Brun–Titchmarsh bound in each class then gives

  `#{q ≤ X : (p/q) = σ p for all p ∈ S} ≤ C X / (2^{|S|} log (X/M))`.

The Brun–Titchmarsh inequality is an explicit hypothesis with the
shape of `OAI.Erdos970.ErdosPrimeInputs.BrunTitchmarshUpper.finite_prime_set_upper`
in the OpenAI mathematics library. This file needs Mathlib alone.
-/

open Finset
open scoped NumberTheorySymbols

namespace QuadraticPattern

/-- The Brun–Titchmarsh upper bound for primes of one residue class in
an interval, with constants `C` and `B`. -/
def BrunTitchmarsh (C B : ℝ) : Prop :=
  ∀ (x H : ℝ) (q : ℕ) (r : ℤ) (P : Finset ℕ), 0 < q → B ≤ H / q →
    (∀ p ∈ P, p.Prime ∧ x < (p : ℝ) ∧ (p : ℝ) ≤ x + H ∧ Int.ModEq (q : ℤ) (p : ℤ) r) →
    (P.card : ℝ) ≤ C * H / ((q.totient : ℝ) * Real.log (H / q))

/-! ### Half of the residues carry each sign -/

theorem sum_symbol {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    ∑ b ∈ range p, J((b : ℤ) | p) = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have h := quadraticChar_sum_zero (F := ZMod p) (by rw [ZMod.ringChar_zmod_n]; exact hp2)
  rw [← h]
  refine Finset.sum_nbij' (fun b : ℕ => (b : ZMod p)) (fun a => a.val) ?_ ?_ ?_ ?_ ?_
  · intro b _; exact mem_univ _
  · intro a _; exact mem_range.mpr (ZMod.val_lt a)
  · intro b hb; exact ZMod.val_cast_of_lt (mem_range.mp hb)
  · intro a _; exact ZMod.natCast_zmod_val a
  · intro b _
    rw [← jacobiSym.legendreSym.to_jacobiSym, legendreSym, Int.cast_natCast]

theorem half_card {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {τ : ℤ} (hτ : τ = 1 ∨ τ = -1) :
    ((range p).filter fun b : ℕ => J((b : ℤ) | p) = τ).card ≤ (p - 1) / 2 := by
  set a := ((range p).filter fun b : ℕ => J((b : ℤ) | p) = 1).card with ha
  set c := ((range p).filter fun b : ℕ => J((b : ℤ) | p) = -1).card with hc
  have hsum := sum_symbol hp hp2
  have hsplit : ∑ b ∈ range p, J((b : ℤ) | p) = (a : ℤ) - c := by
    rw [ha, hc, card_filter, card_filter, Nat.cast_sum, Nat.cast_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro b _
    rcases jacobiSym.trichotomy (b : ℤ) p with h | h | h <;> rw [h] <;> norm_num
  have heq : a = c := by omega
  have hdisj : Disjoint ((range p).filter fun b : ℕ => J((b : ℤ) | p) = 1)
      ((range p).filter fun b : ℕ => J((b : ℤ) | p) = -1) := by
    rw [disjoint_filter]
    intro b _ h1 h2
    rw [h1] at h2
    norm_num at h2
  have hsub : ((range p).filter fun b : ℕ => J((b : ℤ) | p) = 1) ∪
      ((range p).filter fun b : ℕ => J((b : ℤ) | p) = -1) ⊆ (range p).erase 0 := by
    intro b hb
    rw [mem_union, mem_filter, mem_filter] at hb
    rw [mem_erase]
    refine ⟨?_, by tauto⟩
    rintro rfl
    have h0 : J(((0 : ℕ) : ℤ) | p) = 0 := by
      rw [Nat.cast_zero]
      exact jacobiSym.zero_left hp.one_lt
    rcases hb with hb | hb <;> rw [h0] at hb <;> norm_num at hb
  have hcard := card_le_card hsub
  rw [card_union_of_disjoint hdisj, card_erase_of_mem (mem_range.mpr hp.pos), card_range,
    ← ha, ← hc] at hcard
  rcases hτ with rfl | rfl
  · rw [← ha]; omega
  · rw [← hc]; omega

/-! ### Counting residues modulo the product -/

/-- The product of `(p-1)/2` over the chosen primes. -/
def halfProd (S : Finset ℕ) : ℕ := ∏ p ∈ S, (p - 1) / 2

/-- Residues modulo `m ∏ p` in one class modulo `m` with prescribed
symbols at every `p ∈ S`. -/
def classes (m c : ℕ) (S : Finset ℕ) (τ : ℕ → ℤ) : Finset ℕ :=
  (range (m * ∏ p ∈ S, p)).filter fun r => r % m = c ∧ ∀ p ∈ S, J((r : ℤ) | p) = τ p

theorem symbol_mod {r N p : ℕ} (h : p ∣ N) : J(((r % N : ℕ) : ℤ) | p) = J((r : ℤ) | p) := by
  rw [jacobiSym.mod_left, jacobiSym.mod_left (r : ℤ)]
  congr 1
  have : ((r % N : ℕ) : ℤ) % (p : ℤ) = (r : ℤ) % (p : ℤ) := by
    exact_mod_cast Nat.mod_mod_of_dvd r h
  exact this

theorem classes_card {m : ℕ} (hm : 0 < m) (c : ℕ) (τ : ℕ → ℤ) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ m.Coprime p) (hτ : ∀ p ∈ S, τ p = 1 ∨ τ p = -1) :
    (classes m c S τ).card ≤ halfProd S := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      have : classes m c ∅ τ ⊆ {c} := by
        intro r hr
        rw [classes, mem_filter, mem_range, prod_empty, mul_one] at hr
        rw [mem_singleton, ← hr.2.1]
        exact (Nat.mod_eq_of_lt hr.1).symm
      simpa [halfProd] using card_le_card this
  | insert p S hpS ih =>
      have hS' : ∀ t ∈ S, t.Prime ∧ t ≠ 2 ∧ m.Coprime t :=
        fun t ht => hS t (mem_insert_of_mem ht)
      have hτ' : ∀ t ∈ S, τ t = 1 ∨ τ t = -1 := fun t ht => hτ t (mem_insert_of_mem ht)
      obtain ⟨hp, hp2, hmp⟩ := hS p (mem_insert_self p S)
      set N := m * ∏ t ∈ S, t with hN
      have hcop : N.Coprime p := by
        apply Nat.Coprime.mul_left hmp
        apply Nat.Coprime.prod_left
        intro t ht
        exact (Nat.coprime_primes (hS' t ht).1 hp).mpr (fun h => hpS (h ▸ ht))
      have hprod : m * ∏ t ∈ insert p S, t = N * p := by
        rw [prod_insert hpS, hN]; ring
      have hmaps : Set.MapsTo (fun r : ℕ => (r % N, r % p)) (classes m c (insert p S) τ)
          ((classes m c S τ) ×ˢ ((range p).filter fun b : ℕ => J((b : ℤ) | p) = τ p) :
            Finset (ℕ × ℕ)) := by
        intro r hr
        rw [mem_coe, classes, mem_filter, mem_range] at hr
        obtain ⟨hr1, hr2, hr3⟩ := hr
        have hNpos : 0 < N := Nat.mul_pos hm (Finset.prod_pos fun t ht => (hS' t ht).1.pos)
        rw [mem_coe, mem_product, mem_filter, mem_range, classes, mem_filter, mem_range]
        refine ⟨⟨Nat.mod_lt _ hNpos, ?_, ?_⟩, Nat.mod_lt _ hp.pos, ?_⟩
        · rw [Nat.mod_mod_of_dvd r (Dvd.intro _ rfl)]; exact hr2
        · intro t ht
          rw [symbol_mod (Dvd.dvd.mul_left (dvd_prod_of_mem _ ht) m)]
          exact hr3 t (mem_insert_of_mem ht)
        · rw [symbol_mod dvd_rfl]
          exact hr3 p (mem_insert_self p S)
      have hinj : Set.InjOn (fun r : ℕ => (r % N, r % p)) (classes m c (insert p S) τ) := by
        intro r hr s hs h
        rw [mem_coe, classes, mem_filter, mem_range, hprod] at hr hs
        simp only [Prod.mk.injEq] at h
        have hmod : r ≡ s [MOD N * p] :=
          (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨h.1, h.2⟩
        exact Nat.ModEq.eq_of_lt_of_lt hmod hr.1 hs.1
      calc
        _ ≤ ((classes m c S τ) ×ˢ
            ((range p).filter fun b : ℕ => J((b : ℤ) | p) = τ p)).card :=
          card_le_card_of_injOn _ hmaps hinj
        _ = (classes m c S τ).card *
            ((range p).filter fun b : ℕ => J((b : ℤ) | p) = τ p).card := card_product _ _
        _ ≤ halfProd S * ((p - 1) / 2) :=
          Nat.mul_le_mul (ih hS' hτ') (half_card hp hp2 (hτ p (mem_insert_self p S)))
        _ = halfProd (insert p S) := by
          rw [halfProd, halfProd, prod_insert hpS, mul_comm]

theorem totient_modulus (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2) :
    (4 * ∏ p ∈ S, p).totient = 2 * 2 ^ S.card * halfProd S := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [halfProd, show (4 : ℕ).totient = 2 by decide]
  | insert p S hpS ih =>
      have hS' : ∀ t ∈ S, t.Prime ∧ t ≠ 2 := fun t ht => hS t (mem_insert_of_mem ht)
      obtain ⟨hp, hp2⟩ := hS p (mem_insert_self p S)
      have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
      have hcop : (4 * ∏ t ∈ S, t).Coprime p := by
        apply Nat.Coprime.mul_left
        · have : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp).mpr (Ne.symm hp2)
          exact Nat.Coprime.pow_left 2 this
        · apply Nat.Coprime.prod_left
          intro t ht
          exact (Nat.coprime_primes (hS' t ht).1 hp).mpr (fun h => hpS (h ▸ ht))
      have hhalf : p - 1 = 2 * ((p - 1) / 2) := by omega
      rw [prod_insert hpS, show 4 * (p * ∏ t ∈ S, t) = (4 * ∏ t ∈ S, t) * p by ring,
        Nat.totient_mul hcop, ih hS', Nat.totient_prime hp, card_insert_of_notMem hpS,
        halfProd, halfProd, prod_insert hpS]
      rw [hhalf, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
      ring

theorem halfProd_pos (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2) : 0 < halfProd S := by
  apply Finset.prod_pos
  intro p hp
  have h2 := (hS p hp).1.two_le
  have := (hS p hp).2
  omega

/-! ### Reciprocity -/

/-- The sign carried to the other side by quadratic reciprocity,
for `q` in the class `c` modulo 4. -/
def flip (σ : ℕ → ℤ) (c p : ℕ) : ℤ := if c = 3 ∧ p % 4 = 3 then -σ p else σ p

theorem flip_sign {σ : ℕ → ℤ} {p : ℕ} (c : ℕ) (h : σ p = 1 ∨ σ p = -1) :
    flip σ c p = 1 ∨ flip σ c p = -1 := by
  unfold flip
  split_ifs <;> rcases h with h | h <;> rw [h] <;> norm_num

theorem reciprocal {σ : ℕ → ℤ} {p q : ℕ} (hp : p % 2 = 1) (hq : q % 2 = 1)
    (h : J((p : ℤ) | q) = σ p) : J((q : ℤ) | p) = flip σ (q % 4) p := by
  unfold flip
  have hq4 : q % 4 = 1 ∨ q % 4 = 3 := by omega
  have hp4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
  rcases hq4 with hq4 | hq4
  · rw [ite_eq_right (by omega), ← h]
    exact jacobiSym.quadratic_reciprocity_one_mod_four hq4 (Nat.odd_iff.mpr hp)
  · rcases hp4 with hp4 | hp4
    · rw [ite_eq_right (by omega), ← h]
      exact (jacobiSym.quadratic_reciprocity_one_mod_four hp4 (Nat.odd_iff.mpr hq)).symm
    · rw [ite_eq_left ⟨hq4, hp4⟩, ← h]
      exact jacobiSym.quadratic_reciprocity_three_mod_four hq4 hp4

/-! ### The count -/

/-- Odd primes up to `X` whose symbols against the members of `S`
follow the pattern `σ`. -/
def good (S : Finset ℕ) (σ : ℕ → ℤ) (X : ℕ) : Finset ℕ :=
  (Icc 1 X).filter fun q => q.Prime ∧ q ≠ 2 ∧ ∀ p ∈ S, J((p : ℤ) | q) = σ p

theorem good_card {C B : ℝ} (hBT : BrunTitchmarsh C B) (hC : 0 ≤ C) (hB : 1 < B)
    (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2) (σ : ℕ → ℤ)
    (hσ : ∀ p ∈ S, σ p = 1 ∨ σ p = -1) (X : ℕ)
    (hX : B ≤ (X : ℝ) / ((4 * ∏ p ∈ S, p : ℕ) : ℝ)) :
    ((good S σ X).card : ℝ) ≤
      C * X / (2 ^ S.card * Real.log ((X : ℝ) / ((4 * ∏ p ∈ S, p : ℕ) : ℝ))) := by
  classical
  set M := 4 * ∏ p ∈ S, p with hM
  have hMpos : 0 < M := Nat.mul_pos (by decide) (Finset.prod_pos fun t ht => (hS t ht).1.pos)
  have hlog : 0 < Real.log ((X : ℝ) / (M : ℝ)) := Real.log_pos (hB.trans_le hX)
  have hS4 : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ Nat.Coprime 4 p := by
    intro p hp
    refine ⟨(hS p hp).1, (hS p hp).2, ?_⟩
    have : Nat.Coprime 2 p :=
      (Nat.coprime_primes Nat.prime_two (hS p hp).1).mpr (Ne.symm (hS p hp).2)
    exact Nat.Coprime.pow_left 2 this
  set T := classes 4 1 S (flip σ 1) ∪ classes 4 3 S (flip σ 3) with hT
  have hTcard : T.card ≤ 2 * halfProd S := by
    have h1 := classes_card (by decide : 0 < 4) 1 (flip σ 1) S hS4
      (fun p hp => flip_sign 1 (hσ p hp))
    have h3 := classes_card (by decide : 0 < 4) 3 (flip σ 3) S hS4
      (fun p hp => flip_sign 3 (hσ p hp))
    have := card_union_le (classes 4 1 S (flip σ 1)) (classes 4 3 S (flip σ 3))
    rw [hT]
    omega
  have hmaps : Set.MapsTo (fun q : ℕ => q % M) (good S σ X) T := by
    intro q hq
    rw [mem_coe, good, mem_filter] at hq
    obtain ⟨_, hqp, hq2, hsym⟩ := hq
    have hodd : q % 2 = 1 := hqp.eq_two_or_odd.resolve_left hq2
    have hmem : ∀ c, q % 4 = c → q % M ∈ classes 4 c S (flip σ c) := by
      intro c hc
      rw [classes, mem_filter, mem_range]
      refine ⟨Nat.mod_lt _ hMpos, ?_, ?_⟩
      · rw [Nat.mod_mod_of_dvd q (Dvd.intro _ rfl)]; exact hc
      · intro p hp
        rw [symbol_mod (Dvd.dvd.mul_left (dvd_prod_of_mem _ hp) 4), ← hc]
        exact reciprocal ((hS p hp).1.eq_two_or_odd.resolve_left (hS p hp).2) hodd (hsym p hp)
    have h4 : q % 4 = 1 ∨ q % 4 = 3 := by omega
    rw [mem_coe, hT, mem_union]
    rcases h4 with h | h
    · exact Or.inl (hmem 1 h)
    · exact Or.inr (hmem 3 h)
  have hfib : ∀ r ∈ T, (((good S σ X).filter fun q => q % M = r).card : ℝ) ≤
      C * X / ((M.totient : ℝ) * Real.log ((X : ℝ) / (M : ℝ))) := by
    intro r _
    apply hBT 0 X M r _ hMpos hX
    intro q hq
    rw [mem_filter, good, mem_filter, mem_Icc] at hq
    obtain ⟨⟨⟨hq1, hqX⟩, hqp, _⟩, hqr⟩ := hq
    refine ⟨hqp, by exact_mod_cast hq1, by rw [zero_add]; exact_mod_cast hqX, ?_⟩
    rw [← hqr]
    exact (Int.mod_modEq _ _).symm.trans (by rw [Int.natCast_mod])
  have hφ : (M.totient : ℝ) = 2 * 2 ^ S.card * halfProd S := by
    rw [hM, totient_modulus S hS]; push_cast; ring
  have hD : (0 : ℝ) < halfProd S := by exact_mod_cast halfProd_pos S hS
  calc
    ((good S σ X).card : ℝ)
        = ∑ r ∈ T, (((good S σ X).filter fun q => q % M = r).card : ℝ) := by
      rw [card_eq_sum_card_fiberwise hmaps]; push_cast; rfl
    _ ≤ ∑ _r ∈ T, C * X / ((M.totient : ℝ) * Real.log ((X : ℝ) / (M : ℝ))) :=
      sum_le_sum hfib
    _ = T.card * (C * X / ((M.totient : ℝ) * Real.log ((X : ℝ) / (M : ℝ)))) := by
      rw [sum_const, nsmul_eq_mul]
    _ ≤ (2 * halfProd S : ℝ) *
        (C * X / ((M.totient : ℝ) * Real.log ((X : ℝ) / (M : ℝ)))) := by
      apply mul_le_mul_of_nonneg_right (by exact_mod_cast hTcard)
      rw [hφ]
      positivity
    _ = _ := by
      rw [hφ]
      field_simp

/-- **A family of patterns.** Primes matching some pattern of `Φ` are
at most `|Φ|` times as many as for a single pattern. -/
theorem family_card {C B : ℝ} (hBT : BrunTitchmarsh C B) (hC : 0 ≤ C) (hB : 1 < B)
    (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2) (Φ : Finset (ℕ → ℤ))
    (hΦ : ∀ σ ∈ Φ, ∀ p ∈ S, σ p = 1 ∨ σ p = -1) (X : ℕ)
    (hX : B ≤ (X : ℝ) / ((4 * ∏ p ∈ S, p : ℕ) : ℝ)) (F : Finset ℕ)
    (hF : ∀ q ∈ F, ∃ σ ∈ Φ, q ∈ good S σ X) :
    (F.card : ℝ) ≤ Φ.card *
      (C * X / (2 ^ S.card * Real.log ((X : ℝ) / ((4 * ∏ p ∈ S, p : ℕ) : ℝ)))) := by
  classical
  have hsub : F ⊆ Φ.biUnion fun σ => good S σ X := by
    intro q hq
    obtain ⟨σ, hσ, hq'⟩ := hF q hq
    exact mem_biUnion.mpr ⟨σ, hσ, hq'⟩
  calc
    (F.card : ℝ) ≤ ((Φ.biUnion fun σ => good S σ X).card : ℝ) := by
      exact_mod_cast card_le_card hsub
    _ ≤ ∑ σ ∈ Φ, ((good S σ X).card : ℝ) := by exact_mod_cast card_biUnion_le
    _ ≤ ∑ _σ ∈ Φ, C * X / (2 ^ S.card * Real.log ((X : ℝ) / ((4 * ∏ p ∈ S, p : ℕ) : ℝ))) :=
      sum_le_sum fun σ hσ => good_card hBT hC hB S hS σ (hΦ σ hσ) X hX
    _ = _ := by rw [sum_const, nsmul_eq_mul]

end QuadraticPattern
