module

public import Mathlib.Data.Nat.Prime.Defs
import all OAI.NumberTheory.Beal.Cyclic.DegreeSixBound
import OAI.NumberTheory.Beal.Cyclic.Bridge
import OAI.NumberTheory.Beal.Cyclic.LocalEstimate
import OAI.NumberTheory.Beal.SpectralBound.Inequality
import OAI.NumberTheory.Beal.Cyclic.PrimeSum
import OAI.NumberTheory.Beal.Jets.Peel
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import OAI.NumberTheory.Beal.Numerics

/-!
Adapted from OpenAI math, commit d8a83e95f2784780115951f4e26343f0de305676,
lean/OAI/NumberTheory/Beal/Cyclic/DegreeSixBound.lean (Apache-2.0, see ../../LICENSE).
This version permits an arbitrary third summand by bounding its local losses
in terms of its logarithm. Run in the source project's Lean 4.34.1 environment.
-/

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Cyclic.MullinGap
open Shape DegreeSix Real

variable {A J C a b : ℕ} {i j : ℝ} {p : Nat.Primes}

private lemma pad_nonneg {z : PadicAlgCl p.val} (hz : VBound p.val z 0) :
    0 ≤ padVal z := by
  have hn : ‖z‖ ≤ 1 := by simpa [VBound] using hz
  have hp : (1:ℝ) ≤ p.val := by exact_mod_cast p.property.one_le
  exact div_nonneg (neg_nonneg.mpr (log_nonpos (norm_nonneg _) hn)) (log_nonneg hp)

/-- If both entries have jet bound -w at height zero, the cost of the
inactive test is at most 2/3 of the valuation of their product plus w. -/
private lemma unmarked {r t : PadicAlgCl p.val} {m : ℝ}
    (hr : JBound r 0 (-w p)) (ht : JBound t 0 (-w p))
    (hm : VExact p.val (r*t) m) :
    hex.Local p 4 (r/t) (-(2/3)*m - w p - hex.vd p.val - hex.padMin r t) ∧
    hex.padMin r t ≤ m/3 := by
  have hz := mul_ne_zero_iff.mp hm.ne
  let α := padVal r
  let β := padVal t
  have ha : 0 ≤ α := pad_nonneg hr.val
  have hb : 0 ≤ β := pad_nonneg ht.val
  have va : VExact p.val r α := vExact_padVal hz.1
  have vb : VExact p.val t β := vExact_padVal hz.2
  have hab := (va.mul vb).unique hm
  let D := max α β + w p
  have hd : 0 ≤ D := add_nonneg (le_max_of_le_left ha) (w_bounds p).1
  have ja : JExact r α (α-D) := (hr.exact va).mono (by unfold D; linarith [le_max_left α β])
  have jb : JExact t β (β-D) := (ht.exact vb).mono (by unfold D; linarith [le_max_right α β])
  rw [padMin, va.padVal, vb.padVal, show (hex.n : ℝ) = 3 by norm_num [n]]
  constructor
  · apply Local.inactive (ja.div_loss jb) hd
    rw [wild_hex, show (hex.n : ℝ) = 3 by norm_num [n]]
    unfold D
    rcases le_total α β with h|h
    · rw [min_eq_left h, max_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]
      exact le_min (by linarith [(w_bounds p).1]) (by linarith)
    · rw [min_eq_right h, max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]
      exact le_min (by linarith [(w_bounds p).1]) (by linarith)
  · linarith [min_le_left α β, min_le_right α β]

variable {x y : PadicAlgCl p.val} {X Y : ℤ}

private lemma charged (h : PrimitiveSum A J C) (hi : ShortWeight a i) (hj : LongWeight b j)
    (fa : Full a A) (fj : Full b J)
    (hX : X.natAbs = A) (hY : Y.natAbs = J) (hd : Y-X = C)
    (hx : x^2 = X) (hy : y^2 = Y) :
    hex.Local p 4 ((y+x)/(y-x))
      (i * A.factorization p.val + j * J.factorization p.val -
        2/3 * C.factorization p.val - w p - hex.vd p.val - hex.padMin (y+x) (y-x)) ∧
    hex.padMin (y+x) (y-x) ≤ (C.factorization p.val : ℝ)/3 := by
  have hs := short hi
  have hl := long hj
  have ha := input hX h.a_pos fa hs.1 hx
  have hb := input hY h.b_pos fj hl.1 hy
  have hc := int_exact p (X := Y-X) (by omega) h.c_pos
  rw [Int.cast_sub, ← hy, ← hx, sq_sub_sq] at hc
  have zero {N K : ℕ} (hK : p.val ∣ K) (hp : K.Coprime N) : N.factorization p.val = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    intro hn
    exact p.property.not_dvd_one (hp.gcd_eq_one ▸ Nat.dvd_gcd hK hn)
  by_cases pc : p.val ∣ C
  · rw [zero pc h.ac.symm, zero pc h.bc.symm, Nat.cast_zero, mul_zero, mul_zero, add_zero,
      zero_sub, ← neg_mul]
    exact unmarked (hb.bound.add ha.bound) (hb.bound.sub ha.bound) hc.val
  rw [Nat.factorization_eq_zero_of_not_dvd pc, Nat.cast_zero] at hc ⊢
  rw [mul_zero, sub_zero]
  have ht' := hb.bound.sub ha.bound
  obtain ⟨hr, ht⟩ := unit_factors hc.val (hb.bound.add ha.bound).val ht'.val
  have H : At p (y+x) (y-x) (i*A.factorization p.val + j*J.factorization p.val) := by
    have ht'' := ht'.exact ht
    -- Express the discrepancy from 1: suffices for both the short flag and unmarked case.
    have near := ha.two_div ht''
    rw [show 2*x/(y-x) = (y+x)/(y-x) - 1 by field_simp [ht.ne]; ring] at near
    by_cases pa : p.val ∣ A
    · rw [zero pa h.ab, Nat.cast_zero, mul_zero, add_zero]
      exact active hs (by exact_mod_cast fa _ p.property pa)
        (near.mono le_rfl (le_max_right ..)) hr ht
    by_cases pj : p.val ∣ J
    · rw [zero pj h.ab.symm, Nat.cast_zero, mul_zero, zero_add]
      apply active hl (by exact_mod_cast fj _ p.property pj) _ hr ht
      change JBound ((y+x)/(y-x) - -1) _ _
      rw [show (y+x)/(y-x) - -1 = 2*y/(y-x) by field_simp [ht.ne]; ring]
      exact (hb.two_div ht'').mono le_rfl (le_max_right ..)
    rw [Nat.factorization_eq_zero_of_not_dvd pa, Nat.cast_zero] at near ⊢
    rw [Nat.factorization_eq_zero_of_not_dvd pj, Nat.cast_zero, mul_zero, mul_zero, zero_add]
    apply inactive _ hr ht (le_refl (0:ℝ)) (by simp) (by simp) (by simpa using (w_bounds p).1)
    norm_num at near
    have jet := near.add JExact.one.bound
    rw [sub_add_cancel] at jet
    rw [sub_zero, sub_zero]
    exact jet.exact (by simpa using hr.div ht)
  refine ⟨H.1.mono (by linarith [(w_bounds p).1]), ?_⟩
  rw [padMin, hr.padVal, ht.padVal, min_self, mul_zero, zero_div]

private theorem weighted (h : PrimitiveSum A J C) (hi : ShortWeight a i) (hj : LongWeight b j)
    (fa : Full a A) (fj : Full b J) (height : 30 + log C ≤ logHt A J C) :
    i * log A + j * log J ≤ logHt A J C / 3 + 2.333 + (2/3)*log C + log 2 := by
  have hg := global_of_spectral @Spectral.inequality localBridge
  obtain ⟨X, Y, hX, hY, hd⟩ := signed h
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq (X:Qbar) (show 0 < 2 by decide)
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (Y:Qbar) (show 0 < 2 by decide)
  obtain ⟨ω, hω⟩ := hex.exists_root Qbar
  obtain ⟨R, card, mem, stable, avoid⟩ :=
    envelope ω hx hy (by have := h.a_pos; omega) (by have := h.b_pos; omega)
      (by have := h.c_pos; omega)
  let g (p : Nat.Primes) := i * A.factorization p.val + j * J.factorization p.val -
    2/3 * C.factorization p.val - w p - hex.vd p.val
  let cost (p : Nat.Primes) := (C.factorization p.val : ℝ) / 3
  have hs : HasPrimeSum g (i*log A + j*log J - 2/3*log C - log 2 - log 3 / 2) :=
    (((((HasPrimeSum.factorization A).const_mul i).add
      ((HasPrimeSum.factorization J).const_mul j)).sub
        ((HasPrimeSum.factorization C).const_mul (2/3))).sub HasPrimeSum.two).sub
          (HasPrimeSum.three.div_const 2)
  have hc : HasPrimeSum cost (log C / 3) := (HasPrimeSum.factorization C).div_const _
  have hb : primeSum g ≤ log 2 + logHt A J C / 3 + hex.delta +
      max 0 (log ((hex.n : ℝ)*R.card/2) + budget 4) := by
    apply hg hex ω R (fun _ : Unit ↦ y+x) (fun _ ↦ y-x) 4 _ g cost hω stable avoid
      (fun _ ↦ mem) (by norm_num) hs.fin hc.fin
    · intro _ σ
      rw [map_add, map_sub]
      exact arch h hX hY hd (by rw [← map_pow, hx, map_intCast])
        (by rw [← map_pow, hy, map_intCast])
    · intro p σ
      simp only [map_add, map_sub]
      refine ⟨fun _ ↦ g p - hex.padMin (σ y+σ x) (σ y-σ x), fun _ ↦ ?_, by simp⟩
      exact charged h hi hj fa fj hX hY hd
        (by rw [← map_pow, hx, map_intCast]) (by rw [← map_pow, hy, map_intCast])
    · rw [hc.eq]
      linarith [log_pos (show (1:ℝ) < 2 by norm_num)]
  rw [hs.eq, card, show (hex.n : ℝ)*((2:ℕ):ℝ)/2 = 3 by norm_num [n]] at hb
  linarith only [hb, overhead]

/-- Shared with EM via the elementary statement in `DihedralGap.lean`.
No tensor hypotheses remain. -/
public theorem gap :
    ∀ X Y A : ℕ, 0 < Y → 0 < A → X = Y + A → X ≤ 2*Y →
    A^18 ≤ X → 2^374 ≤ X → X.Coprime Y →
    (∀ r : ℕ, r.Prime → r ∣ X → r^11 ∣ X) →
    (∀ r : ℕ, r.Prime → r ∣ Y → r^4 ∣ Y) → False := by
  intro X Y A hy ha he hc hs hbig hcop hx hy'
  have hX : 0 < X := by omega
  have hca : Y.Coprime A := Nat.coprime_self_add_right.mp (he ▸ hcop.symm)
  have hxa : X.Coprime A := by
    rw [he, Nat.add_comm]
    exact (Nat.coprime_self_add_right.mpr hca.symm).symm
  have h : PrimitiveSum X Y A := ⟨hX, hy, ha, hcop, hca, hxa, .inl he⟩
  have ht : logHt X Y A = log X := by
    rw [logHt, max_eq_left (show max Y A ≤ X by omega)]
  have lA := log_le_log (show (0:ℝ) < (A:ℝ)^18 by positivity)
    (show (A:ℝ)^18 ≤ X by exact_mod_cast hs)
  have lX := log_le_log (by norm_num : (0:ℝ) < 2^374)
    (show (2:ℝ)^374 ≤ X by exact_mod_cast hbig)
  rw [log_pow, Nat.cast_ofNat] at lX lA
  have lY := log_le_log (show (0:ℝ) < X by positivity)
    (show (X:ℝ) ≤ 2*Y by exact_mod_cast hc)
  rw [log_mul (by norm_num) (by positivity)] at lY
  have l2 : (0.69:ℝ) ≤ log 2 := by beal_num
  have q := weighted h ShortWeight.eleven LongWeight.four
    (fun r hr hd => (hr.pow_dvd_iff_le_factorization hX.ne').mp (hx r hr hd))
    (fun r hr hd => (hr.pow_dvd_iff_le_factorization hy.ne').mp (hy' r hr hd))
    (by rw [ht]; linarith only [lA, lX, l2])
  rw [ht] at q
  linarith only [q, lA, lX, lY, l2]

/-- Shared with EM via the elementary statement in `DihedralGap.lean`.
No tensor hypotheses remain. -/
public theorem seven_gap :
    ∀ X Y A : ℕ, 0 < Y → 0 < A → X = Y + A → X ≤ 2*Y →
    A^15 ≤ X → 2^113 ≤ X → X.Coprime Y →
    (∀ r : ℕ, r.Prime → r ∣ X → r^7 ∣ X) →
    (∀ r : ℕ, r.Prime → r ∣ Y → r^7 ∣ Y) → False := by
  intro X Y A hy ha he hc hs hbig hcop hx hy'
  have hX : 0 < X := by omega
  have hca : Y.Coprime A := Nat.coprime_self_add_right.mp (he ▸ hcop.symm)
  have hxa : X.Coprime A := by
    rw [he, Nat.add_comm]
    exact (Nat.coprime_self_add_right.mpr hca.symm).symm
  have h : PrimitiveSum X Y A := ⟨hX, hy, ha, hcop, hca, hxa, .inl he⟩
  have ht : logHt X Y A = log X := by
    rw [logHt, max_eq_left (show max Y A ≤ X by omega)]
  have lA := log_le_log (show (0:ℝ) < (A:ℝ)^15 by positivity)
    (show (A:ℝ)^15 ≤ X by exact_mod_cast hs)
  have lX := log_le_log (by norm_num : (0:ℝ) < 2^113)
    (show (2:ℝ)^113 ≤ X by exact_mod_cast hbig)
  rw [log_pow, Nat.cast_ofNat] at lX lA
  have lY := log_le_log (show (0:ℝ) < X by positivity)
    (show (X:ℝ) ≤ 2*Y by exact_mod_cast hc)
  rw [log_mul (by norm_num) (by positivity)] at lY
  have l2 : (0.69:ℝ) ≤ log 2 := by beal_num
  have q := weighted h ShortWeight.seven LongWeight.seven
    (fun r hr hd => (hr.pow_dvd_iff_le_factorization hX.ne').mp (hx r hr hd))
    (fun r hr hd => (hr.pow_dvd_iff_le_factorization hy.ne').mp (hy' r hr hd))
    (by rw [ht]; linarith only [lA, lX, l2])
  rw [ht] at q
  linarith only [q, lA, lX, lY, l2]

#print axioms seven_gap
#print axioms gap

end OAI.NumberTheory.Beal.Cyclic.MullinGap
