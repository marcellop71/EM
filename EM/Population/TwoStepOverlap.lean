import EM.Population.QuadraticStep
import EM.Population.ClassInfinitude

/-!
# Overlap of actual Euclid numbers with one intervening stage

The multiplier at the intervening stage and its cofactor both
satisfy congruences modulo the common divisor. The estimates here
allow the intervening Euclid number to be composite.
-/

open Mullin EuclidClasses QuadraticStep

namespace TwoStepOverlap

/-- The window and cofactor congruences, written without division
modulo D. The two assumptions describe a return after multiplying by
w and then by s, with t the cofactor left by s. -/
theorem congruences {a w s t D : ℕ} (hw : 0 < w) (hs : 0 < s)
    (h : s*t = a*w+1) (ha : D ∣ a+1) (hb : D ∣ a*w*s+1) :
    D ∣ w*s-1 ∧ D ∣ t+w*(w-1) := by
  have ha' : (a:ZMod D) = -1 := by
    rw [← ZMod.natCast_eq_zero_iff,Nat.cast_add,Nat.cast_one,← eq_neg_iff_add_eq_zero] at ha
    exact ha
  have hws : (w:ZMod D)*s = 1 := by
    rw [← ZMod.natCast_eq_zero_iff] at hb
    push_cast at hb
    rw [ha'] at hb
    linear_combination -hb
  have he := congrArg (Nat.cast : ℕ → ZMod D) h
  push_cast at he
  rw [ha'] at he
  constructor
  · rw [← ZMod.natCast_eq_zero_iff,Nat.cast_sub (Nat.mul_pos hw hs),Nat.cast_mul,
      Nat.cast_one,hws,sub_self]
  rw [← ZMod.natCast_eq_zero_iff,Nat.cast_add,Nat.cast_mul,Nat.cast_sub hw,Nat.cast_one]
  linear_combination (w:ZMod D)*he - (t:ZMod D)*hws

/-- A nonzero even multiple of an odd divisor contains at least two
copies in size. -/
private theorem window_lower {D w s : ℕ} (ho : Odd D) (hw : 2 ≤ w)
    (hs : 2 ≤ s) (hodd : Odd (w*s)) (hdv : D ∣ w*s-1) : 2*D < w*s := by
  have hn : 1 < w*s := by nlinarith
  obtain ⟨c,hc⟩ := hdv
  have hc' : 2 ≤ c := by
    by_contra! h
    obtain ⟨b,hb⟩ := ho
    obtain ⟨j,hj⟩ := hodd
    rcases (by omega : c = 0 ∨ c = 1) with h|h <;> rw [h] at hc <;> simp only [mul_zero,mul_one] at hc <;> omega
  have := Nat.mul_le_mul_left D hc'
  rw [← hc] at this
  omega

/-- A general bound on the window up to the intervening stage. -/
theorem window_bound {a w s t D : ℕ} (hw : 2 ≤ w) (hs : 2 ≤ s) (ht : 0 < t)
    (hodd : Odd (w*s)) (ho : Odd D) (hsize : 2*D ≤ a+1)
    (h : s*t = a*w+1) (ha : D ∣ a+1) (hb : D ∣ a*w*s+1) :
    D^2 < w^2*(a+1) := by
  obtain ⟨hw1,ht1⟩ := congruences (by omega : 0 < w) (by omega) h ha hb
  have hws := window_lower ho hw hs hodd hw1
  have hdt : D ≤ t+w*(w-1) := Nat.le_of_dvd (by positivity) ht1
  have hleft : 2*D*t < w^2*(a+1) := by
    have hu := Nat.mul_lt_mul_of_pos_right hws ht
    nlinarith only [hu,congrArg (w * ·) h,show w < w^2 by nlinarith]
  have hright : 2*D*(w*(w-1)) ≤ w^2*(a+1) := by
    rw [mul_comm (w^2)]
    exact Nat.mul_le_mul hsize (by rw [sq]; exact Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  nlinarith only [Nat.mul_le_mul_left (2*D) hdt,hleft,hright]

/-- For any common divisor at distance two the first selected prime
can be removed from its source. -/
theorem source {i D : ℕ} (ha : D ∣ prod i+1) (hb : D ∣ prod (i+2)+1) :
    seq (i+1)*D ≤ prod i+1 := by
  have hp := seq_nat_prime (i+1)
  have hc : (seq (i+1)).Coprime D := by
    apply hp.coprime_iff_not_dvd.mpr
    intro hd
    exact hp.not_dvd_one ((Nat.dvd_add_right (seq_dvd_prod (i+1) (i+2) (by omega))).mp
      (hd.trans hb))
  exact Nat.le_of_dvd (Nat.succ_pos _) (hc.mul_dvd_of_dvd_of_dvd
    (QuadraticStep.seq_succ_dvd_euclid i) ha)

/-- Both bounds are on the original sequence. In particular the
intervening step may be composite. -/
theorem bounds {i D : ℕ} (ha : D ∣ prod i+1) (hb : D ∣ prod (i+2)+1) :
    D^2 < seq (i+1)^2*(prod i+1) ∧ D^4 < (prod i+1)^3 ∧ D^7 < (prod (i+2)+1)^3 := by
  let p := seq (i+1)
  let s := seq (i+2)
  have hp : 2 ≤ p := (seq_nat_prime _).two_le
  have hs : 2 ≤ s := (seq_nat_prime _).two_le
  have hd : 0 < D := Nat.pos_of_dvd_of_pos ha (Nat.succ_pos _)
  have ho : Odd D := by
    apply Nat.not_even_iff_odd.mp
    intro he
    have := ((even_iff_two_dvd.mp he).trans ha)
    have := EuclidClasses.two_dvd_prod i
    omega
  have hodd : Odd (p*s) := (seq_odd (by omega : 1 ≤ i+1)).mul (seq_odd (by omega : 1 ≤ i+2))
  have hsrc : p*D ≤ prod i+1 := source ha hb
  have hsize := (Nat.mul_le_mul_right D hp).trans hsrc
  have h : s*cofactor (i+1) = prod i*p+1 := seq_mul_cofactor (i+1)
  have hh : D ∣ prod i*p*s+1 := hb
  have hu := window_bound hp hs (cofactor_pos (i+1)) hodd ho hsize h ha hh
  have hv : D^4 < (prod i+1)^3 := by
    calc
      D^4 = D^2*D^2 := by ring
      _ < p^2*(prod i+1)*D^2 := Nat.mul_lt_mul_of_pos_right hu (by positivity)
      _ = (p*D)^2*(prod i+1) := by ring
      _ ≤ (prod i+1)^2*(prod i+1) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hsrc 2)
      _ = _ := by ring
  refine ⟨hu,hv,?_⟩
  have hw := window_lower ho hp hs hodd
    (congruences (by omega : 0 < p) (by omega : 0 < s) h ha hh).1
  have he : (prod i+1)*D ≤ prod (i+2)+1 := by
    change (prod i+1)*D ≤ prod i*p*s+1
    nlinarith [Nat.mul_le_mul_left (prod i) hw.le,prod_ge_two i]
  calc
    D^7 = D^4*D^3 := by ring
    _ < (prod i+1)^3*D^3 := Nat.mul_lt_mul_of_pos_right hv (by positivity)
    _ = ((prod i+1)*D)^3 := (mul_pow _ _ _).symm
    _ ≤ _ := Nat.pow_le_pow_left he 3

theorem gcd_bounds (i : ℕ) :
    let D := Nat.gcd (prod i+1) (prod (i+2)+1)
    D^4 < (prod i+1)^3 ∧ D^7 < (prod (i+2)+1)^3 :=
  (bounds (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)).2

/-- A semiprime source with a large cofactor has no second chance at
distance two, regardless of the intervening step. -/
theorem delay {i r : ℕ} (h : prod i+1 = seq (i+1)*r) (hb : r ∣ prod (i+2)+1) :
    r < seq (i+1)^3 := by
  have hd : r ∣ prod i+1 := by rw [h]; exact dvd_mul_left _ _
  have hr := Nat.pos_of_dvd_of_pos hd (Nat.succ_pos _)
  have hu := (bounds hd hb).1
  rw [h,← mul_assoc,← pow_succ,sq] at hu
  exact Nat.lt_of_mul_lt_mul_right hu

end TwoStepOverlap
