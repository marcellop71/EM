import EM.Population.QuadraticWindows

/-!
# Geometric sums at adjacent Euclid numbers

For a fixed degree d put S(d,n) = 1 + Eₙ + ... + Eₙ^(d-1).
When q-1 divides d but q does not, the product S(d,n) S(d,n+1)
is divisible by q exactly when q is still missing at stage n+1.
The second factor handles a hit that lost to a smaller prime.

This gives an equivalent formulation of Mullin's conjecture in
terms of fixed divisors of integer sequences indexed only by d.
-/

open Finset Mullin MullinGroup HeadDynamics QuadraticWindows

namespace GeometricWindows

def series (d n : ℕ) := ∑ j ∈ range d, (prod n + 1)^j

def adjacent (d n : ℕ) := series d n * series d (n+1)

theorem series_spec (d n : ℕ) : series d n * prod n + 1 = (prod n + 1)^d :=
  geom_sum_mul_add _ _

variable {q : ℕ} [Fact q.Prime]

theorem cast_series (d n : ℕ) :
    (series d n : ZMod q) * (prod n : ZMod q) + 1 = ((prod n + 1 : ℕ) : ZMod q)^d := by
  simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_pow] using
    congrArg (fun t : ℕ => (t : ZMod q)) (series_spec d n)

theorem after {n : ℕ} (h : InBag n q) (d : ℕ) : (series d n : ZMod q) = d := by
  simp [series,inBag_iff_zero.mp h]

/-- At a hit the constant term is the only one left. -/
theorem hit {n d : ℕ} (hd : 0 < d) (h : q ∣ prod n + 1) :
    (series d n : ZMod q) = 1 := by
  have hh := (ZMod.natCast_eq_zero_iff _ _).mpr h
  have hp : (prod n : ZMod q) = -1 := by
    rw [Nat.cast_add,Nat.cast_one] at hh
    exact eq_neg_of_add_eq_zero_left hh
  have hs := cast_series (q := q) d n
  rw [hp,hh,zero_pow hd.ne',mul_neg_one] at hs
  exact (neg_add_eq_zero.mp hs)

theorem power_one {d : ℕ} (hd : q-1 ∣ d) {x : ZMod q} (hx : x ≠ 0) : x^d = 1 := by
  obtain ⟨k,rfl⟩ := hd
  rw [pow_mul,ZMod.pow_card_sub_one_eq_one hx,one_pow]

theorem absent {n d : ℕ} (hd : q-1 ∣ d) (ha : ¬ InBag n q) (hh : ¬ q ∣ prod n + 1) :
    q ∣ series d n := by
  have hu : ((prod n + 1 : ℕ) : ZMod q) ≠ 0 := mt (ZMod.natCast_eq_zero_iff _ _).mp hh
  have hs := cast_series (q := q) d n
  rw [power_one hd hu,add_eq_right] at hs
  exact (ZMod.natCast_eq_zero_iff _ _).mp
    ((mul_eq_zero.mp hs).resolve_right (mt inBag_iff_zero.mpr ha))

/-- If q is absent at n+1, the two adjacent Euclid numbers cannot
both be hits. No restriction on the size of the multipliers is needed. -/
theorem dvd_adjacent_of_absent {n d : ℕ} (hd : q-1 ∣ d) (ha : ¬ InBag (n+1) q) :
    q ∣ adjacent d n := by
  by_cases hh : q ∣ prod n + 1
  · have hn : ¬ q ∣ prod (n+1) + 1 := by
      intro ht
      have hh' := Nat.dvd_gcd hh ht
      rw [(coprime_euclid_succ n).gcd_eq_one] at hh'
      exact (Fact.out : q.Prime).ne_one (Nat.dvd_one.mp hh')
    exact dvd_mul_of_dvd_right (absent hd ha hn) _
  exact dvd_mul_of_dvd_left (absent hd (fun h => ha (inBag_mono h)) hh) _

/-- An exact finite test, including the step at which q is taken. -/
theorem dvd_adjacent_iff {d : ℕ} (hd : q-1 ∣ d) (hu : ¬ q ∣ d) (n : ℕ) :
    q ∣ adjacent d n ↔ ¬ InBag (n+1) q := by
  refine ⟨fun h hb => ?_, dvd_adjacent_of_absent hd⟩
  have hpos : 0 < d := Nat.pos_of_ne_zero (fun he => hu (he ▸ dvd_zero q))
  have hne : (d : ZMod q) ≠ 0 := mt (ZMod.natCast_eq_zero_iff _ _).mp hu
  rw [← ZMod.natCast_eq_zero_iff,adjacent,Nat.cast_mul,after hb] at h
  have hz := (mul_eq_zero.mp h).resolve_right hne
  by_cases hp : InBag n q
  · exact hne ((after hp d).symm.trans hz)
  obtain ⟨i,hi,he⟩ := hb
  have hi' : i = n+1 := by
    by_contra ht
    exact hp ⟨i,by omega,he⟩
  subst i
  have hh := QuadraticStep.seq_succ_dvd_euclid n
  rw [he] at hh
  exact one_ne_zero ((hit hpos hh).symm.trans hz)

/-- Fixed prime divisors not dividing the length are forbidden. -/
def NoFixedDivisor : Prop :=
  ∀ d p : ℕ, p.Prime → (∀ n, p ∣ adjacent d n) → p ∣ d

theorem mullin_iff_noFixedDivisor : MullinConjecture ↔ NoFixedDivisor := by
  constructor
  · intro hm d p hp ha
    let : Fact p.Prime := ⟨hp⟩
    obtain ⟨n,hn⟩ := hm p ((isPrime_iff_natPrime _).mpr hp)
    have hb : InBag n p := ⟨n,le_rfl,hn⟩
    have hh := (ZMod.natCast_eq_zero_iff _ _).mpr (ha n)
    rw [adjacent,Nat.cast_mul,after hb,after (inBag_mono hb)] at hh
    exact (ZMod.natCast_eq_zero_iff _ _).mp ((mul_eq_zero.mp hh).elim id id)
  intro h q hq
  have hp := (isPrime_iff_natPrime _).mp hq
  let : Fact q.Prime := ⟨hp⟩
  by_contra! hmiss
  have hd := h (q-1) q hp fun n =>
    dvd_adjacent_of_absent (dvd_refl _) (fun ⟨i,_,he⟩ => hmiss i he)
  have := hp.two_le
  have := Nat.le_of_dvd (show 0 < q-1 by omega) hd
  omega

end GeometricWindows
