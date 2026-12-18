import EM.Population.GeometricDivisors
import EM.Population.QuadraticConfinement

/-!
# Surviving primes of even index are quadratic

A prime `p` that survives at length `d` has `2` and one Euclid number
of each tested adjacent pair among the `d`-th roots of unity. These
form the subgroup of order `g = gcd(d, p-1)`. If `p-1 ∣ d` the
condition is forced by absence from the sequence. Otherwise the
index `(p-1)/g` is at least 2. When it is even, every root is a
square, so `2` and one member of each pair are quadratic residues
(`pair_square`). At index exactly 2 the prime is at most `2d+1`.

This is the arithmetic input for counting the index-two part of the
divisor sum by quadratic symbols. The count itself needs independent
square classes, see `QuadraticConfinement.even_valuation`.
-/

open Finset Mullin MullinGroup GeometricWindows GeometricCore GeometricDivisors
open scoped NumberTheorySymbols

namespace GeometricIndex

/-- A `d`-th root of unity in a subgroup of even index is a square. -/
theorem symbol_one {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {d a : ℕ}
    (hpow : (a : ZMod p) ^ d = 1) (hidx : Nat.gcd d (p - 1) ∣ (p - 1) / 2) :
    J((a : ℤ) | p) = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have h3 : 3 ≤ p := by have := hp.two_le; omega
  have hx : (a : ZMod p) ≠ 0 := by
    intro h0
    rw [h0] at hpow
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · rw [Nat.gcd_zero_left] at hidx
      have := Nat.le_of_dvd (by omega) hidx
      omega
    · rw [zero_pow hd.ne'] at hpow
      exact zero_ne_one hpow
  have hfer : (a : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hx
  have hg : (a : ZMod p) ^ Nat.gcd d (p - 1) = 1 := pow_gcd_eq_one.mpr ⟨hpow, hfer⟩
  have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  have hpe : p / 2 = (p - 1) / 2 := by omega
  have hhalf : (a : ZMod p) ^ (p / 2) = 1 := by
    obtain ⟨c, hc⟩ := hidx
    rw [hpe, hc, pow_mul, hg, one_pow]
  rw [← jacobiSym.legendreSym.to_jacobiSym]
  have hpow' := legendreSym.eq_pow p (a : ℤ)
  rw [Int.cast_natCast, hhalf] at hpow'
  rcases legendreSym.eq_one_or_neg_one p (a := (a : ℤ)) (by rwa [Int.cast_natCast]) with h | h
  · exact h
  · rw [h] at hpow'
    have : Fact (2 < p) := ⟨by omega⟩
    exact absurd hpow' (by simpa using ZMod.neg_one_ne_one (n := p))

/-- **Even index.** A surviving prime whose roots of unity have even
index sees `2` as a square, and a square in every tested adjacent pair
of Euclid numbers. -/
theorem pair_square {p d t : ℕ} (hd : 0 < d) (hp : p ∈ remaining d t)
    (hidx : Nat.gcd d (p - 1) ∣ (p - 1) / 2) :
    J(2 | p) = 1 ∧ ∀ n ≤ t,
      J(((prod n + 1 : ℕ) : ℤ) | p) = 1 ∨ J(((prod (n + 1) + 1 : ℕ) : ℤ) | p) = 1 := by
  obtain ⟨hpp, hall⟩ := (mem_remaining hd).mp hp
  have : Fact p.Prime := ⟨hpp⟩
  have hmers : p ∣ 2 ^ d - 1 := (hall 0 (Nat.zero_le _)).trans (Nat.gcd_dvd_left _ _)
  have hone : 1 ≤ 2 ^ d := Nat.one_le_two_pow
  have h2pow : ((2 : ℕ) : ZMod p) ^ d = 1 := by
    have h0 : ((2 ^ d - 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hmers
    rw [Nat.cast_sub hone, Nat.cast_pow, Nat.cast_one, sub_eq_zero] at h0
    exact h0
  have hp2 : p ≠ 2 := by
    rintro rfl
    have : (2 : ℕ) ∣ 2 ^ d := dvd_pow_self 2 hd.ne'
    omega
  have hroot : ∀ m, p ∣ core d m → ((prod m + 1 : ℕ) : ZMod p) ^ d = 1 := by
    intro m hm
    have hs : (series d m : ZMod p) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr (hm.trans (core_dvd_series d m))
    have h := cast_series (q := p) d m
    rw [hs, zero_mul, zero_add] at h
    exact h.symm
  refine ⟨by exact_mod_cast symbol_one hpp hp2 h2pow hidx, fun n hn => ?_⟩
  have hdiv : p ∣ core d n * core d (n + 1) := (hall n hn).trans (Nat.gcd_dvd_right _ _)
  rcases (Nat.Prime.dvd_mul hpp).mp hdiv with h | h
  · exact Or.inl (symbol_one hpp hp2 (hroot n h) hidx)
  · exact Or.inr (symbol_one hpp hp2 (hroot (n + 1) h) hidx)

/-- At index exactly two the prime is bounded by the length. -/
theorem index_two_le {p d : ℕ} (hd : 0 < d) (h : 2 * Nat.gcd d (p - 1) = p - 1) :
    p ≤ 2 * d + 1 := by
  have := Nat.le_of_dvd hd (Nat.gcd_dvd_left d (p - 1))
  omega

end GeometricIndex
