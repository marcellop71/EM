import EM.Population.HeadDynamics
import EM.Population.CompositeFloor
import Mathlib.Data.Nat.Factorization.PrimePow

/-!
A reduction to the statement of `OAI.NumberTheory.ABC.abc`, for the orbit of 2.
In particular, under that input infinitely many composite stages are equivalent
to infinitely many stages with at least two *distinct* prime divisors.
-/

namespace PrimePowerBranching

open Mullin EuclidClasses AutonomousBranch

def radical (n : ℕ) : ℕ := n.primeFactors.prod id

def ABC : Prop := ∀ ε : ℝ, 0 < ε →
  {(a, b, c) : ℕ × ℕ × ℕ | 0 < a ∧ 0 < b ∧ 0 < c ∧
    ({a, b, c} : Set ℕ).Pairwise Nat.Coprime ∧ a + b = c ∧
    (radical (a * b * c) : ℝ) ^ (1 + ε) < c}.Finite

/-- Only triples whose radical is at most 6 c^(5/6) are needed. -/
private def Bound : Prop := ∃ K : ℕ, ∀ a b c R : ℕ, 0 < a → 0 < b → 0 < R →
    a + b = c → a.Coprime c →
    (∀ l : ℕ, l.Prime → l ∣ a * b * c → l ∣ R) → R ^ 6 ≤ 6 ^ 6 * c ^ 5 → c ≤ K

private theorem bound_of_abc (H : ABC) : Bound := by
  obtain ⟨M, hM⟩ := ((H (1/10) (by norm_num)).image
    (fun z : ℕ × ℕ × ℕ => z.2.2)).bddAbove
  refine ⟨max M (6 ^ 66), ?_⟩
  intro a b c R ha hb hR he hac hdiv hr
  have hc : 0 < c := by omega
  have hab : a.Coprime b := Nat.coprime_self_add_right.mp (he.symm ▸ hac : a.Coprime (a + b))
  have hbc : b.Coprime c := by rw [← he]; exact Nat.coprime_add_self_right.mpr hab.symm
  have hp : ({a,b,c} : Set ℕ).Pairwise Nat.Coprime := by
    intro x hx y hy hxy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      first | exact (hxy rfl).elim | assumption | exact hab.symm | exact hac.symm | exact hbc.symm
  by_cases h : (radical (a*b*c) : ℝ) ^ (1 + (1/10 : ℝ)) < c
  · apply le_trans _ (le_max_left _ _)
    apply hM
    exact ⟨(a,b,c), ⟨ha,hb,hc,hp,he,h⟩, rfl⟩
  have hd : radical (a*b*c) ≤ R := by
    have hu : (a*b*c).primeFactors ⊆ R.primeFactors := by
      intro l hl
      obtain ⟨hlp, hld, _⟩ := Nat.mem_primeFactors.mp hl
      exact Nat.mem_primeFactors.mpr ⟨hlp, hdiv l hlp hld, hR.ne'⟩
    exact Nat.le_of_dvd hR ((Finset.prod_dvd_prod_of_subset _ _ id hu).trans
      (Nat.prod_primeFactors_dvd R))
  have hpow : c ^ 10 ≤ R ^ 11 := by
    have h' := pow_le_pow_left₀ (by positivity) (le_of_not_gt h) 10
    rw [← Real.rpow_mul_natCast (by positivity), show (1 + 1/10 : ℝ) * (↑(10 : ℕ)) =
      ↑(11 : ℕ) by norm_num, Real.rpow_natCast] at h'
    exact le_trans (by exact_mod_cast h' : c ^ 10 ≤ radical (a*b*c) ^ 11)
      (Nat.pow_le_pow_left hd _)
  have he' : c ^ 5 * c ^ 55 ≤ 6 ^ 66 * c ^ 55 := by
    calc
      _ = (c ^ 10) ^ 6 := by ring
      _ ≤ (R ^ 11) ^ 6 := Nat.pow_le_pow_left hpow _
      _ = (R ^ 6) ^ 11 := by ring
      _ ≤ (6 ^ 6 * c ^ 5) ^ 11 := Nat.pow_le_pow_left hr _
      _ = _ := by ring
  exact le_trans (Nat.le_self_pow (by decide : 5 ≠ 0) c)
    ((Nat.le_of_mul_le_mul_right he' (by positivity)).trans (le_max_right _ _))

/-- The selected prime is the base of any prime-power Euclid number. -/
private theorem as_power {n : ℕ} (h : IsPrimePow (prod n + 1)) :
    ∃ k : ℕ, 0 < k ∧ prod n + 1 = seq (n+1) ^ k := by
  obtain ⟨p, k, hp, hk, he⟩ := (isPrimePow_nat_iff _).mp h
  have hd : seq (n+1) ∣ prod n + 1 := by
    rw [seq_succ]
    exact Euclid.minFac_dvd _ (by have := prod_ge_two n; omega)
  rw [← he] at hd
  have heq : seq (n+1) = p :=
    (hp.eq_one_or_self_of_dvd _ ((seq_nat_prime _).dvd_of_dvd_pow hd)).resolve_left
      (seq_nat_prime _).ne_one
  exact ⟨k, hk, by rw [heq, he]⟩

private theorem exp_ge_three {n k : ℕ} (hnp : ¬ (prod n + 1).Prime)
    (hk : 0 < k) (he : prod n + 1 = seq (n+1) ^ k) : 3 ≤ k := by
  by_contra h
  interval_cases k
  · rw [he, pow_one] at hnp
    exact hnp (seq_nat_prime _)
  · have h4 := euclid_mod_four n
    rw [he, Nat.pow_mod] at h4
    have hh := Nat.mod_lt (seq (n+1)) (by decide : 0 < 4)
    interval_cases seq (n+1) % 4 <;> norm_num at h4

/-- No late composite prime power immediately after any prime power. -/
theorem exclusion (H : ABC) :
    ∃ N : ℕ, ∀ n ≥ N, IsPrimePow (prod n + 1) →
      IsPrimePow (prod (n + 1) + 1) → (prod (n + 1) + 1).Prime := by
  obtain ⟨K, hK⟩ := bound_of_abc H
  refine ⟨K+1, ?_⟩
  intro n hn h₀ h₁
  by_contra hnp
  obtain ⟨i, hi, hi'⟩ := as_power h₀
  obtain ⟨j, hj, hj'⟩ := as_power h₁
  let p := seq (n+1)
  let q := seq (n+1+1)
  let E := prod (n+1) + 1
  have hp : p.Prime := seq_nat_prime _
  have hq : q.Prime := seq_nat_prime _
  have hp2 := hp.two_le
  have hq2 := hq.two_le
  have hq3 : q ^ 3 ≤ E := (Nat.pow_le_pow_right hq.pos (exp_ge_three hnp hj hj')).trans_eq hj'.symm
  have hbig : K < E := lt_trans (lt_of_le_of_lt (by omega : K ≤ n+1+1)
    Nat.lt_two_pow_self) (lt_of_le_of_lt (CompositeFloor.two_pow_le_prod (n+1))
      (Nat.lt_succ_self _))
  have he : E = prod n * p + 1 := rfl
  change prod n + 1 = p ^ i at hi'
  change E = q ^ j at hj'
  by_cases hprime : (prod n + 1).Prime
  · have hpeq : p = prod n + 1 := by
      unfold p
      rw [seq_succ, euclid_minFac_self_of_prime hprime]
    let u := 2 * prod n + 1
    have hu : 0 < u := by unfold u; omega
    have hid : 3 + u ^ 2 = 4 * E := by rw [he, hpeq]; unfold u; ring
    have hcop : Nat.Coprime 3 (4 * E) := by
      apply Nat.prime_three.coprime_iff_not_dvd.mpr
      have hd : 3 ∣ prod (n+1) := by
        have := seq_dvd_prod 1 (n+1) (by omega)
        rwa [seq_one] at this
      unfold E
      omega
    have bound := hK 3 (u^2) (4*E) (6*u*q) (by decide) (by positivity) (by positivity) hid hcop
    have hsup : ∀ l : ℕ, l.Prime → l ∣ 3 * u ^ 2 * (4 * E) → l ∣ 6 * u * q := by
      intro l hl hd
      rw [hj'] at hd
      simp only [hl.dvd_mul] at hd ⊢
      rcases hd with (h|h) | (h|h)
      · exact Or.inl (Or.inl (h.trans (by decide)))
      · exact Or.inl (Or.inr (hl.dvd_of_dvd_pow h))
      · rw [show 4 = 2 ^ 2 by decide] at h
        exact Or.inl (Or.inl ((hl.dvd_of_dvd_pow h).trans (by decide)))
      · exact Or.inr (hl.dvd_of_dvd_pow h)
    have hsize : (6*u*q)^6 ≤ 6^6 * (4*E)^5 := by
      calc
        _ = 6^6 * ((u^2)^3 * (q^3)^2) := by ring
        _ ≤ 6^6 * (((4*E)^3) * ((4*E)^2)) := by gcongr <;> omega
        _ = _ := by ring
    have := bound hsup hsize
    omega
  · have hi3 : 3 ≤ i := exp_ge_three hprime hi hi'
    have hc : p ^ (i+1) = (p-1) + E := by
      rw [pow_succ, ← hi', he, add_mul, one_mul]
      omega
    have hcop : Nat.Coprime (p-1) (p^(i+1)) :=
      ((Nat.coprime_self_sub_right hp.one_le).mpr (Nat.coprime_one_right _)).symm.pow_right _
    have bound := hK (p-1) E (p^(i+1)) ((p-1)*p*q) (by omega) (by omega)
      (Nat.mul_pos (Nat.mul_pos (by omega) hp.pos) hq.pos) hc.symm hcop
    have hsup : ∀ l : ℕ, l.Prime → l ∣ (p-1) * E * p^(i+1) → l ∣ (p-1)*p*q := by
      intro l hl hd
      rw [hj'] at hd
      simp only [hl.dvd_mul] at hd ⊢
      rcases hd with (h|h) | h
      · exact Or.inl (Or.inl h)
      · exact Or.inr (hl.dvd_of_dvd_pow h)
      · exact Or.inl (Or.inr (hl.dvd_of_dvd_pow h))
    have hsize : ((p-1)*p*q)^6 ≤ 6^6 * (p^(i+1))^5 := by
      have h4 : p^4 ≤ p^(i+1) := Nat.pow_le_pow_right hp.pos (by omega)
      calc
        _ ≤ (p*p*q)^6 := by gcongr; omega
        _ = (p^4)^3 * (q^3)^2 := by ring
        _ ≤ (p^(i+1))^3 * (p^(i+1))^2 := Nat.mul_le_mul (Nat.pow_le_pow_left h4 _) (Nat.pow_le_pow_left (hq3.trans (by omega)) _)
        _ = 1 * (p^(i+1))^5 := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ (by decide)
    have := bound hsup hsize
    omega

/-- The two primes need not have different residues modulo a given target. -/
theorem branching_iff (H : ABC) :
    InfinitelyManyComposite ↔ ∀ N, ∃ n ≥ N, (prod n + 1).primeFactors.Nontrivial := by
  constructor
  · intro h N
    obtain ⟨K, hk⟩ := exclusion H
    obtain ⟨m, hm, hc⟩ := h (max K N + 1)
    obtain ⟨n, rfl⟩ : ∃ n, m = n+1 := ⟨m-1, by omega⟩
    by_cases h0 : IsPrimePow (prod n + 1)
    · exact ⟨n+1, by omega, (Nat.not_isPrimePow_iff_nontrivial_of_two_le
        (by have := prod_ge_two (n+1); omega)).mp (fun h1 => hc (hk n (by omega) h0 h1))⟩
    · exact ⟨n, by omega, (Nat.not_isPrimePow_iff_nontrivial_of_two_le
        (by have := prod_ge_two n; omega)).mp h0⟩
  · intro h N
    obtain ⟨n, hn, hd⟩ := h N
    exact ⟨n, hn, fun hp => (Nat.not_isPrimePow_iff_nontrivial_of_two_le
      (by have := prod_ge_two n; omega)).mpr hd hp.isPrimePow⟩

end PrimePowerBranching
