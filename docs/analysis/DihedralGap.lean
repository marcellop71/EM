import EM.Population.GeometricOverlap
import EM.Population.PowerPredecessor
import EM.Population.SylvesterTower
import Mathlib.NumberTheory.LucasPrimality

/-!
Spectral gaps on the Euclid–Mullin orbit. The input `SpectralGap` is proved
by PF1SpectralGap.lean on Lean 4.34.1. The script join_pf1_gap.py checks
the whole argument there, including the actual EM recurrence.
-/

open Mullin EuclidClasses QuadraticStep HeadDynamics AutonomousBranch PowerPredecessor
namespace CertifiedPrefix

private def binpow (m : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | k+1, e => (binpow m k (e/2) ^ 2 * 3^(e%2)) % m

private theorem binpow_spec (m k e : ℕ) (h : e < 2^k) :
    (binpow m k e : ZMod m) = 3 ^ e := by
  induction k generalizing e with
  | zero =>
    have : e = 0 := by simp at h; omega
    simp [this, binpow]
  | succ k ih =>
    rw [pow_succ] at h
    rw [binpow, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_pow, ih _ (by omega),
      Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, ← pow_add,
      show e / 2 * 2 + e % 2 = e by omega]

theorem prime_seven : (prod 7 + 1).Prime := by
  rw [SylvesterTower.prod_seven]
  change Nat.Prime 38709183810571
  apply lucas_primality _ 3
  · rw [← binpow_spec _ 46 _ (by decide)]
    rw [show binpow 38709183810571 46 (38709183810571-1) = 1 by decide +kernel, Nat.cast_one]
  intro q hq h
  change q ∣ 2*3*7*43*13*53*5*6221671 at h
  have large : Nat.Prime 6221671 := seq_seven ▸ seq_nat_prime 7
  simp only [hq.dvd_mul, Nat.prime_dvd_prime_iff_eq hq Nat.prime_two,
    Nat.prime_dvd_prime_iff_eq hq Nat.prime_three,
    Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 7),
    Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 43),
    Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 13),
    Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 53),
    Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 5),
    Nat.prime_dvd_prime_iff_eq hq large] at h
  rcases h with ((((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl <;>
    rw [← binpow_spec _ 46 _ (by decide), ← Nat.cast_one (R := ZMod 38709183810571), ne_eq, ZMod.natCast_eq_natCast_iff] <;> decide +kernel

theorem seq_eight : seq 8 = 38709183810571 := by
  rw [seq_succ, euclid_minFac_self_of_prime prime_seven, SylvesterTower.prod_seven]

private def clearBelow (v : ℕ) : ℕ → Bool
  | 0 => true
  | n+1 => (n < 2 || v % n != 0) && clearBelow v n

private lemma clear_spec {v n : ℕ} (h : clearBelow v n = true) :
    ∀ i < n, 2 ≤ i → ¬ i ∣ v := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [clearBelow, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
      bne_iff_ne] at h
    intro i hi h2 hd
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|hlt
    · exact (h.1.resolve_left (by omega)) (Nat.mod_eq_zero_of_dvd hd)
    · exact ih h.2 i hlt h2 hd

private theorem certify {n v r : ℕ} (h : prod n = v) (hr : 2 ≤ r)
    (hd : r ∣ v+1) (hs : clearBelow (v+1) r = true) : seq (n+1) = r := by
  have hp := (seq_nat_prime (n+1)).two_le
  have hdiv := seq_succ_dvd_euclid n
  rw [h] at hdiv
  have hle : seq (n+1) ≤ r := by
    rw [seq_succ, h]
    exact Euclid.minFac_min' _ _ (by have := prod_ge_two n; omega) hr hd
  exact hle.antisymm (le_of_not_gt fun hlt => clear_spec hs _ hlt hp hdiv)

/-- A prime below multiplicity k. -/
def Low (k n : ℕ) : Prop :=
  ∃ r : ℕ, r.Prime ∧ r ∣ prod n + 1 ∧ ¬ r^k ∣ prod n + 1

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
theorem next_four {n : ℕ} (h : prod n = 38709183810570) (s : seq (n+1) = 38709183810571) :
    prod (n+3) = 583385912397051552474857832354330 ∧ seq (n+4) = 11 ∧
    Low 7 (n+1) ∧ Low 7 (n+2) ∧ Low 7 (n+3) := by
  have p8 : prod (n+1) = 1498400911280533294827535470 := by
    rw [prod_succ, h, s]
  have s9 : seq (n+2) = 139 := certify p8 (by decide) (by decide) (by decide +kernel)
  have p9 : prod (n+2) = 208277726667994127981027430330 := by
    rw [prod_succ, p8, s9]
  have s10 : seq (n+3) = 2801 := certify p9 (by decide) (by decide) (by decide +kernel)
  have p10 : prod (n+3) = 583385912397051552474857832354330 := by
    rw [prod_succ, p9, s10]
  refine ⟨p10, certify p10 (by decide) (by decide) (by decide +kernel), ?_, ?_, ?_⟩
  · unfold Low
    rw [p8]
    exact ⟨139, by decide, by decide, by decide⟩
  · unfold Low
    rw [p9]
    exact ⟨2801, by norm_num, by decide, by decide⟩
  · unfold Low
    rw [p10]
    exact ⟨11, by decide, by decide, by decide⟩

theorem prefix_eleven :
    prod (7+3) = 583385912397051552474857832354330 ∧ seq (7+4) = 11 :=
  ⟨(next_four SylvesterTower.prod_seven seq_eight).1,
   (next_four SylvesterTower.prod_seven seq_eight).2.1⟩

theorem early {n : ℕ} (hn : n < 11) : Low 7 n := by
  have H := (next_four SylvesterTower.prod_seven seq_eight).2.2
  interval_cases n
  · exact ⟨3, by decide, by rw [prod_zero], by rw [prod_zero]; decide⟩
  · unfold Low
    rw [SylvesterTower.prod_one]
    exact ⟨7, by decide, by decide, by decide⟩
  · unfold Low
    rw [SylvesterTower.prod_two]
    exact ⟨43, by decide, by decide, by decide⟩
  · unfold Low
    rw [SylvesterTower.prod_three]
    exact ⟨13, by decide, by decide, by decide⟩
  · unfold Low
    rw [SylvesterTower.prod_four]
    exact ⟨53, by decide, by decide, by decide⟩
  · unfold Low
    rw [SylvesterTower.prod_five]
    exact ⟨5, by decide, by decide, by decide⟩
  · unfold Low
    rw [SylvesterTower.prod_six]
    exact ⟨6221671, seq_seven ▸ seq_nat_prime 7, by decide, by decide⟩
  · refine ⟨prod 7+1, prime_seven, dvd_rfl, ?_⟩
    rw [SylvesterTower.prod_seven]
    decide
  · exact H.1
  · exact H.2.1
  · exact H.2.2

theorem large_after {n : ℕ} (hn : 11 ≤ n) : 2^113 ≤ 2 * prod n := by
  have hb (j : ℕ) (h : prod j = 583385912397051552474857832354330)
      (hs : seq (j+1) = 11) (hj : j+1 ≤ n) : 2^113 ≤ 2 * prod n := by
    have hu := Nat.le_of_dvd (by have := prod_ge_two n; omega : 0 < prod n)
      (HeadDynamics.prod_dvd_prod_of_le hj)
    rw [prod_succ, h, hs] at hu
    omega
  exact hb (7+3) prefix_eleven.1 prefix_eleven.2 hn

end CertifiedPrefix

namespace DihedralGap

open Finset CertifiedPrefix

/-- Arithmetic interface proved in PF1SpectralGap.lean. -/
def SpectralGap : Prop :=
    ∀ X Y A : ℕ, 0 < Y → 0 < A → X = Y + A → X ≤ 2*Y →
    A^18 ≤ X → 2^374 ≤ X → X.Coprime Y →
    (∀ r : ℕ, r.Prime → r ∣ X → r^11 ∣ X) →
    (∀ r : ℕ, r.Prime → r ∣ Y → r^4 ∣ Y) → False

/-- The prime step at index six already forces a large base. -/
theorem base_large {n b ℓ : ℕ} (hl : ℓ.Prime) (he : prod n + 1 = b^ℓ) :
    6221672 ≤ b := by
  have hn : 6 ≤ n := (six_witnesses hl he).trans (by
    simpa using card_le_card (show witnesses n ℓ ⊆ range n from filter_subset _ _))
  have hlt : 6 < n := by
    refine lt_of_le_of_ne hn ?_
    rintro rfl
    have h := SylvesterTower.euclid_prime_at_six
    rw [he] at h
    exact (Nat.Prime.not_prime_pow hl.two_le) h
  have hd := earlier_dvd hl he hlt SylvesterTower.euclid_prime_at_six.isPrimePow
  rw [seq_seven] at hd
  have hb : 1 < b := by
    by_contra! h
    have := Nat.pow_le_pow_left h ℓ
    rw [one_pow, ← he] at this
    have := prod_ge_two n
    omega
  have := Nat.le_of_dvd (by omega : 0 < b-1) hd
  omega

/-- By the time the accumulator can accommodate such a power,
the primes 11 and 13 are already in it. -/
theorem exponent_ge_seventeen {n b ℓ : ℕ} (hl : ℓ.Prime) (he : prod n + 1 = b^ℓ) :
    17 ≤ ℓ := by
  have hb := base_large hl he
  have h11 := exponent_ge_eleven hl he
  have hn : 11 ≤ n := by
    by_contra! h
    have hu := Nat.le_of_dvd (by rw [prefix_eleven.1]; decide : 0 < prod (7+3))
      (HeadDynamics.prod_dvd_prod_of_le (by omega : n ≤ 7+3))
    rw [prefix_eleven.1] at hu
    have hh := (Nat.pow_le_pow_left hb 11).trans (Nat.pow_le_pow_right (by omega) h11)
    rw [← he] at hh
    omega
  have ha := exponent_absent (prod_squarefree n) hl he
  have h₁ : ℓ ≠ 11 := by
    intro heq
    have hd := seq_dvd_prod (7+4) n hn
    rw [prefix_eleven.2] at hd
    exact ha (heq.symm ▸ hd)
  have h₂ : ℓ ≠ 13 := by
    intro heq
    have hd := seq_dvd_prod 4 n (by omega)
    rw [seq_four] at hd
    exact ha (heq.symm ▸ hd)
  by_contra! h
  interval_cases ℓ <;> first | omega | exact absurd hl (by decide)

/-- Every proper power is followed by a stage with a prime of multiplicity
one, two or three. -/
theorem low_order_next (D : SpectralGap) {n b ℓ : ℕ}
    (hl : ℓ.Prime) (he : prod n + 1 = b^ℓ) :
    ∃ r : ℕ, r.Prime ∧ r ∣ prod (n+1)+1 ∧ ¬ r^4 ∣ prod (n+1)+1 := by
  by_contra! hf
  let p := seq (n+1)
  have hp : p.Prime := seq_nat_prime _
  have hb := base_large hl he
  have hl' := exponent_ge_seventeen hl he
  have hpb : p ∣ b := hp.dvd_of_dvd_pow (he ▸ seq_succ_dvd_euclid n)
  have hpu := Nat.le_of_dvd (by omega : 0 < b) hpb
  have hp2 := hp.two_le
  have hXY : p*b^ℓ = (prod (n+1)+1) + (p-1) := by
    rw [← he, prod_succ, Nat.mul_add, Nat.mul_one, Nat.mul_comm p]
    change prod n * p + p = prod n * p + 1 + (p-1)
    omega
  have support (r : ℕ) (hr : r.Prime) (h : r ∣ p*b^ℓ) : r ∣ b :=
    (hr.dvd_mul.mp h).elim (fun hrp => hrp.trans hpb) hr.dvd_of_dvd_pow
  have hcop : (p*b^ℓ).Coprime (prod (n+1)+1) := by
    refine Nat.coprime_of_dvd' fun r hr hrX hrY => ?_
    have hrb := support r hr hrX
    have hrpow := hrb.trans (dvd_pow_self _ hl.ne_zero)
    rw [hXY] at hrX
    have hra := (Nat.dvd_add_right hrY).mp hrX
    rw [← he] at hrpow
    have hpr : p ≤ r := by
      unfold p
      rw [seq_succ]
      exact Euclid.minFac_min' _ _ (by have := prod_ge_two n; omega) hr.two_le hrpow
    have := Nat.le_of_dvd (show 0 < p-1 by omega) hra
    omega
  have hlarge : (p-1)*b^17 ≤ p*b^ℓ := Nat.mul_le_mul (Nat.sub_le p 1) (Nat.pow_le_pow_right (by omega : 0 < b) hl')
  have hs : 8192 * (p-1) ≤ p*b^ℓ := by
    rw [Nat.mul_comm 8192]
    exact (Nat.mul_le_mul_left _ (show 8192 ≤ b^17 from
      le_trans (by norm_num : 8192 ≤ (6221672 : ℕ)^17) (Nat.pow_le_pow_left hb 17))).trans hlarge
  have h18 : (p-1)^18 ≤ p*b^ℓ := by
    rw [pow_succ, Nat.mul_comm]
    exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega : p-1 ≤ b) 17)).trans hlarge
  have h374 : 2^374 ≤ p*b^ℓ := by
    rw [show 374 = 22*17 by decide, pow_mul]
    exact (Nat.pow_le_pow_left (by omega : 2^22 ≤ b) 17).trans
      ((Nat.le_mul_of_pos_left _ (by omega : 0 < p-1)).trans hlarge)
  apply D _ _ _ (Nat.succ_pos _) (by omega) hXY (by omega) h18 h374 hcop _ hf
  intro r hr hrX
  exact dvd_mul_of_dvd_right ((pow_dvd_pow_of_dvd (support r hr hrX) 11).trans
    (Nat.pow_dvd_pow b (by omega))) p

/-- The bases may be composite. -/
theorem no_adjacent (D : SpectralGap) {n b d ℓ m : ℕ}
    (hl : ℓ.Prime) (hm : m.Prime) (he : prod n + 1 = b^ℓ)
    (hf : prod (n+1) + 1 = d^m) : False := by
  obtain ⟨r, hr, hd, hn⟩ := low_order_next D hl he
  have hm' := exponent_ge_eleven hm hf
  rw [hf] at hd hn
  exact hn ((pow_dvd_pow_of_dvd (hr.dvd_of_dvd_pow hd) 4).trans
    (Nat.pow_dvd_pow d (by omega : 4 ≤ m)))

/-- Reduce an arbitrary proper power to a prime exponent, allowing a composite base. -/
theorem prime_exponent {E b a : ℕ} (ha : 2 ≤ a) (he : E = b^a) :
    ∃ c ℓ : ℕ, ℓ.Prime ∧ E = c^ℓ := by
  obtain ⟨ℓ,hl,t,ht⟩ := Nat.exists_prime_and_dvd (show a ≠ 1 by omega)
  exact ⟨b^t,ℓ,hl,by rw [he,ht,Nat.mul_comm ℓ t,pow_mul]⟩

/-- A proper power is immediately preceded by a stage with at least two
distinct prime factors. The prime predecessor case is unconditional. -/
theorem branch_before (D : SpectralGap) {n d m : ℕ}
    (hm : m.Prime) (hf : prod (n+1) + 1 = d^m) :
    (prod n + 1).primeFactors.Nontrivial := by
  apply (Nat.not_isPrimePow_iff_nontrivial_of_two_le (by have := prod_ge_two n; omega)).mp
  intro h
  obtain ⟨b,ℓ,hl,he⟩ := extract_exponent h (fun hp => no_power_after_prime hp hm hf)
  exact no_adjacent D hl hm he hf

/-- The arithmetic statement for adjacent 7-full integers with a small gap. -/
def SevenGap : Prop :=
    ∀ X Y A : ℕ, 0 < Y → 0 < A → X = Y + A → X ≤ 2*Y →
    A^15 ≤ X → 2^113 ≤ X → X.Coprime Y →
    (∀ r : ℕ, r.Prime → r ∣ X → r^7 ∣ X) →
    (∀ r : ℕ, r.Prime → r ∣ Y → r^7 ∣ Y) → False

/-- The gap equation is primitive at *every* step by minimality. -/
theorem step_sum (n : ℕ) :
    seq (n+1) * (prod n + 1) = (prod (n+1)+1) + (seq (n+1)-1) ∧
    (seq (n+1) * (prod n + 1)).Coprime (prod (n+1)+1) := by
  let p := seq (n+1)
  have hp : p.Prime := seq_nat_prime _
  have hp2 := hp.two_le
  have he : p * (prod n + 1) = (prod (n+1)+1) + (p-1) := by
    rw [prod_succ, Nat.mul_add, Nat.mul_one, Nat.mul_comm p]
    change prod n * p + p = prod n * p + 1 + (p-1)
    omega
  refine ⟨he, Nat.coprime_of_dvd' fun r hr hrX hrY => ?_⟩
  have hrE : r ∣ prod n + 1 := (hr.dvd_mul.mp hrX).elim
    (fun h => h.trans (seq_succ_dvd_euclid n)) id
  change r ∣ p * (prod n + 1) at hrX
  rw [he] at hrX
  have hra := (Nat.dvd_add_right hrY).mp hrX
  have hpr : p ≤ r := by
    unfold p
    rw [seq_succ]
    exact Euclid.minFac_min' _ _ (by have := prod_ge_two n; omega) hr.two_le hrE
  have := Nat.le_of_dvd (show 0 < p-1 by omega) hra
  omega

/-- Two distinct primes each contribute at least k copies of the least
factor in size. A prime power has exponent at least 17 if composite. -/
theorem least_bound {n k : ℕ} (hk : 2 ≤ k) (hk' : 2*k ≤ 17) (h : ¬ Low k n) :
    seq (n+1) ^ (2*k) ≤ prod n + 1 := by
  unfold Low at h
  push Not at h
  let p := seq (n+1)
  have hp : p.Prime := seq_nat_prime _
  have hd : p ∣ prod n + 1 := seq_succ_dvd_euclid n
  have hpk := h p hp hd
  have hpos : 0 < prod n+1 := Nat.succ_pos _
  by_cases hu : IsPrimePow (prod n+1)
  · have hc : ¬ (prod n+1).Prime := by
      intro he
      have hh := (Nat.prime_dvd_prime_iff_eq hp he).mp hd
      have hle := Nat.le_of_dvd hpos hpk
      have hlt := Nat.pow_lt_pow_right hp.one_lt (show 1 < k by omega)
      rw [pow_one] at hlt
      omega
    obtain ⟨b,ℓ,hl,he⟩ := extract_exponent hu hc
    have hpb := Nat.le_of_dvd (show 0 < b by have := base_large hl he; omega)
      (hp.dvd_of_dvd_pow (he ▸ hd))
    rw [he]
    exact (Nat.pow_le_pow_left hpb _).trans (Nat.pow_le_pow_right
      (by have := base_large hl he; omega) (hk'.trans (exponent_ge_seventeen hl he)))
  have hb := (Nat.not_isPrimePow_iff_nontrivial_of_two_le
    (by have := prod_ge_two n; omega : 2 ≤ prod n + 1)).mp hu
  obtain ⟨r,hr,hne⟩ := hb.exists_ne p
  obtain ⟨hr,hrd,_⟩ := Nat.mem_primeFactors.mp hr
  have hpr : p ≤ r := by
    unfold p
    rw [seq_succ]
    exact Euclid.minFac_min' _ _ (by have := prod_ge_two n; omega) hr.two_le hrd
  have hdvd := ((Nat.coprime_primes hp hr).mpr hne.symm).pow k k
  rw [two_mul, pow_add]
  exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hpr k)).trans
    (Nat.le_of_dvd hpos (hdvd.mul_dvd_of_dvd_of_dvd hpk (h r hr hrd)))

/-- Every pair of consecutive stages contains a prime of multiplicity
at most six, including when neither Euclid number is a power. -/
theorem every_pair (D : SevenGap) (n : ℕ) : Low 7 n ∨ Low 7 (n+1) := by
  by_cases hn : n < 11
  · exact .inl (early hn)
  by_contra! h
  have h14 := least_bound (by decide : 2 ≤ 7) (by decide) h.1
  obtain ⟨h0,h1⟩ := h
  unfold Low at h0 h1
  push Not at h0 h1
  let p := seq (n+1)
  have hp : p.Prime := seq_nat_prime _
  have hp2 := hp.two_le
  obtain ⟨he,hc⟩ := step_sum n
  have h15 : (p-1)^15 ≤ p * (prod n + 1) := by
    rw [pow_succ, Nat.mul_comm]
    exact Nat.mul_le_mul (Nat.sub_le _ _) ((Nat.pow_le_pow_left (Nat.sub_le p 1) 14).trans h14)
  have hb := (large_after (le_of_not_gt hn)).trans
    (Nat.mul_le_mul hp2 (Nat.le_succ (prod n)))
  have hy : p * (prod n + 1) ≤ 2 * (prod (n+1)+1) := by
    have hh : p ≤ prod (n+1) := by
      rw [prod_succ]
      exact Nat.le_mul_of_pos_left _ (by have := prod_ge_two n; omega)
    change p * (prod n+1) = prod (n+1)+1 + (p-1) at he
    omega
  apply D _ _ _ (Nat.succ_pos _) (by have := (seq_nat_prime (n+1)).two_le; omega)
    he hy h15 hb hc _ h1
  intro r hr hrX
  have hd := (hr.dvd_mul.mp hrX).elim (fun h => h.trans (seq_succ_dvd_euclid n)) id
  exact dvd_mul_of_dvd_right (h0 r hr hd) _

end DihedralGap

namespace PairRadical

open Real Finset CertifiedPrefix DihedralGap

def rad (m : ℕ) := ∏ r ∈ m.primeFactors, r

/-- Product of the prime divisors occurring exactly once. -/
def simplePart (m : ℕ) := ∏ r ∈ m.primeFactors.filter (fun r => ¬ r^2 ∣ m), r

/-- Arithmetic input supplied by OAI.NumberTheory.ABC.abc. -/
def ABC : Prop := ∀ ε : ℝ, 0 < ε →
  {(a, b, c) : ℕ × ℕ × ℕ | 0 < a ∧ 0 < b ∧ 0 < c ∧
    ({a, b, c} : Set ℕ).Pairwise Nat.Coprime ∧ a + b = c ∧
    (rad (a * b * c) : ℝ) ^ (1 + ε) < c}.Finite

private theorem rad_pos (x : ℕ) : 0 < rad x :=
  prod_pos fun _ hr => (Nat.mem_primeFactors.mp hr).1.pos

private theorem rad_le {x R : ℕ} (hR : 0 < R)
    (h : ∀ r : ℕ, r.Prime → r ∣ x → r ∣ R) : rad x ≤ R := by
  have hs : x.primeFactors ⊆ R.primeFactors := by
    intro r hr
    obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hr
    exact Nat.mem_primeFactors.mpr ⟨hp,h r hp hd,hR.ne'⟩
  exact Nat.le_of_dvd hR ((Finset.prod_dvd_prod_of_subset _ _ id hs).trans
    (Nat.prod_primeFactors_dvd R))

private theorem dvd_rad {r m : ℕ} (hr : r.Prime) (hd : r ∣ m) (hm : 0 < m) :
    r ∣ rad m :=
  dvd_prod_of_mem id (Nat.mem_primeFactors.mpr ⟨hr,hd,hm.ne'⟩)

/-- An integral version, avoiding any uniformity assumption in the exponent. -/
private theorem outside (H : ABC) (k : ℕ) : ∃ M : ℕ, ∀ X Y A : ℕ, M ≤ X →
    0 < A → 0 < Y → X = Y + A → X.Coprime Y →
    X^(k+1) ≤ rad (Y*A*X)^(k+2) := by
  let ε := 1 / ((k:ℝ)+1)
  have he : 0 < ε := by unfold ε; positivity
  obtain ⟨M,hM⟩ := ((H ε he).image (fun z => z.2.2)).bddAbove
  refine ⟨M+1, ?_⟩
  intro X Y A hM' ha hy heq hc
  have hya : Y.Coprime A := Nat.coprime_self_add_right.mp (heq ▸ hc.symm)
  have hax : A.Coprime X := by
    rw [heq, Nat.add_comm]
    exact Nat.coprime_self_add_right.mpr hya.symm
  have hp : ({Y,A,X} : Set ℕ).Pairwise Nat.Coprime := by
    intro u hu v hv hne
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
    rcases hu with rfl|rfl|rfl <;> rcases hv with rfl|rfl|rfl <;>
      first | exact (hne rfl).elim | assumption | exact hya.symm | exact hax.symm | exact hc.symm
  have hle : (X:ℝ) ≤ (rad (Y*A*X):ℝ)^(1+ε) := by
    by_contra! h
    have hu : X ≤ M := hM ⟨(Y,A,X), ⟨hy,ha,by omega,hp,heq.symm,h⟩,rfl⟩
    omega
  have hh := pow_le_pow_left₀ (by positivity) hle (k+1)
  have hei : (1+ε)*((k+1:ℕ):ℝ) = ((k+2:ℕ):ℝ) := by
    unfold ε
    push_cast
    field_simp
    ring
  rw [← Real.rpow_mul_natCast (by positivity), hei, Real.rpow_natCast] at hh
  exact_mod_cast hh

private theorem growing (n : ℕ) : n+2 ≤ prod n := by
  induction n with
  | zero => rw [prod_zero]
  | succ n ih =>
    rw [prod_succ]
    have := Nat.mul_le_mul ih (seq_nat_prime (n+1)).two_le
    omega

/-- Near-full combined radical in every sufficiently late adjacent pair.
The threshold can depend on k. -/
theorem large_pair (H : ABC) (k : ℕ) : ∃ N : ℕ, ∀ n ≥ N,
    (prod n + 1)^k < (rad (prod n + 1) * rad (prod (n+1) + 1))^(k+2) := by
  obtain ⟨M,hM⟩ := outside H k
  refine ⟨M, ?_⟩
  intro n hn
  let p := seq (n+1)
  let E := prod n + 1
  let Y := prod (n+1) + 1
  let R := rad E * rad Y
  have hp : p.Prime := seq_nat_prime _
  have hp2 := hp.two_le
  have hE : 0 < E := Nat.succ_pos _
  have hY : 0 < Y := Nat.succ_pos _
  have hR : 0 < R := Nat.mul_pos (rad_pos _) (rad_pos _)
  have hd : p ∣ E := seq_succ_dvd_euclid n
  have hpe := Nat.le_of_dvd hE hd
  have hg : M ≤ p*E := by
    have h := growing n
    exact le_trans (show M ≤ E by unfold E; omega) (Nat.le_mul_of_pos_left _ hp.pos)
  obtain ⟨he,hc⟩ := step_sum n
  have hr : rad (Y * (p-1) * (p*E)) ≤ (p-1)*R := by
    apply rad_le (Nat.mul_pos (by omega) hR)
    intro r hr h
    rcases hr.dvd_mul.mp h with h | h
    · rcases hr.dvd_mul.mp h with h | h
      · exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_rad hr h hY) _) _
      exact dvd_mul_of_dvd_left h _
    have hrE : r ∣ E := (hr.dvd_mul.mp h).elim (fun t => t.trans hd) id
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_rad hr hrE hE) _) _
  have hh := (hM _ Y (p-1) hg (by omega) hY he hc).trans (Nat.pow_le_pow_left hr _)
  have ht : (p*E)^(k+1) < (p*R)^(k+2) := hh.trans_lt (Nat.pow_lt_pow_left
    (Nat.mul_lt_mul_of_pos_right (by omega : p-1 < p) hR) (by omega))
  apply Nat.lt_of_mul_lt_mul_left (a := p^(k+1) * p)
  calc
    p^(k+1) * p * E^k ≤ p^(k+1) * E * E^k :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hpe)
    _ = (p*E)^(k+1) := by rw [mul_pow, pow_succ E]; ring
    _ < (p*R)^(k+2) := ht
    _ = p^(k+1) * p * R^(k+2) := by rw [mul_pow, pow_succ p (k+1)]

private theorem rad_pow_le {n k : ℕ} (h : ¬ Low k n) : rad (prod n+1)^k ≤ prod n+1 := by
  unfold Low at h
  push Not at h
  unfold rad
  rw [← prod_pow]
  apply Nat.le_of_dvd (Nat.succ_pos _)
  refine prod_dvd_of_isRelPrime ?_ ?_
  · intro r hr s hs hne
    exact Nat.coprime_iff_isRelPrime.mp (((Nat.coprime_primes
      (Nat.mem_primeFactors.mp hr).1 (Nat.mem_primeFactors.mp hs).1).mpr hne).pow k k)
  intro r hr
  exact h r (Nat.mem_primeFactors.mp hr).1 (Nat.mem_primeFactors.mp hr).2.1

/-- Each double occurrence costs two copies in the original integer.
Single occurrences need one extra copy. -/
theorem square_rad (m : ℕ) (hm : 0 < m) : rad m ^ 2 ≤ m * simplePart m := by
  have hs : 0 < simplePart m :=
    prod_pos fun _ hr => (Nat.mem_primeFactors.mp (mem_filter.mp hr).1).1.pos
  unfold rad
  rw [← prod_pow]
  apply Nat.le_of_dvd (Nat.mul_pos hm hs)
  refine prod_dvd_of_isRelPrime ?_ ?_
  · intro r hr s ht hne
    exact Nat.coprime_iff_isRelPrime.mp (((Nat.coprime_primes
      (Nat.mem_primeFactors.mp hr).1 (Nat.mem_primeFactors.mp ht).1).mpr hne).pow 2 2)
  intro r hr
  by_cases hd : r^2 ∣ m
  · exact dvd_mul_of_dvd_left hd _
  rw [sq]
  exact mul_dvd_mul (Nat.mem_primeFactors.mp hr).2.1
    (dvd_prod_of_mem id (mem_filter.mpr ⟨hr,hd⟩))

private theorem small_simple {n : ℕ} (h : simplePart (prod n+1)^7 ≤ prod n + 1) :
    seq (n+1)^4 ≤ prod n + 1 := by
  by_cases hs : Low 2 n
  · obtain ⟨r, hr, hd, hn⟩ := hs
    have hu : r ∣ simplePart (prod n+1) :=
      dvd_prod_of_mem id (mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
        ⟨hr,hd, Nat.succ_ne_zero _⟩, hn⟩)
    have hpos : 0 < simplePart (prod n+1) :=
      prod_pos fun _ ha => (Nat.mem_primeFactors.mp (mem_filter.mp ha).1).1.pos
    have hpr : seq (n+1) ≤ r := by
      rw [seq_succ]
      exact Euclid.minFac_min' _ _ (by have := prod_ge_two n; omega) hr.two_le hd
    exact (Nat.pow_le_pow_left (hpr.trans (Nat.le_of_dvd hpos hu)) 4).trans
      ((Nat.pow_le_pow_right hpos (by decide : 4 ≤ 7)).trans h)
  exact least_bound (by decide : 2 ≤ 2) (by decide) hs

private theorem compare {E R S : ℕ} (hb : E^166 < R^168)
    (hu : R^12 ≤ E^11 * S^6) : E < S^7 := by
  by_contra! h
  have hh : R^168 ≤ E^166 := calc
    R^168 = (R^12)^14 := by rw [← pow_mul]
    _ ≤ (E^11 * S^6)^14 := Nat.pow_le_pow_left hu _
    _ = E^154 * (S^7)^12 := by rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
    _ ≤ E^154 * E^12 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h 12)
    _ = E^166 := by rw [← pow_add]
  exact hb.not_ge hh

/-- If all prime divisors on one side occur at least three times,
the product of those occurring once on the other exceeds E_n^(1/7).
This holds in both time directions with the same threshold. -/
theorem neighbours (H : ABC) : ∃ N : ℕ, ∀ n ≥ N,
    (¬ Low 3 n → prod n+1 < simplePart (prod (n+1)+1)^7) ∧
    (¬ Low 3 (n+1) → prod n+1 < simplePart (prod n+1)^7) := by
  obtain ⟨N,hN⟩ := large_pair H 166
  refine ⟨N, ?_⟩
  intro n hn
  let p := seq (n+1)
  let E := prod n + 1
  let Y := prod (n+1)+1
  have hy : Y ≤ p*E := by
    have he := (step_sum n).1
    unfold Y p E
    omega
  constructor
  · intro h
    have hp : p^6 ≤ E := least_bound (by decide : 2 ≤ 3) (by decide) h
    let S := simplePart Y
    apply compare (hN n hn)
    calc
      (rad E * rad Y)^12 = (rad E^3)^4 * (rad Y^2)^6 := by
        rw [mul_pow, ← pow_mul, ← pow_mul]
      _ ≤ E^4 * (Y*S)^6 := Nat.mul_le_mul (Nat.pow_le_pow_left (rad_pow_le h) _)
        (Nat.pow_le_pow_left (square_rad Y (Nat.succ_pos _)) _)
      _ ≤ E^4 * (p*E*S)^6 := Nat.mul_le_mul_left _
        (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ hy) 6)
      _ = p^6 * (E^10*S^6) := by ring
      _ ≤ E * (E^10*S^6) := Nat.mul_le_mul_right _ hp
      _ = E^11*S^6 := by ring
  · intro h
    let S := simplePart E
    by_cases hS : E < S^7
    · exact hS
    have hp : p^4 ≤ E := small_simple (le_of_not_gt hS)
    apply compare (hN n hn)
    calc
      (rad E * rad Y)^12 = (rad E^2)^6 * (rad Y^3)^4 := by
        rw [mul_pow, ← pow_mul, ← pow_mul]
      _ ≤ (E*S)^6 * Y^4 := Nat.mul_le_mul
        (Nat.pow_le_pow_left (square_rad E (Nat.succ_pos _)) _)
        (Nat.pow_le_pow_left (rad_pow_le h) _)
      _ ≤ (E*S)^6 * (p*E)^4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hy 4)
      _ = p^4 * (E^10*S^6) := by ring
      _ ≤ E * (E^10*S^6) := Nat.mul_le_mul_right _ hp
      _ = E^11*S^6 := by ring

private theorem has_simple {m n : ℕ} (h : m+1 < simplePart (prod n+1)^7) : Low 2 n := by
  by_contra! hf
  unfold Low at hf
  push Not at hf
  have hs : (prod n+1).primeFactors.filter (fun r => ¬ r^2 ∣ prod n+1) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro r hr
    obtain ⟨hr,hd⟩ := mem_filter.mp hr
    exact hd (hf _ (Nat.mem_primeFactors.mp hr).1 (Nat.mem_primeFactors.mp hr).2.1)
  simp [simplePart,hs] at h

theorem late_pair (H : ABC) : ∃ N : ℕ, ∀ n ≥ N, Low 3 n ∨ Low 3 (n+1) := by
  obtain ⟨N,hN⟩ := neighbours H
  refine ⟨N, fun n hn => or_iff_not_imp_left.mpr fun h => ?_⟩
  obtain ⟨r,hr,hd,hs⟩ := has_simple ((hN n hn).1 h)
  exact ⟨r,hr,hd,fun h3 => hs ((Nat.pow_dvd_pow r (by decide : 2 ≤ 3)).trans h3)⟩


/-- The selected prime is removed entirely. All remaining primes here
occur exactly once in the Euclid number. -/
def passed (n : ℕ) :=
  ∏ r ∈ ((prod n + 1).primeFactors.filter (fun r => ¬ r^2 ∣ prod n + 1)).erase
    (seq (n+1)), r

private theorem simple_bound (n : ℕ) :
    simplePart (prod n+1) ≤ seq (n+1) * passed n := by
  let T := (prod n+1).primeFactors.filter (fun r => ¬ r^2 ∣ prod n+1)
  change (∏ r ∈ T, r) ≤ seq (n+1) * ∏ r ∈ T.erase (seq (n+1)), r
  by_cases h : seq (n+1) ∈ T
  · exact (mul_prod_erase T id h).symm.le
  rw [erase_eq_of_notMem h]
  exact Nat.le_mul_of_pos_left _ (seq_nat_prime _).pos

private theorem repeated {n : ℕ} (h : ¬ Squarefree (prod n+1)) :
    seq (n+1)^2 * simplePart (prod n+1) ≤ prod n + 1 := by
  rw [Nat.squarefree_iff_prime_squarefree] at h
  push Not at h
  obtain ⟨r, hr, hd⟩ := h
  have hp : seq (n+1) ≤ r := by
    rw [seq_succ]
    exact Euclid.minFac_min' _ _ (by have := prod_ge_two n; omega) hr.two_le
      ((dvd_mul_right r r).trans hd)
  have hc : r.Coprime (simplePart (prod n+1)) := by
    apply Nat.coprime_prod_right_iff.mpr
    intro q hq
    obtain ⟨hq,hq'⟩ := mem_filter.mp hq
    apply (Nat.coprime_primes hr (Nat.mem_primeFactors.mp hq).1).mpr
    rintro rfl
    exact hq' (by rwa [sq])
  have hs : simplePart (prod n+1) ∣ prod n+1 :=
    (prod_dvd_prod_of_subset _ _ id (filter_subset _ _)).trans (Nat.prod_primeFactors_dvd _)
  rw [← sq] at hd
  exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hp 2)).trans
    (Nat.le_of_dvd (Nat.succ_pos _) ((hc.pow_left 2).mul_dvd_of_dvd_of_dvd hd hs))

private theorem squarefree_case {n : ℕ} (hs : Squarefree (prod n+1))
    (h : ¬ (prod n+1).Prime) : prod n+1 < passed n ^ 2 := by
  have hrad : rad (prod n+1) = prod n+1 := Nat.prod_primeFactors_of_squarefree hs
  have hb := square_rad (prod n+1) (Nat.succ_pos _)
  rw [hrad, sq] at hb
  have hu := (Nat.le_of_mul_le_mul_left hb (Nat.succ_pos _)).trans (simple_bound n)
  have hh : ¬ IsPrimePow (prod n+1) :=
    fun ht => h (Nat.squarefree_and_prime_pow_iff_prime.mp ⟨hs,ht⟩)
  obtain ⟨r, hr, hne⟩ := ((Nat.not_isPrimePow_iff_nontrivial_of_two_le
    (by have := prod_ge_two n; omega : 2 ≤ prod n+1)).mp hh).exists_ne (seq (n+1))
  obtain ⟨hr, hd,_⟩ := Nat.mem_primeFactors.mp hr
  have hpr : seq (n+1) < r := by
    refine lt_of_le_of_ne ?_ hne.symm
    rw [seq_succ]
    exact Euclid.minFac_min' _ _ (by have := prod_ge_two n; omega) hr.two_le hd
  have hc := (Nat.coprime_primes (seq_nat_prime (n+1)) hr).mpr hne.symm
  have ht := Nat.le_of_dvd (Nat.succ_pos _)
    (hc.mul_dvd_of_dvd_of_dvd (seq_succ_dvd_euclid n) hd)
  have ht' := Nat.le_of_mul_le_mul_left (ht.trans hu) (seq_nat_prime _).pos
  rw [sq]
  exact hu.trans_lt (Nat.mul_lt_mul_of_pos_right (hpr.trans_le ht') (hr.pos.trans_le ht'))

set_option maxHeartbeats 800000 in
/-- A prime predecessor gives 3 + (2P+1)^2 = 4Y. -/
private theorem after_prime (H : ABC) : ∃ N : ℕ, ∀ n ≥ N,
    (prod n+1).Prime → Low 8 (n+1) := by
  obtain ⟨M,hM⟩ := outside H 3
  refine ⟨M+12^40+1, ?_⟩
  intro n hn hprime
  by_contra hf
  let t := 2*prod n + 1
  let Y := prod (n+1)+1
  let X := 4*Y
  have ht : 0 < t := Nat.succ_pos _
  have hy : 0 < Y := Nat.succ_pos _
  have hx : 0 < X := by unfold X; positivity
  have hbig : M + 12^40 < X := by
    have := growing (n+1)
    unfold X Y
    omega
  have he : X = 3 + t^2 := by
    unfold X Y t
    rw [prod_succ, seq_succ, euclid_minFac_self_of_prime hprime]
    ring
  have h3 : Nat.Coprime 3 Y := by
    rw [Nat.prime_three.coprime_iff_not_dvd]
    unfold Y
    rw [Nat.dvd_add_right (EuclidClasses.three_dvd_prod (Nat.succ_pos _))]
    decide
  have hc : X.Coprime 3 := (Nat.Coprime.mul_right (by decide : Nat.Coprime 3 4) h3).symm
  have hr : rad (3*t^2*X) ≤ 12*t*rad Y := by
    have := rad_pos Y
    apply rad_le (by positivity)
    intro r hp hd
    rcases hp.dvd_mul.mp hd with ha|ha
    · rcases hp.dvd_mul.mp ha with h|h
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (h.trans (by decide : 3 ∣ 12)) _) _
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hp.dvd_of_dvd_pow h) _) _
    rcases hp.dvd_mul.mp ha with h|h
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (h.trans (by decide : 4 ∣ 12)) _) _
    exact dvd_mul_of_dvd_right (dvd_rad hp h hy) _
  have ha := (hM X 3 (t^2) (by omega) (by positivity) (by decide) he hc).trans
    (Nat.pow_le_pow_left hr _)
  have ht2 : t^2 ≤ X := by omega
  have hR : rad Y ^ 8 ≤ X := (rad_pow_le hf).trans (show Y ≤ X by unfold X; omega)
  have hu : X^7 * X^25 ≤ 12^40 * X^25 := calc
    _ = (X^4)^8 := by ring
    _ ≤ ((12*t*rad Y)^5)^8 := Nat.pow_le_pow_left ha 8
    _ = 12^40 * (t^2)^20 * (rad Y^8)^5 := by ring
    _ ≤ 12^40 * X^20 * X^5 := Nat.mul_le_mul
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ht2 _)) (Nat.pow_le_pow_left hR _)
    _ = _ := by ring
  have := (Nat.le_self_pow (by decide : 7 ≠ 0) X).trans
    (Nat.le_of_mul_le_mul_right hu (pow_pos hx 25))
  omega

set_option maxHeartbeats 600000 in
/-- All sufficiently late 8-full stages force a large product of simple
prime factors *passed over by the greedy rule* one stage earlier. -/
theorem passed_before (H : ABC) : ∃ N : ℕ, ∀ n ≥ N,
    ¬ Low 8 (n+1) → prod n+1 < passed n ^ 2 := by
  obtain ⟨N,hN⟩ := large_pair H 94
  obtain ⟨M,hM⟩ := after_prime H
  refine ⟨max N M, ?_⟩
  intro n hn hf
  by_cases hs : Squarefree (prod n+1)
  · exact squarefree_case hs (fun hp => hf (hM n (by omega) hp))
  by_contra! hsmall
  let E := prod n+1
  let Y := prod (n+1)+1
  let p := seq (n+1)
  let S := simplePart E
  let U := passed n
  have hy : rad Y ^ 8 ≤ p * E := (rad_pow_le hf).trans (by
    unfold p E
    rw [(step_sum n).1]
    omega)
  have hS : S ≤ p*U := simple_bound n
  have hS' : p^2*S ≤ E := repeated hs
  have hU : U^2 ≤ E := hsmall
  have hh : (rad E * rad Y)^48 ≤ E^47 := calc
    _ = (rad E^2)^24 * (rad Y^8)^6 := by rw [← pow_mul, ← pow_mul, mul_pow]
    _ ≤ (E*S)^24 * (p*E)^6 := Nat.mul_le_mul
      (Nat.pow_le_pow_left (square_rad E (Nat.succ_pos _)) 24) (Nat.pow_le_pow_left hy 6)
    _ = E^30 * S^14 * S^10 * p^6 := by ring
    _ ≤ E^30 * (p*U)^14 * S^10 * p^6 := by gcongr
    _ = E^30 * (U^2)^7 * (p^2*S)^10 := by ring
    _ ≤ E^30 * E^7 * E^10 := Nat.mul_le_mul
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hU 7)) (Nat.pow_le_pow_left hS' 10)
    _ = _ := by ring
  have h := Nat.pow_le_pow_left hh 2
  rw [← pow_mul, ← pow_mul] at h
  exact (hN n (by omega)).not_ge h

private theorem compare_passed {R E U : ℕ} (h : E^508 < R^(508+2))
    (hU : U^5 ≤ E^4) (hr : R^102 ≤ E^76 * U^32) : False := by
  apply h.not_ge
  calc
    R^(508+2) = (R^102)^5 := by rw [← pow_mul]
    _ ≤ (E^76 * U^32)^5 := Nat.pow_le_pow_left hr _
    _ = E^380 * (U^5)^32 := by rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
    _ ≤ E^380 * (E^4)^32 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hU 32)
    _ = E^508 := by rw [← pow_mul, ← pow_add]

set_option maxHeartbeats 600000 in
/-- A 17-full successor permits a repeated factor only if a large
product of simple prime factors was passed over. -/
theorem squarefree_before (H : ABC) : ∃ N : ℕ, ∀ n ≥ N,
    ¬ Low 17 (n+1) → passed n ^ 5 ≤ (prod n+1)^4 → Squarefree (prod n+1) := by
  obtain ⟨N,hN⟩ := large_pair H 508
  refine ⟨N, ?_⟩
  intro n hn hf hu
  by_contra hs
  let E := prod n+1
  let Y := prod (n+1)+1
  let p := seq (n+1)
  let S := simplePart E
  let U := passed n
  have hy : rad Y ^ 17 ≤ p * E := (rad_pow_le hf).trans (by
    unfold p E
    rw [(step_sum n).1]
    omega)
  have hS : S ≤ p*U := simple_bound n
  have hS' : p^2*S ≤ E := repeated hs
  have hU : U^5 ≤ E^4 := hu
  apply compare_passed (hN n hn) hU
  calc
    (rad E * rad Y)^102 = (rad E^2)^51 * (rad Y^17)^6 := by
      rw [← pow_mul, ← pow_mul, mul_pow]
    _ ≤ (E*S)^51 * (p*E)^6 := Nat.mul_le_mul
      (Nat.pow_le_pow_left (square_rad E (Nat.succ_pos _)) 51) (Nat.pow_le_pow_left hy 6)
    _ = E^57 * S^32 * S^19 * p^6 := by ring
    _ ≤ E^57 * (p*U)^32 * S^19 * p^6 := by gcongr
    _ = E^57 * U^32 * (p^2*S)^19 := by ring
    _ ≤ E^57 * U^32 * E^19 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hS' 19)
    _ = E^76 * U^32 := by ring

/-- For a proper power the exception to the large product bound forces
an alternative prime choice modulo the missing exponent at this very step. -/
theorem choice_before (H : ABC) : ∃ N : ℕ, ∀ n ≥ N, ∀ b ℓ : ℕ, ℓ.Prime →
    prod (n+1)+1 = b^ℓ → passed n ^ 5 ≤ (prod n+1)^4 →
    Squarefree (prod n+1) ∧ Choice ℓ n := by
  obtain ⟨N,hN⟩ := squarefree_before H
  refine ⟨N, ?_⟩
  intro n hn b ℓ hl he hu
  have h17 := exponent_ge_seventeen hl he
  have hf : ¬ Low 17 (n+1) := by
    rintro ⟨r, hr, hd, hn'⟩
    rw [he] at hd hn'
    exact hn' ((pow_dvd_pow_of_dvd (hr.dvd_of_dvd_pow hd) 17).trans
      (Nat.pow_dvd_pow b h17))
  have hs := hN n hn hf hu
  refine ⟨hs, choice_of_fixed_step hl (fun hd =>
    exponent_absent (prod_squarefree (n+1)) hl he
      (hd.trans (HeadDynamics.prod_dvd_prod_of_le (Nat.le_succ n)))) ?_⟩
  let E := prod n+1
  let p := seq (n+1)
  have hp : p.Prime := seq_nat_prime _
  have hE : 0 < E := Nat.succ_pos _
  have hrad : rad E = E := Nat.prod_primeFactors_of_squarefree hs
  have hb := square_rad E hE
  rw [hrad, sq] at hb
  have hu' : E ≤ p * passed n :=
    (Nat.le_of_mul_le_mul_left hb hE).trans (simple_bound n)
  have he5 : E ≤ p^5 := by
    apply Nat.le_of_mul_le_mul_right _ (pow_pos hE 4)
    calc
      E * E^4 = E^5 := by ring
      _ ≤ (p * passed n)^5 := Nat.pow_le_pow_left hu' _
      _ ≤ p^5 * E^4 := by rw [mul_pow]; exact Nat.mul_le_mul_left _ hu
  apply (order_alternative hl he hp (seq_dvd_prod _ _ (le_refl _))).resolve_left
  intro hd
  have hpb : p ≤ b := by
    have := base_large hl he
    exact (Nat.le_of_dvd (by omega : 0 < b-1) hd).trans (Nat.sub_le _ _)
  have hb' : p^17 ≤ p^6 := calc
    p^17 ≤ b^17 := Nat.pow_le_pow_left hpb _
    _ ≤ b^ℓ := Nat.pow_le_pow_right (hp.pos.trans_le hpb) h17
    _ = prod (n+1)+1 := he.symm
    _ ≤ p * E := by unfold p E; rw [(step_sum n).1]; omega
    _ ≤ p * p^5 := Nat.mul_le_mul_left _ he5
    _ = _ := by ring
  exact (Nat.pow_lt_pow_right hp.one_lt (show 6 < 17 by decide)).not_ge hb'

/-! ## Prime divisors of geometric sums outside a prescribed set

Use the primitive sum 1 + (X^d - 1) = X^d from the repunit argument.
B may depend on both X and d. Only its size matters.
-/

open GeometricOrders

private theorem simple_le_outside {Y B : ℕ} (hB : 0 < B) :
    simplePart Y ≤ B * outsideProduct Y B := by
  have hp : 0 < outsideProduct Y B :=
    prod_pos fun _ hr => (Nat.mem_primeFactors.mp (mem_filter.mp hr).1).1.pos
  apply Nat.le_of_dvd (Nat.mul_pos hB hp)
  refine prod_dvd_of_isRelPrime ?_ ?_
  · intro r hr s hs hne
    exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes
      (Nat.mem_primeFactors.mp (mem_filter.mp hr).1).1
      (Nat.mem_primeFactors.mp (mem_filter.mp hs).1).1).mpr hne)
  intro r hr
  obtain ⟨hr,hs⟩ := mem_filter.mp hr
  by_cases h : r ∣ B
  · exact dvd_mul_of_dvd_left h _
  exact dvd_mul_of_dvd_right (dvd_prod_of_mem id (mem_filter.mpr ⟨hr,hs,h⟩)) _

/-- Uniform in the length and the excluded primes. The threshold is on
the power, so this also applies to fixed bases and increasing lengths. -/
theorem power_gap (H : ABC) : ∃ T : ℕ, ∀ X d B : ℕ, 1 < X → 0 < d → T ≤ X^d →
    0 < B → (X^2 * B)^10 * (X^d)^2 ≤ (X^d)^9 →
    X^d ≤ outsideProduct (X^d-1) B ^ 5 := by
  obtain ⟨T,hT⟩ := outside H 18
  refine ⟨T, ?_⟩
  intro X d B hx hd ht hb hsize
  let M := X^d
  let Y := M-1
  let U := outsideProduct Y B
  have hm : 1 < M := Nat.one_lt_pow hd.ne' hx
  have hy : 0 < Y := Nat.sub_pos_of_lt hm
  have he : M = Y+1 := (Nat.sub_add_cancel hm.le).symm
  have hc : M.Coprime Y := by rw [he]; exact (Nat.coprime_self_add_right.mpr
      (Nat.coprime_one_right _)).symm
  have hr : rad (Y*1*M) ≤ X * rad Y := by
    apply rad_le (Nat.mul_pos (by omega) (rad_pos _))
    intro p hp h
    rw [mul_one] at h
    rcases hp.dvd_mul.mp h with h|h
    · exact dvd_mul_of_dvd_right (dvd_rad hp h hy) _
    exact dvd_mul_of_dvd_left (hp.dvd_of_dvd_pow h) _
  have hs : (X * rad Y)^2 ≤ X^2 * B * M * U := by
    rw [mul_pow]
    calc
      _ ≤ X^2 * (M * (B * U)) := Nat.mul_le_mul_left _
        ((square_rad Y hy).trans (Nat.mul_le_mul (Nat.sub_le _ _) (simple_le_outside hb)))
      _ = _ := by ring
  have hh : M^19 ≤ (X^2 * B)^10 * M^10 * U^10 := calc
    M^19 ≤ (X * rad Y)^20 :=
      (hT M Y 1 ht (by decide) hy he hc).trans (Nat.pow_le_pow_left hr _)
    _ = ((X * rad Y)^2)^10 := by rw [← pow_mul]
    _ ≤ (X^2 * B * M * U)^10 := Nat.pow_le_pow_left hs _
    _ = _ := by rw [mul_pow, mul_pow]
  have hm' : 0 < M := by omega
  apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (Nat.zero_le (U^5))
  apply Nat.le_of_mul_le_mul_left _ (pow_pos hm' 19)
  calc
    M^19 * M^2 ≤ (X^2 * B)^10 * M^10 * U^10 * M^2 := Nat.mul_le_mul_right _ hh
    _ = (X^2 * B)^10 * M^2 * (M^10 * U^10) := by ring
    _ ≤ M^9 * (M^10 * U^10) := Nat.mul_le_mul_right _ hsize
    _ = M^19 * (U^5)^2 := by ring

/-- For sufficiently late n there is one bound for all lengths m q^(k+1).
The excluded primes include the previous layer and the entire Mersenne
number used by the fixed divisor test. -/
theorem fresh_mass (H : ABC) : ∃ N : ℕ, ∀ n ≥ N, ∀ q : ℕ, 5 ≤ q → ∀ k m : ℕ, 0 < m →
    (prod n + 1)^(m*q^(k+1)) ≤ (∏ r ∈ fresh n q k m, r)^5 := by
  obtain ⟨T,hT⟩ := power_gap H
  refine ⟨T+1024, ?_⟩
  intro n hn q hq k m hm
  let E := prod n + 1
  let X := E^(m*q^k)
  let D := m*q^(k+1)
  have hg := growing n
  have he : 1024 ≤ E := by unfold E; omega
  have hq' : 0 < q := by omega
  have hd : 0 < D := Nat.mul_pos hm (pow_pos hq' _)
  have hx : E ≤ X := Nat.le_self_pow (Nat.mul_pos hm (pow_pos hq' k)).ne' _
  have hpos : 0 < X := by omega
  have h2 := Nat.one_lt_pow hd.ne' (show 1 < (2:ℕ) by decide)
  have hXD : E^D = X^q := by unfold D X; rw [pow_succ q k,← mul_assoc,pow_mul E (m*q^k) q]
  change E^D ≤ outsideProduct (E^D-1) ((X-1)*(2^D-1)) ^ 5
  rw [hXD]
  refine hT X q ((X-1)*(2^D-1)) (by omega) hq' (le_trans (show T ≤ X by unfold E at *; omega)
    (Nat.le_self_pow hq'.ne' _)) (Nat.mul_pos (by omega) (by omega)) ?_
  have hB : X^2 * ((X-1) * (2^D-1)) ≤ X^3 * 2^D := by
    rw [pow_succ X 2, mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _))
  have hl : (2:ℕ)^10 ≤ E := he
  have hleft : (X^3)^10 ≤ (X^q)^6 := by
    rw [← pow_mul X 3 10,← pow_mul X q 6]
    exact Nat.pow_le_pow_right hpos (by omega)
  have hright : ((2:ℕ)^D)^10 ≤ X^q := by
    rw [← pow_mul,Nat.mul_comm D 10,pow_mul,← hXD]
    exact Nat.pow_le_pow_left hl _
  calc
    _ ≤ (X^3 * 2^D)^10 * (X^q)^2 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hB 10)
    _ ≤ (X^q)^6 * X^q * (X^q)^2 := by
      rw [mul_pow]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul hleft hright)
    _ = (X^q)^9 := by ring

/-- At a missing prime, each layer either gives a future branching step
fixing P modulo the entire prime power, or consists entirely of missed
primes, with a quantitative lower bound on their product. -/
theorem layers (H : ABC) : ∃ N : ℕ, ∀ n ≥ N, ∀ q : ℕ, 5 ≤ q → q.Prime → (∀ i, ¬ q ∣ prod i) →
    ∀ k m : ℕ, 0 < m → (∃ i > n, seq (i+1) ∈ fresh n q k m ∧
        prod (i+1) ≡ prod i [MOD q^(k+1)] ∧ Choice q i) ∨
      ((prod n + 1)^(m*q^(k+1)) ≤ (∏ r ∈ fresh n q k m, r)^5 ∧
        ∀ r ∈ fresh n q k m, ∀ j, seq j ≠ r) := by
  obtain ⟨N,hN⟩ := fresh_mass H
  refine ⟨N, ?_⟩
  intro n hn q hq hp ha k m hpos
  by_cases h : ∃ r ∈ fresh n q k m, ∃ j, seq j = r
  · obtain ⟨r,hr,(_|i),hj⟩ := h
    · exact False.elim (outside_bag hr (hj ▸ seq_dvd_prod 0 n (Nat.zero_le _)))
    obtain ⟨hi,hm,hc⟩ := selected hp hr hj (ha i)
    exact .inl ⟨i,hi,hj.symm ▸ hr,hm,hc⟩
  exact .inr ⟨hN n hn q hq k m hpos,fun r hr j hj => h ⟨r,hr,j,hj⟩⟩

/-- For each fixed prime power, at least (D+1)/10 distinct primes
occur across the first D multiples. -/
theorem many (H : ABC) : ∃ N : ℕ, ∀ n ≥ N, ∀ q : ℕ, 5 ≤ q → q.Prime →
    ∀ k D : ℕ, 0 < D → D+1 ≤ 10 * (pool n q k D).card := by
  obtain ⟨N,hN⟩ := fresh_mass H
  exact ⟨N,fun n hn q hq hp k D hD => pool_card hp hD (hN n hn q hq k)⟩

/-- Most lengths retain a large product of simple primes even after
removing every prime shared with the next Euclid number at that length. -/
theorem separated_lengths (H : ABC) : ∃ N : ℕ, ∀ n ≥ N, ∀ t : ℕ, 2 ≤ t →
    (GeometricOverlap.exceptions n t).card ≤ 960*t := by
  obtain ⟨N,hN⟩ := fresh_mass H
  refine ⟨N,fun n hn t ht => GeometricOverlap.few_exceptions ht ?_⟩
  intro d hd
  simpa only [zero_add,pow_one,one_mul] using hN n hn d hd 0 1 (by decide)

end PairRadical
