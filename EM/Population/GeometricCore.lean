import EM.Population.GeometricWindows

/-!
# Coprimality of normalized geometric sums

Remove the denominator of the geometric mean S(d,n)/d and all powers
of two. At any odd prime p with p-1 dividing d the resulting numerator
detects exactly the stages with p dividing neither Pₙ nor Eₙ.

The length d = n! works eventually at every fixed prime. The resulting
single sequence has a dichotomy between eventual divisibility by one
prime and eventual coprimality with every fixed integer.
-/

open Finset Mullin MullinGroup HeadDynamics QuadraticWindows GeometricWindows
open Filter hiding seq

namespace GeometricCore

def numerator (d n : ℕ) := series d n / Nat.gcd (series d n) d

def core (d n : ℕ) := (numerator d n).divMaxPow 2

def term (n : ℕ) := core n.factorial n

theorem core_dvd_series (d n : ℕ) : core d n ∣ series d n := by
  have hn : core d n ∣ numerator d n :=
    ⟨_,(Nat.divMaxPow_mul_pow_padicValNat 2 (numerator d n)).symm⟩
  exact hn.trans ⟨_,(Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)).symm⟩

theorem series_pos {d : ℕ} (hd : 0 < d) (n : ℕ) : 0 < series d n := by
  exact sum_pos (fun _ _ => by positivity) (nonempty_range_iff.mpr hd.ne')

theorem numerator_pos {d : ℕ} (hd : 0 < d) (n : ℕ) : 0 < numerator d n :=
  Nat.div_pos (Nat.le_of_dvd (series_pos hd n) (Nat.gcd_dvd_left _ _))
    (Nat.gcd_pos_of_pos_left _ (series_pos hd n))

theorem core_odd {d : ℕ} (hd : 0 < d) (n : ℕ) : ¬ 2 ∣ core d n :=
  Nat.not_dvd_divMaxPow (by decide) (numerator_pos hd n).ne'

theorem term_pos (n : ℕ) : 0 < term n :=
  Nat.pos_of_ne_zero fun he => core_odd (Nat.factorial_pos n) n (show 2 ∣ term n by rw [he]; exact dvd_zero _)

variable {q : ℕ} [Fact q.Prime]

theorem val_core (hq : q ≠ 2) {d : ℕ} (hd : 0 < d) (n : ℕ) :
    padicValNat q (core d n) = padicValNat q (series d n) - padicValNat q d := by
  have hp := (Fact.out : q.Prime)
  have he : ¬ q ∣ 2 ^ padicValNat 2 (numerator d n) :=
    fun h => hq ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h))
  have hs : core d n * 2 ^ padicValNat 2 (numerator d n) = numerator d n :=
    Nat.divMaxPow_mul_pow_padicValNat _ _
  have hn : core d n ≠ 0 := fun h => core_odd hd n (h ▸ dvd_zero 2)
  have hv := congrArg (padicValNat q) hs
  rw [padicValNat.mul hn (by positivity),padicValNat.eq_zero_of_not_dvd he,add_zero] at hv
  rw [hv,numerator,padicValNat.div_of_dvd (Nat.gcd_dvd_left _ _),
    ← Nat.factorization_def _ hp,← Nat.factorization_def _ hp,← Nat.factorization_def _ hp,
    Nat.factorization_gcd (series_pos hd n).ne' hd.ne',Finsupp.inf_apply]
  omega

private theorem val_identity {d : ℕ} (hd : 0 < d) (n : ℕ) :
    padicValNat q ((prod n + 1)^d - 1) =
      padicValNat q (series d n) + padicValNat q (prod n) := by
  rw [← series_spec,Nat.add_sub_cancel,padicValNat.mul (series_pos hd n).ne'
    (show prod n ≠ 0 by have := prod_ge_two n; omega)]

/-- At every captured odd prime cancellation of d is exact, regardless
of the size of the prime relative to d. -/
theorem after_val (hq : q ≠ 2) {d n : ℕ} (hd : 0 < d) (hb : InBag n q) :
    padicValNat q (series d n) = padicValNat q d := by
  have hp := (Fact.out : q.Prime)
  have hu : q ∣ prod n := (ZMod.natCast_eq_zero_iff _ _).mp (inBag_iff_zero.mp hb)
  have hh : ¬ q ∣ prod n + 1 := fun h =>
    hp.ne_one (Nat.dvd_one.mp ((Nat.dvd_add_right hu).mp h))
  have ht := padicValNat.pow_sub_pow (hp.odd_of_ne_two hq)
    (show 1 < prod n+1 by have := prod_ge_two n; omega)
    (by simpa using hu) hh hd.ne'
  rw [one_pow,Nat.add_sub_cancel,val_identity hd] at ht
  omega

theorem after (hq : q ≠ 2) {d n : ℕ} (hd : 0 < d) (hb : InBag n q) :
    ¬ q ∣ core d n := by
  have hn : core d n ≠ 0 := fun h => core_odd hd n (h ▸ dvd_zero 2)
  rw [dvd_iff_padicValNat_ne_zero hn,val_core hq hd,after_val hq hd hb]
  simp

/-- At an absent prime away from hits, cancellation of the length
leaves exactly the valuation of the Fermat difference. -/
theorem away_val (hq : q ≠ 2) {d n : ℕ} (hd : 0 < d) (hm : q-1 ∣ d)
    (ha : ¬ InBag n q) (hh : ¬ q ∣ prod n + 1) :
    padicValNat q (core d n) = padicValNat q ((prod n + 1)^(q-1) - 1) := by
  have hp := (Fact.out : q.Prime)
  have h1 : 0 < q-1 := by have := hp.two_le; omega
  have hv : ¬ q ∣ q-1 := fun h => by have := Nat.le_of_dvd h1 h; omega
  have hz : ¬ q ∣ prod n :=
    fun h => ha (inBag_iff_zero.mpr ((ZMod.natCast_eq_zero_iff _ _).mpr h))
  have hu : q ∣ (prod n + 1)^(q-1) - 1 := by
    rw [← series_spec,Nat.add_sub_cancel]
    exact dvd_mul_of_dvd_left (absent (dvd_refl _) ha hh) _
  have hy : 1 < (prod n + 1)^(q-1) :=
    Nat.one_lt_pow h1.ne' (by have := prod_ge_two n; omega)
  obtain ⟨k,rfl⟩ := hm
  have hk : k ≠ 0 := (Nat.pos_of_mul_pos_left hd).ne'
  have ht := padicValNat.pow_sub_pow (hp.odd_of_ne_two hq) hy hu
    (fun h => hh (hp.dvd_of_dvd_pow h)) hk
  rw [one_pow,← pow_mul,val_identity hd,padicValNat.eq_zero_of_not_dvd hz,add_zero] at ht
  rw [val_core hq hd,ht,padicValNat.mul h1.ne' hk,padicValNat.eq_zero_of_not_dvd hv]
  omega

theorem dvd_core_iff (hq : q ≠ 2) {d : ℕ} (hd : 0 < d) (hm : q-1 ∣ d) (n : ℕ) :
    q ∣ core d n ↔ ¬ InBag n q ∧ ¬ q ∣ prod n + 1 := by
  have hn : core d n ≠ 0 := fun h => core_odd hd n (h ▸ dvd_zero 2)
  have hp := (Fact.out : q.Prime)
  constructor
  · intro h
    refine ⟨fun hb => after hq hd hb h,fun hh => ?_⟩
    have hu : ¬ q ∣ series d n := by
      rw [← ZMod.natCast_eq_zero_iff,hit hd hh]
      exact one_ne_zero
    rw [dvd_iff_padicValNat_ne_zero hn,val_core hq hd,padicValNat.eq_zero_of_not_dvd hu] at h
    exact h (Nat.zero_sub _)
  rintro ⟨ha,hh⟩
  have h1 : 0 < q-1 := by have := hp.two_le; omega
  have hy : 1 < (prod n + 1)^(q-1) :=
    Nat.one_lt_pow h1.ne' (by have := prod_ge_two n; omega)
  rw [dvd_iff_padicValNat_ne_zero hn,away_val hq hd hm ha hh,
    ← dvd_iff_padicValNat_ne_zero (Nat.sub_ne_zero_of_lt hy),← series_spec,Nat.add_sub_cancel]
  exact dvd_mul_of_dvd_left (absent (dvd_refl _) ha hh) _

theorem dvd_term_iff (hq : q ≠ 2) {n : ℕ} (h : q ≤ n+1) :
    q ∣ term n ↔ ¬ InBag n q ∧ ¬ q ∣ prod n + 1 := by
  have := (Fact.out : q.Prime).two_le
  exact dvd_core_iff hq (Nat.factorial_pos n) (Nat.dvd_factorial (by omega) (by omega)) n

theorem absent_pair (hq : q ≠ 2) {n : ℕ} (h : q ≤ n+1) :
    q ∣ term n * term (n+1) ↔ ¬ InBag (n+1) q := by
  have hp := (Fact.out : q.Prime)
  rw [hp.dvd_mul,dvd_term_iff hq h,dvd_term_iff hq (show q ≤ n+1+1 by omega)]
  constructor
  · rintro (⟨ha,hh⟩|⟨ha,_⟩)
    · rintro ⟨i,hi,he⟩
      rcases eq_or_lt_of_le hi with rfl|hlt
      · exact hh (he ▸ QuadraticStep.seq_succ_dvd_euclid n)
      exact ha ⟨i,by omega,he⟩
    exact ha
  intro ha
  by_cases hh : q ∣ prod n + 1
  · refine .inr ⟨ha,fun ht => ?_⟩
    have hu := Nat.dvd_gcd hh ht
    rw [(coprime_euclid_succ n).gcd_eq_one] at hu
    exact hp.ne_one (Nat.dvd_one.mp hu)
  exact .inl ⟨fun hb => ha (inBag_mono hb),hh⟩

/-- Each permanently missed prime divides every term past a threshold. -/
theorem eventual_dvd (hm : q ∈ MissingPrimes) :
    ∀ᶠ n in atTop, q ∣ term n := by
  have h2 : q ≠ 2 := fun h => hm.2 0 (seq_zero.trans h.symm)
  obtain ⟨B,hB⟩ := SecondChances.exists_stage_no_hit (Set.finite_singleton q)
  filter_upwards [eventually_ge_atTop B,eventually_ge_atTop q] with n hn hq
  exact (dvd_term_iff h2 (by omega)).mpr ⟨fun ⟨i,_,he⟩ => hm.2 i he,
    hB n hn q (Set.mem_singleton _) hm.1⟩

/-- Conversely a captured prime is excluded immediately and permanently. -/
theorem avoids {n : ℕ} (hb : InBag n q) : ¬ q ∣ term n := by
  by_cases h : q = 2
  · subst q
    exact core_odd (Nat.factorial_pos _) _
  exact after h (Nat.factorial_pos _) hb

/-- Divisibility stabilizes at each prime, with value exactly the
indicator of the missing set. -/
theorem stabilization (q : ℕ) [Fact q.Prime] :
    ∀ᶠ n in atTop, q ∣ term n ↔ q ∈ MissingPrimes := by
  by_cases h : ∀ i, seq i ≠ q
  · have hm : q ∈ MissingPrimes := ⟨Fact.out,h⟩
    exact (eventual_dvd hm).mono fun _ hd => iff_of_true hd hm
  push Not at h
  obtain ⟨i,hi⟩ := h
  filter_upwards [eventually_ge_atTop i] with n hn
  exact iff_of_false (avoids (q := q) ⟨i,hn,hi⟩) (fun hm => hm.2 i hi)

/-- Under MC every fixed positive integer is eventually coprime to this
one sequence, including integers taken from earlier terms. -/
theorem eventually_coprime (h : MullinConjecture) {r : ℕ} (hr : 0 < r) :
    ∀ᶠ n in atTop, Nat.Coprime r (term n) := by
  have ht := mullin_iff_head_tendsto.mp h
  filter_upwards [ht.eventually (eventually_gt_atTop r)] with n hn
  apply Nat.coprime_of_dvd
  intro p hp hd
  let : Fact p.Prime := ⟨hp⟩
  exact avoids (inBag_of_prime_lt_head hp ((Nat.le_of_dvd hr hd).trans_lt hn))

def CoprimePairs : Prop :=
  ∀ B : ℕ, ∃ i ≥ B, ∃ j > i, Nat.Coprime (term i) (term j)

theorem mullin_iff_coprimePairs : MullinConjecture ↔ CoprimePairs := by
  constructor
  · intro hm B
    obtain ⟨j,hj,hc⟩ := ((eventually_gt_atTop B).and (eventually_coprime hm (term_pos B))).exists
    exact ⟨B,le_rfl,j,hj,hc⟩
  intro h q hq
  have hp := (isPrime_iff_natPrime _).mp hq
  let : Fact q.Prime := ⟨hp⟩
  by_contra! hmiss
  obtain ⟨B,hB⟩ := eventually_atTop.mp (eventual_dvd (q := q) ⟨hp,hmiss⟩)
  obtain ⟨i,hi,j,hj,hc⟩ := h B
  have hd := Nat.dvd_gcd (hB i hi) (hB j (hi.trans hj.le))
  rw [hc.gcd_eq_one] at hd
  exact hp.ne_one (Nat.dvd_one.mp hd)

end GeometricCore
