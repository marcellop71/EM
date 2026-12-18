import EM.Population.GeometricWindows

/-!
# A two-observation test on a whole interval of primes

Take length B! and compare S(B!,n) with pₙ S(B!,n+1).
At every odd prime B < q ≤ 2B+1 the powers of units are signs.
Before capture the two observations must agree if both are
nonzero and neither Euclid number is a hit. After capture they
differ precisely when the multiplier is not one.
-/

open Finset Mullin MullinGroup HeadDynamics QuadraticWindows GeometricWindows

namespace GeometricSigns

def Split (q d n : ℕ) : Prop :=
  ¬ q ∣ prod n + 1 ∧ ¬ q ∣ prod (n+1) + 1 ∧
  ¬ q ∣ series d n ∧ ¬ q ∣ series d (n+1) ∧
  ¬ series d n ≡ seq (n+1) * series d (n+1) [MOD q]

variable {q : ℕ} [Fact q.Prime]

private theorem negative {n d : ℕ} (hd : q-1 ∣ 2*d) (ha : ¬ InBag n q)
    (hu : ¬ q ∣ prod n + 1) (hs : ¬ q ∣ series d n) :
    (series d n : ZMod q) * (prod n : ZMod q) + 1 = -1 := by
  have ht := power_one hd (show ((prod n + 1 : ℕ) : ZMod q) ≠ 0 from
    mt (ZMod.natCast_eq_zero_iff _ _).mp hu)
  rw [mul_comm 2,pow_mul,← cast_series] at ht
  apply (sq_eq_one_iff.mp ht).resolve_left
  rw [add_eq_right]
  exact mul_ne_zero (mt (ZMod.natCast_eq_zero_iff _ _).mp hs) (mt inBag_iff_zero.mpr ha)

theorem split_iff {d : ℕ} (hd : q-1 ∣ 2*d) (hu : ¬ q ∣ d) (n : ℕ) :
    Split q d n ↔ InBag n q ∧ ¬ seq (n+1) ≡ 1 [MOD q] := by
  have hd' : (d : ZMod q) ≠ 0 := mt (ZMod.natCast_eq_zero_iff _ _).mp hu
  have good (i : ℕ) (hb : InBag i q) : ¬ q ∣ prod i+1 ∧ ¬ q ∣ series d i := by
    rw [← ZMod.natCast_eq_zero_iff,← ZMod.natCast_eq_zero_iff,GeometricWindows.after hb,
      Nat.cast_add,inBag_iff_zero.mp hb,Nat.cast_one,zero_add]
    exact ⟨one_ne_zero,hd'⟩
  have he (hb : InBag n q) : series d n ≡ seq (n+1) * series d (n+1) [MOD q] ↔
      seq (n+1) ≡ 1 [MOD q] := by
    rw [← ZMod.natCast_eq_natCast_iff,← ZMod.natCast_eq_natCast_iff,Nat.cast_mul,
      GeometricWindows.after hb,GeometricWindows.after (inBag_mono hb),Nat.cast_one]
    exact ⟨fun h => mul_right_cancel₀ hd' (by rw [one_mul]; exact h.symm),
      fun h => by rw [h,one_mul]⟩
  constructor
  · rintro ⟨h0,h1,hs,ht,hne⟩
    suffices hb : InBag n q from ⟨hb,mt (he hb).mpr hne⟩
    by_contra hb
    have hb' : ¬ InBag (n+1) q := by
      rintro ⟨i,hi,hi'⟩
      rcases eq_or_lt_of_le hi with rfl|hlt
      · exact h0 (hi' ▸ QuadraticStep.seq_succ_dvd_euclid n)
      exact hb ⟨i,by omega,hi'⟩
    have hh := add_right_cancel ((negative hd hb h0 hs).trans (negative hd hb' h1 ht).symm)
    apply hne
    rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_mul]
    apply mul_right_cancel₀ (mt inBag_iff_zero.mpr hb)
    rw [prod_succ,Nat.cast_mul] at hh
    exact hh.trans (by ring)
  rintro ⟨hb,hne⟩
  exact ⟨(good _ hb).1,(good _ (inBag_mono hb)).1,(good _ hb).2,
    (good _ (inBag_mono hb)).2,mt (he hb).mp hne⟩

theorem factorial_iff {B : ℕ} (hB : 2 ≤ B) (hl : B < q) (hr : q ≤ 2*B+1) (n : ℕ) :
    Split q B.factorial n ↔ InBag n q ∧ ¬ seq (n+1) ≡ 1 [MOD q] := by
  have hp := (Fact.out : q.Prime)
  obtain ⟨r,he⟩ := hp.odd_of_ne_two (by omega)
  have hc : q-1 = 2*r := by omega
  apply split_iff
  · rw [hc]
    exact Nat.mul_dvd_mul_left _ (Nat.dvd_factorial (by omega) (by omega))
  exact mt hp.dvd_factorial.mp hl.not_ge

/-- One start for each band, with simultaneous success at every prime
in that band. Starts can be required to be arbitrarily late. -/
def Bands : Prop :=
  ∀ B ≥ 2, ∀ N : ℕ, ∃ n ≥ N, ∀ q : ℕ, q.Prime → B < q → q ≤ 2*B+1 →
    Split q B.factorial n

theorem bands_of_mullin (h : MullinConjecture) : Bands := by
  intro B hB N
  obtain ⟨T,hT⟩ := Filter.eventually_atTop.mp
    ((mullin_iff_head_tendsto.mp h).eventually (Filter.eventually_gt_atTop (2*B+1)))
  let M := (2*B+1).factorial
  let : NeZero M := ⟨(Nat.factorial_pos _).ne'⟩
  have hinf : {p : ℕ | p.Prime ∧ (p : ZMod M) = -1}.Infinite :=
    Nat.infinite_setOfPred_prime_and_eq_mod isUnit_one.neg
  obtain ⟨p,⟨hp,hp'⟩,hnot⟩ := hinf.exists_notMem_finset ((range (T+N+1)).image seq)
  obtain ⟨k,hk⟩ := h p ((isPrime_iff_natPrime _).mpr hp)
  have hle : T+N+1 ≤ k := le_of_not_gt fun hlt =>
    hnot (mem_image.mpr ⟨k,mem_range.mpr hlt,hk⟩)
  obtain ⟨n,rfl⟩ : ∃ n, k = n+1 := ⟨k-1,by omega⟩
  refine ⟨n,by omega,?_⟩
  intro q hq hl hr
  let : Fact q.Prime := ⟨hq⟩
  refine (factorial_iff hB hl hr n).mpr ⟨inBag_of_prime_lt_head hq
    (hr.trans_lt (hT n (by omega))),?_⟩
  rw [hk]
  intro he
  have hdiv : M ∣ p+1 := by
    rw [← ZMod.natCast_eq_zero_iff,Nat.cast_add,hp',Nat.cast_one,neg_add_cancel]
  have hqdiv := (Nat.dvd_factorial hq.pos hr).trans hdiv
  have htwo : q ∣ 2 := by
    exact (he.add_right 1).dvd_iff (dvd_refl q) |>.mp hqdiv
  have := Nat.le_of_dvd (by decide : 0 < 2) htwo
  omega

theorem mullin_iff_bands : MullinConjecture ↔ Bands := by
  refine ⟨bands_of_mullin,?_⟩
  intro h q hq
  have hp := (isPrime_iff_natPrime _).mp hq
  let : Fact q.Prime := ⟨hp⟩
  by_cases he : q = 2
  · exact ⟨0,seq_zero.trans he.symm⟩
  have := hp.two_le
  obtain ⟨n,_,hn⟩ := h (q-1) (by omega) 0
  obtain ⟨⟨i,_,hi⟩,_⟩ := (factorial_iff (B := q-1) (q := q) (by omega) (by omega)
    (by omega) n).mp (hn q hp (by omega) (by omega))
  exact ⟨i,hi⟩

end GeometricSigns
