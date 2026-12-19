import EM.Population.FirstReturn

/-!
# How far away can a discarded prime return?

At a source E = p*r following a prime step the reflected tower must
already be large one step before it hits r. The same comparison gives
a size bound on a returning prime for arbitrary sources after a prime.
-/

open Mullin EuclidClasses SylvesterTower FirstReturn

namespace ReflectedDepth

/-- All candidates at positive depths are one modulo the seed. -/
theorem one_mod (p : ℕ) (j : ℕ) :
    p ∣ tower p (j+1) - 1 := by
  induction j with
  | zero => rw [tower_succ,tower_zero,Nat.add_sub_cancel]; exact dvd_mul_right _ _
  | succ j ih =>
    rw [tower_succ,Nat.add_sub_cancel]
    exact dvd_mul_of_dvd_right ih _

/-- Upper bound retaining the gain at the first squaring. -/
theorem upper {p : ℕ} (hp : 2 ≤ p) (j : ℕ) :
    tower p (j+1) ≤ tower p 1 ^ (2^j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h := BackwardOrbit.two_le_tower hp (j+1)
    have ht := add_back (by omega : 0 < tower p (j+1))
    rw [pow_succ,pow_mul]
    apply le_trans _ (Nat.pow_le_pow_left ih 2)
    rw [tower_succ]
    rw [tower_succ,tower_zero] at ht
    omega

/-- With both inputs below r the two roots coincide or add to r.
The equality case would put p in both m and m²+m+1. -/
theorem reflect_eq {m p r : ℕ} (hp : 2 ≤ p) (hr : r.Prime) (hm : m < r)
    (hd : r ∣ m^2+m+1) (he : p ∣ m^2+m+1)
    {j : ℕ} (hy : tower p (j+1) < r) (ht : r ∣ tower p (j+2)) :
    r = m+tower p (j+1) := by
  let y := tower p (j+1)
  have hy2 : 2 ≤ y := BackwardOrbit.two_le_tower hp _
  have hne : y ≠ m+1 := by
    intro h
    have hu : p ∣ y-1 := one_mod p _
    rw [h,Nat.add_sub_cancel] at hu
    have hv := dvd_add (dvd_mul_of_dvd_left hu m) hu
    rw [← sq] at hv
    have := Nat.dvd_one.mp ((Nat.dvd_add_right hv).mp he)
    omega
  have ht' : r ∣ tower y 1 := ht
  have hrel : (m+y)*(m+1)+tower y 1 = m^2+m+1+(m+y)*y := by
    nlinarith [add_back (by omega : 0 < y)]
  have hu : r ∣ m+y := by
    rcases lt_or_gt_of_ne hne with h|h
    · rcases roots (by omega : 0 < y) hr hd ht' with h'|h'
      · exact h'
      have := Nat.le_of_dvd (by omega : 0 < m+1-y) h'
      omega
    have hv : r ∣ (m+y)*y-(m+y)*(m+1) := by
      rw [show (m+y)*y-(m+y)*(m+1) = tower y 1-(m^2+m+1) by omega]
      exact Nat.dvd_sub ht' hd
    rw [← Nat.mul_sub] at hv
    rcases hr.dvd_mul.mp hv with h'|h'
    · exact h'
    have := Nat.le_of_dvd (by omega : 0 < y-(m+1)) h'
    unfold y at *
    omega
  exact (Nat.eq_of_dvd_of_lt_two_mul (by omega) hu (by unfold y at *; omega)).symm

/-- At the second depth, equality would give
v² = u*v + u*(2*u²+2*u+1) with m=2v and p=2u+1.
For odd v the two sides have different parity. -/
theorem parity {m p : ℕ} (hm : m%4 = 2) (hp : Odd p) :
    p*(m+tower p 1) ≠ m^2+m+1 := by
  intro he
  obtain ⟨u,hu⟩ := hp
  let v := m/2
  have hv : m = 2*v := by unfold v; omega
  have hodd : v%2 = 1 := by unfold v; omega
  have ht : tower p 1 = 4*u^2+2*u+1 := by
    have h := add_back (by omega : 0 < p)
    rw [hu] at h ⊢
    nlinarith
  rw [ht,hu,hv] at he
  have h : v^2 = u*(v+2*(u^2+u)+1) := by nlinarith
  have hd : 2 ∣ v^2 := by rw [h]; exact dvd_mul_of_dvd_right (by omega) _
  have := Nat.prime_two.dvd_of_dvd_pow hd
  omega

private theorem first_lt {p : ℕ} (hp : 5 ≤ p) : tower p 1 < p^2-1 := by
  have := add_back (by omega : 0 < p)
  omega

/-- At later depths the drop from p²-1 to p²-p+1 in the base
of the power already exceeds the possible contribution from m. -/
private theorem gap {m p r b : ℕ} (hp : 5 ≤ p) (hb : 2 ≤ b)
    (he : p*r = m^2+m+1) (h : r ≤ m + tower p 1 ^ b) :
    r < (p^2-1)^b := by
  let X := p^2-1
  let B := tower p 1
  have hB : B < X := first_lt hp
  have hx : 0 < X := by omega
  have hd : X = B+(p-2) := by
    have := add_back (by omega : 0 < p)
    unfold X B
    omega
  by_contra! hle
  change X^b ≤ r at hle
  have hr : X^2 ≤ r := (Nat.pow_le_pow_right hx hb).trans hle
  have hw : X*B^b ≤ B*r := by
    obtain ⟨c,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show b ≠ 0 by omega)
    rw [pow_succ]
    calc
      X*(B^c*B) = B*(X*B^c) := by ring
      _ ≤ B*r := Nat.mul_le_mul_left _ (by
        rw [pow_succ'] at hle
        exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hB.le _)).trans hle)
  have hlin : (p-2)*r ≤ X*m := by
    have hu := Nat.mul_le_mul_left X h
    change X*r ≤ X*(m+B^b) at hu
    nlinarith only [hu,hw,congrArg (· * r) hd]
  have hs : p ≤ (p-2)^2 := by nlinarith [Nat.sub_add_cancel (by omega : 2 ≤ p)]
  have lt : m^2 < p*r := by omega
  exact lt.not_ge (Nat.le_of_mul_le_mul_left (show X^2*(p*r) ≤ X^2*m^2 from calc
    X^2*(p*r) ≤ r*((p-2)^2*r) := Nat.mul_le_mul hr (Nat.mul_le_mul_right _ hs)
    _ = ((p-2)*r)^2 := by ring
    _ ≤ (X*m)^2 := Nat.pow_le_pow_left hlin 2
    _ = X^2*m^2 := mul_pow X m 2) (by positivity))

/-- The depth k = j+2 return test costs a power 2^j of p²-1.
This uses the semiprime shape and the preceding prime step. -/
theorem semiprime {m p r j : ℕ} (hm : m%4 = 2) (hp : 5 ≤ p) (hodd : Odd p)
    (hr : r.Prime) (hlt : p < r) (he : p*r = m^2+m+1)
    (ht : r ∣ tower p (j+2)) : r < (p^2-1)^(2^j) := by
  have hm' : m < r := by by_contra! h; nlinarith
  by_contra! h
  have hy : tower p (j+1) < r := (upper (by omega : 2 ≤ p) j).trans_lt
    ((Nat.pow_lt_pow_left (first_lt hp) (by positivity : 2^j ≠ 0)).trans_le h)
  have heq := reflect_eq (by omega : 2 ≤ p) hr hm'
    (by rw [← he]; exact dvd_mul_left _ _) (by rw [← he]; exact dvd_mul_right _ _) hy ht
  by_cases hj : j = 0
  · subst j
    exact parity hm hodd (by rw [← heq,he])
  have hb : 2 ≤ 2^j := (Nat.le_self_pow hj 2)
  exact (gap hp hb he (le_trans heq.le (Nat.add_le_add_left (upper (by omega : 2 ≤ p) j) _))).not_ge h

private theorem five_le (n : ℕ) : 5 ≤ seq (n+2) := by
  apply (seq_nat_prime _).five_le_of_ne_two_of_ne_three
  · intro h
    have := seq_injective _ _ (h.trans Mullin.seq_zero.symm)
    omega
  intro h
  have := seq_injective _ _ (h.trans Mullin.seq_one.symm)
  omega

/-- A semiprime source following a prime step has no positive-depth
return until the smaller tower has crossed this bound. -/
theorem semiprime_delay {n k r : ℕ} (hn : (prod n+1).Prime) (hk : 0 < k)
    (hr : r.Prime) (hlt : seq (n+2) < r)
    (he : prod (n+1)+1 = seq (n+2)*r) (ht : r ∣ tower (prod (n+2)+1) k) :
    ∃ j : ℕ, k = j+2 ∧ r < (seq (n+2)^2-1)^(2^j) := by
  have hd : r ∣ prod (n+1)+1 := by rw [he]; exact dvd_mul_left _ _
  rw [prod_succ (n+1),TowerOverlap.reflect (seq_nat_prime _).pos hk hd] at ht
  rw [euclid_succ_of_prime hn] at he
  by_cases h : k = 1
  · subst k
    have hu := semiprime_root (seq_nat_prime _).two_le hr hlt he.symm ht
    exact (excluded_choice n (by rw [← hu,he])).elim
  obtain ⟨j,rfl⟩ : ∃ j, k = j+2 := ⟨k-2,by omega⟩
  exact ⟨j,rfl,semiprime (EuclidClasses.prod_mod_four n) (five_le n) (seq_odd (by omega))
    hr hlt he.symm ht⟩

/-- On the original sequence a semiprime between two prime steps
is coprime to the candidate two stages later. -/
theorem semiprime_coprime {n r : ℕ} (hn : (prod n+1).Prime)
    (he : prod (n+1)+1 = seq (n+2)*r) (hr : r.Prime) (hn' : (prod (n+2)+1).Prime) :
    Nat.Coprime (prod (n+1)+1) (prod (n+3)+1) := by
  rw [Nat.Coprime,actual (i := n+1) hn']
  rcases overlap_cases (n+1) with h|⟨hp,hlt⟩
  · exact h
  have hd : overlap (n+1) ∣ prod (n+1)+1 := Nat.gcd_dvd_left _ _
  have ht : overlap (n+1) ∣ tower (prod (n+2)+1) 1 := Nat.gcd_dvd_right _ _
  rw [he] at hd
  have hu := (hp.dvd_mul.mp hd).resolve_left fun h =>
    hlt.not_ge (Nat.le_of_dvd (seq_nat_prime _).pos h)
  have heq := (Nat.prime_dvd_prime_iff_eq hp hr).mp hu
  rw [heq] at ht hlt
  obtain ⟨j,hj,-⟩ := semiprime_delay hn (by decide : 0 < 1) hr hlt he ht
  omega

private theorem scaled {b r X V : ℕ} (h : r ≤ X^b) (hV : r*X ≤ V) :
    r^(b+1) ≤ V^b := by
  rw [pow_succ]
  exact (Nat.mul_le_mul_left _ h).trans (by rw [← mul_pow]; exact Nat.pow_le_pow_left hV _)

private theorem full {b r V : ℕ} (h : r^(b+1) ≤ V^b)
    {k c : ℕ} (he : 2^k = b*c) : r^(2^k+c) < tower (V+1) k := by
  apply lt_of_le_of_lt _ (TowerOverlap.lower V k)
  rw [he,show b*c+c = (b+1)*c by ring,pow_mul,pow_mul]
  exact Nat.pow_le_pow_left h _

/-- This bound counts all returning factors together, including the
common multiplicities. It needs no prime step before the source. -/
theorem whole_gcd (i : ℕ) {k : ℕ} (hk : 0 < k) :
    (Nat.gcd (prod i+1) (tower (prod (i+1)+1) k))^(2^k+2) < tower (prod (i+1)+1) k := by
  let p := seq (i+1)
  let G := Nat.gcd (prod i+1) (tower (prod (i+1)+1) k)
  have he : G ∣ prod i+1 := Nat.gcd_dvd_left _ _
  have ht : G ∣ tower (prod (i+1)+1) k := Nat.gcd_dvd_right _ _
  have hg : 0 < G := Nat.gcd_pos_of_pos_left _ (Nat.succ_pos _)
  have hp : p.Prime := seq_nat_prime _
  have hpE : p ∣ prod i+1 := by
    unfold p; rw [seq_succ]
    exact Euclid.minFac_dvd _ (by have := prod_ge_two i; omega)
  have hcop : p.Coprime G := by
    apply hp.coprime_iff_not_dvd.mpr
    intro h
    have hu := h.trans ht
    rw [CubicDescent.tower_eq] at hu
    have ha : prod (i+1) ∣ CubicDescent.acc (prod (i+1)) k :=
      CubicDescent.acc_dvd _ (Nat.zero_le k)
    have hd : p ∣ prod (i+1) := seq_dvd_prod _ _ le_rfl
    exact hp.not_dvd_one ((Nat.dvd_add_right (hd.trans ha)).mp hu)
  by_cases h : G = 1
  · change G^(2^k+2) < _
    rw [h,one_pow]
    exact BackwardOrbit.two_le_tower (by have := prod_ge_two (i+1); omega) _
  have hl : p ≤ G := rough i (by omega) he
  have hm := Nat.le_of_dvd (Nat.succ_pos _) (hcop.mul_dvd_of_dvd_of_dvd hpE he)
  rw [prod_succ,TowerOverlap.reflect hp.pos hk he] at ht
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have hu : G ≤ tower p 1 ^ (2^j) :=
    (Nat.le_of_dvd (lt_of_lt_of_le (by decide : 0 < 2) (BackwardOrbit.two_le_tower hp.two_le (j+1))) ht).trans
      (upper hp.two_le _)
  have hx : G*tower p 1 ≤ prod (i+1) := by
    rw [prod_succ]
    change G*tower p 1 ≤ prod i*p
    have h2 := hp.two_le
    have hlt : tower p 1+1 ≤ p^2 := by have := add_back hp.pos; omega
    nlinarith only [Nat.mul_le_mul_left G hlt,Nat.mul_le_mul_right p hm,hl]
  exact full (scaled hu hx) (pow_succ _ _)

/-- The exponent gain doubles for a single returning prime from a
source that itself follows a prime. The first depth uses sixth_power. -/
theorem later {n r j : ℕ} (hn : (prod n+1).Prime)
    (hr : r.Prime) (hlt : seq (n+2) < r)
    (hd : r ∣ prod (n+1)+1) (ht : r ∣ tower (prod (n+2)+1) (j+2)) :
    r^(2^(j+2)+4) < tower (prod (n+2)+1) (j+2) := by
  let m := prod n
  let p := seq (n+2)
  let V := prod (n+2)
  have hp : p.Prime := seq_nat_prime _
  have hp5 : 5 ≤ p := five_le n
  have hpE : p ∣ prod (n+1)+1 := by
    unfold p; rw [seq_succ]
    exact Euclid.minFac_dvd _ (by have := prod_ge_two (n+1); omega)
  have he : prod (n+1)+1 = m^2+m+1 := euclid_succ_of_prime hn
  have hV : V = (m^2+m)*p := by
    unfold V
    rw [prod_succ (n+1),Nat.add_right_cancel he]
  have hw : 2^(j+2) = 2^j*4 := by rw [pow_add]; rfl
  apply full (b := 2^j) _ hw
  change r^(2^j+1) ≤ V^(2^j)
  by_cases hs : r ≤ 2*m
  · have hb : r^2 ≤ V := by
      rw [hV]
      nlinarith [Nat.pow_le_pow_left hs 2,Nat.mul_le_mul_left (m^2+m) hp5]
    calc
      r^(2^j+1) ≤ r^(2*2^j) := Nat.pow_le_pow_right hr.pos (by
        have := Nat.two_pow_pos j; omega)
      _ ≤ V^(2^j) := by rw [pow_mul]; exact Nat.pow_le_pow_left hb _
  obtain ⟨c,hc⟩ := ((Nat.coprime_primes hp hr).mpr hlt.ne).mul_dvd_of_dvd_of_dvd hpE hd
  rw [prod_succ (n+1),TowerOverlap.reflect hp.pos (by omega) hd] at ht
  rw [he] at hpE hd
  by_cases h : c = 1
  · rw [h,mul_one,he] at hc
    have hu := semiprime (EuclidClasses.prod_mod_four n) hp5 (seq_odd (by omega))
      hr hlt hc.symm ht
    apply scaled hu.le
    rw [hV]
    change p < r at hlt
    rw [Nat.mul_sub,mul_one,Nat.sub_le_iff_le_add]
    nlinarith [congrArg (· * p) hc]
  have hc' : p ≤ c := by
    have hc0 : c ≠ 0 := by intro hz; rw [hz,mul_zero] at hc; omega
    exact rough (n+1) (by omega) (by rw [hc]; exact dvd_mul_left _ _)
  have hy : r ≤ 2*tower p (j+1) := by
    by_cases h : tower p (j+1) < r
    · have hq := reflect_eq hp.two_le hr (by omega : m < r) hd hpE h ht
      omega
    omega
  have hu : r ≤ (2*(p^2-1))^(2^j) := by
    apply le_trans hy
    rw [mul_pow]
    exact Nat.mul_le_mul (Nat.le_self_pow (by positivity) _)
      ((upper hp.two_le j).trans (Nat.pow_le_pow_left (first_lt hp5).le _))
  apply scaled hu
  rw [hV]
  rw [he] at hc
  change p < r at hlt
  have hcost : p^2*r ≤ m^2+m+1 := by
    rw [hc,show p^2*r = p*r*p by ring]
    exact Nat.mul_le_mul_left _ hc'
  have hlarge : 2*(p^2-1)+1 ≤ p^3 := by
    nlinarith [Nat.sub_le (p^2) 1,Nat.mul_le_mul_right (p^2) hp5]
  nlinarith only [Nat.mul_le_mul_left r hlarge,Nat.mul_le_mul_left p hcost,hlt]

/-- For an actual prime run after the source, the prime can be any
common prime divisor. The extra factor 16 is only needed at depth one. -/
theorem on_run {n k r : ℕ} (hn : (prod n+1).Prime) (hk : 0 < k)
    (h : PrimeRun.Run (n+2) k) (hr : r.Prime) (hd : r ∣ prod (n+1)+1)
    (ht : r ∣ prod (n+2+k)+1) :
    r^(2^k+4) < (if k = 1 then 16 else 1) * (prod (n+2+k)+1) := by
  by_cases hk' : k = 1
  · subst k
    rw [ite_eq_left rfl]
    have hu := Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (Nat.succ_pos _)) (Nat.dvd_gcd hd ht)
    exact lt_of_le_of_lt (Nat.pow_le_pow_left hu 6) (sixth_power hn (h 0 (by decide)))
  have hlt : seq (n+2) < r := by
    refine lt_of_le_of_ne (rough _ hr.two_le hd) ?_
    intro he
    have hu := seq_dvd_prod (n+2) (n+2+k) (by omega)
    rw [he] at hu
    exact hr.not_dvd_one ((Nat.dvd_add_right hu).mp ht)
  rw [ite_eq_right hk',one_mul,TowerOverlap.agrees h]
  rw [TowerOverlap.agrees h] at ht
  obtain ⟨j,rfl⟩ : ∃ j, k = j+2 := ⟨k-2,by omega⟩
  exact later hn hr hlt hd ht

end ReflectedDepth
