import EM.Population.TowerOverlap

/-!
# The first possible return after a greedy step

Write E = P + 1 and p = minFac E. The next candidate is coprime to E.
One further autonomous step gives a gcd with E equal to gcd(E, p²-p+1).
Here we study that gcd when E itself follows a prime step.
-/

open Mullin EuclidClasses SylvesterTower

namespace FirstReturn

/-- Descent on the middle entry of a geometric progression. The sign
switches at each step. This form avoids extracting square roots. -/
theorem fib_triple {u v w : ℕ} (hw0 : 0 < w) (h : u*w = v^2)
    (hs : w = u+v+1 ∨ w+1 = u+v) :
    ∃ j : ℕ, u = Nat.fib j ^ 2 ∧ v = Nat.fib j * Nat.fib (j+1) ∧
      w = Nat.fib (j+1) ^ 2 := by
  induction v using Nat.strong_induction_on generalizing u w with
  | h v ih =>
    by_cases hz : v = 0
    · subst v
      simp only [zero_pow (by decide : 2 ≠ 0),mul_eq_zero] at h
      rcases h with hu|hw
      · exact ⟨0,by simp [hu],by simp,by simp; omega⟩
      omega
    have hu : 0 < u := by
      apply Nat.pos_of_ne_zero
      intro hz'
      rw [hz',zero_mul] at h
      exact pow_ne_zero 2 hz h.symm
    have hv : u ≤ v := by
      by_contra! hl
      have hw : u ≤ w := by omega
      nlinarith
    have hge : 2*v ≤ w+u := by
      by_contra! hl
      have ht := Nat.pow_lt_pow_left hl (by decide : 2 ≠ 0)
      rcases le_total u w with hle|hle <;> nlinarith
    let z := w+u-2*v
    have he : z + 2*v = w+u := Nat.sub_add_cancel hge
    have ht : z*u = (v-u)^2 := by
      have hvu := Nat.sub_add_cancel hv
      nlinarith [congrArg (· * u) he,congrArg (· ^ 2) hvu,congrArg (· * u) hvu]
    obtain ⟨j,hj,hv',hu'⟩ := ih (v-u) (by omega) hu ht (by omega)
    refine ⟨j+1,hu',?_,?_⟩
    · rw [Nat.fib_add_two]
      nlinarith [Nat.sub_add_cancel hv]
    rw [Nat.fib_add_two]
    nlinarith [Nat.sub_add_cancel hv]

/-- For an odd Fibonacci number its index is prime to 3, hence also
to every power of 3. Strong divisibility transfers this back. -/
theorem fib_coprime {j : ℕ} (hj : ¬2 ∣ Nat.fib j) (e : ℕ) :
    Nat.Coprime (Nat.fib (3^e)) (Nat.fib j) := by
  have h3 : ¬3 ∣ j := fun h =>
    hj ((show 2 ∣ Nat.fib 3 by norm_num).trans (Nat.fib_dvd _ _ h))
  have hg := ((Nat.prime_three.coprime_iff_not_dvd.mpr h3).pow_left e).gcd_eq_one
  rw [Nat.Coprime,← Nat.fib_gcd,hg,Nat.fib_one]

/-- A solution with the returning prime equal to m+p forces the earlier
accumulator to be twice a product of consecutive Fibonacci numbers. -/
theorem fibonacci {m p : ℕ} (hm : Even m) (hp : Odd p)
    (he : p*(m+p) = m^2+m+1) :
    ∃ j : ℕ, m = 2*(Nat.fib j * Nat.fib (j+1)) ∧ p = 2*Nat.fib j^2+1 := by
  obtain ⟨v,hv⟩ := hm
  obtain ⟨u,hu⟩ := hp
  have ht : u*(u+v+1) = v^2 := by rw [hu,hv] at he; nlinarith
  obtain ⟨j,hj,hv',-⟩ := fib_triple (by omega : 0 < u+v+1) ht (.inl rfl)
  exact ⟨j,by omega,by omega⟩

theorem excluded {m p : ℕ} (hm : Even m) (h4 : ¬4 ∣ m) (hp : Odd p)
    (he : p*(m+p) = m^2+m+1) (e : ℕ) :
    Nat.Coprime (Nat.fib (3^e)) (m/2) := by
  obtain ⟨j,hj,-⟩ := fibonacci hm hp he
  rw [hj,Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  have hn : ¬2 ∣ Nat.fib j * Nat.fib (j+1) := by omega
  exact Nat.Coprime.mul_right (fib_coprime (fun h => hn (dvd_mul_of_dvd_left h _)) e)
    (fib_coprime (fun h => hn (dvd_mul_of_dvd_right h _)) e)

/-- The selected factor 53 of the original prefix divides F_27. -/
theorem no_large_root {n : ℕ} (hn : 5 ≤ n) {p : ℕ} (hp : Odd p) :
    p*(prod n+p) ≠ prod n^2+prod n+1 := by
  intro he
  have hm := EuclidClasses.two_dvd_prod n
  have h4 : ¬4 ∣ prod n := by have := EuclidClasses.prod_mod_four n; omega
  have hc := excluded (even_iff_two_dvd.mpr hm) h4 hp he 3
  have h53 : 53 ∣ prod n := seq_five ▸ seq_dvd_prod 5 n hn
  have h : 53 ∣ 1 := hc.gcd_eq_one ▸ Nat.dvd_gcd
    (by norm_num : 53 ∣ Nat.fib (3^3)) (by omega : 53 ∣ prod n/2)
  omega

/-- The selected prime cannot solve the exceptional equation. For
the short prefix we use the existing identities for the first choices. -/
theorem excluded_choice (n : ℕ) :
    seq (n+2) * (prod n + seq (n+2)) ≠ prod n^2+prod n+1 := by
  by_cases hn : 5 ≤ n
  · exact no_large_root hn (seq_odd (by omega))
  interval_cases n <;>
    norm_num [Mullin.prod_zero,SylvesterTower.prod_one,SylvesterTower.prod_two,
      SylvesterTower.prod_three,SylvesterTower.prod_four,seq_two,seq_three,seq_four,
      seq_five,seq_six]

/-- First positive depth on the tower starting immediately after stage i. -/
def overlap (i : ℕ) : ℕ := Nat.gcd (prod i+1) (tower (prod (i+1)+1) 1)

theorem overlap_eq (i : ℕ) : overlap i = Nat.gcd (prod i+1) (tower (seq (i+1)) 1) := by
  have he (r : ℕ) : r ∣ overlap i ↔ r ∣ Nat.gcd (prod i+1) (tower (seq (i+1)) 1) := by
    rw [overlap,prod_succ,Nat.dvd_gcd_iff,Nat.dvd_gcd_iff]
    exact and_congr_right (fun hr => TowerOverlap.reflect (seq_nat_prime _).pos (by decide) hr)
  exact Nat.dvd_antisymm ((he _).mp dvd_rfl) ((he _).mpr dvd_rfl)

theorem add_back {p : ℕ} (hp : 0 < p) : tower p 1+p = p^2+1 := by
  rw [tower_succ,tower_zero]
  nlinarith [congrArg (· * p) (Nat.sub_add_cancel hp)]

theorem rough (i : ℕ) {b : ℕ} (hb : 2 ≤ b) (hd : b ∣ prod i+1) :
    seq (i+1) ≤ b := by
  rw [seq_succ]
  exact Euclid.minFac_min' _ _ (by have := prod_ge_two i; omega) hb hd

/-- At this depth a nontrivial overlap consists of exactly one prime,
counted just once in the gcd. -/
theorem overlap_cases (i : ℕ) :
    overlap i = 1 ∨ (overlap i).Prime ∧ seq (i+1) < overlap i := by
  rw [overlap_eq]
  let p := seq (i+1)
  let r := Nat.gcd (prod i+1) (tower p 1)
  have hp := seq_nat_prime (i+1)
  have ht := add_back hp.pos
  have hh : 2 ≤ p := hp.two_le
  have hr : r ∣ prod i+1 := Nat.gcd_dvd_left _ _
  have hb : r ∣ tower p 1 := Nat.gcd_dvd_right _ _
  have hr0 : 0 < r := Nat.gcd_pos_of_pos_left _ (Nat.succ_pos _)
  by_cases he : r = 1
  · exact Or.inl he
  have h2 : 2 ≤ r := by omega
  have hle : p ≤ r := rough i h2 hr
  have hlt : p < r := by
    apply lt_of_le_of_ne hle
    intro h
    have hu : p ∣ tower p 1 := h.symm ▸ hb
    have ha := dvd_add hu (dvd_refl p)
    rw [show tower p 1 + p = p^2+1 from ht] at ha
    exact hp.not_dvd_one ((Nat.dvd_add_right (dvd_pow_self p (by decide : 2 ≠ 0))).mp ha)
  refine Or.inr ⟨?_,hlt⟩
  change r.Prime
  by_contra hn
  have hm : p ≤ r.minFac := rough i (Nat.minFac_prime (by omega)).two_le
    ((Nat.minFac_dvd r).trans hr)
  have hs : p^2 ≤ r := (Nat.pow_le_pow_left hm 2).trans (Nat.minFac_sq_le_self hr0 hn)
  have hu := Nat.le_of_dvd (BackwardOrbit.two_le_tower hh 1 |>.trans' (by decide : 1 ≤ 2)) hb
  change tower p 1+p = p^2+1 at ht
  omega

/-- For a candidate between two prime steps this is its exact overlap
with the actual candidate two stages later. Only the later prime step
is needed for the identity. -/
theorem actual {i : ℕ} (h : (prod (i+1)+1).Prime) :
    Nat.gcd (prod i+1) (prod (i+2)+1) = overlap i := by
  rw [overlap,tower_succ,tower_zero,Nat.add_sub_cancel,prod_succ (i+1),seq_succ,
    AutonomousBranch.euclid_minFac_self_of_prime h,mul_comm]

/-- The two roots of the same cyclotomic polynomial give the two
possible linear congruences. -/
theorem roots {m p r : ℕ} (hp : 0 < p) (hr : r.Prime) (hd : r ∣ m^2+m+1)
    (ht : r ∣ tower p 1) : r ∣ m+p ∨ r ∣ m+1-p := by
  have he : (m+p)*(m+1)+tower p 1 = m^2+m+1+(m+p)*p := by
    nlinarith [add_back hp]
  have hu : r ∣ (m+p)*(m+1) - (m+p)*p := by
    have hz : (m+p)*(m+1) - (m+p)*p = m^2+m+1-tower p 1 := by omega
    rw [hz]
    exact Nat.dvd_sub hd ht
  rw [← Nat.mul_sub] at hu
  exact hr.dvd_mul.mp hu

/-- If the source factors as p*r, the returning prime r would have
to equal m+p. The other root is too small. -/
theorem semiprime_root {m p r : ℕ} (hp : 2 ≤ p) (hr : r.Prime) (hlt : p < r)
    (he : p*r = m^2+m+1) (ht : r ∣ tower p 1) : r = m+p := by
  have hm : p ≤ m := by
    by_contra! h
    nlinarith
  have hu : m < r := by
    by_contra! h
    nlinarith
  rcases roots (by omega : 0 < p) hr (show r ∣ m^2+m+1 by rw [← he]; exact dvd_mul_left _ _) ht
    with h|h
  · exact (Nat.eq_of_dvd_of_lt_two_mul (by omega) h (by omega)).symm
  have := Nat.le_of_dvd (by omega : 0 < m+1-p) h
  omega

/-- If a prime returns at depth one from a candidate following a prime, the
source has at least three factors counted with multiplicity. -/
theorem third_factor {n r : ℕ} (hn : (prod n+1).Prime)
    (hr : r.Prime) (hlt : seq (n+2) < r)
    (hd : r ∣ prod (n+1)+1) (ht : r ∣ tower (seq (n+2)) 1) :
    ∃ c : ℕ, seq (n+2) ≤ c ∧ prod (n+1)+1 = seq (n+2)*r*c := by
  let p := seq (n+2)
  have hp : p.Prime := seq_nat_prime _
  have hpE : p ∣ prod (n+1)+1 := by
    unfold p
    rw [seq_succ]
    exact Euclid.minFac_dvd _ (by have := prod_ge_two (n+1); omega)
  have hcop := (Nat.coprime_primes hp hr).mpr hlt.ne
  obtain ⟨c,hc⟩ := hcop.mul_dvd_of_dvd_of_dvd hpE hd
  refine ⟨c,rough (n+1) ?_ (by rw [hc]; exact dvd_mul_left _ _),hc⟩
  have hpos : c ≠ 0 := by intro h; rw [h,mul_zero] at hc; omega
  by_contra! h
  rw [show c = 1 by omega,mul_one,euclid_succ_of_prime hn] at hc
  have he := semiprime_root hp.two_le hr hlt hc.symm ht
  exact excluded_choice n (show p*(prod n+p) = _ by rw [← he,hc])

/-- The selected p and the square of a returning prime both divide
a positive quadratic form. Its sign depends on the root. -/
theorem norm_bound {m p r : ℕ} (hp : p.Prime) (hr : r.Prime) (hne : p ≠ r)
    (hm : p ≤ m) (he : p ∣ m^2+m+1) (hd : r ∣ m^2+m+1) (ht : r ∣ tower p 1) :
    p*r^2 ≤ (m+p)^2+(m+p)*tower p 1+tower p 1^2 := by
  let B := tower p 1
  have hb : 2 ≤ B := BackwardOrbit.two_le_tower hp.two_le _
  have hc := ((Nat.coprime_primes hp hr).mpr hne).pow_right 2
  have hB : (B:ZMod p) = 1 := by
    have hu := congrArg (Nat.cast : ℕ → ZMod p) (add_back hp.pos)
    push_cast at hu
    simpa [B] using hu
  rw [← ZMod.natCast_eq_zero_iff] at he
  push_cast at he
  rcases roots hp.pos hr hd ht with h|h
  · let A := m+p
    have ha : (A:ZMod p) = m := by simp [A]
    have hv : p ∣ A^2+A*B+B^2 := by
      rw [← ZMod.natCast_eq_zero_iff]
      push_cast
      rw [ha,hB,mul_one,one_pow]
      exact he
    have hw : r^2 ∣ A^2+A*B+B^2 := dvd_add
      (dvd_add (pow_dvd_pow_of_dvd h _) (by rw [sq]; exact mul_dvd_mul h ht))
      (pow_dvd_pow_of_dvd ht _)
    exact Nat.le_of_dvd (by have : 0 < B := by omega
                            positivity) (hc.mul_dvd_of_dvd_of_dvd hv hw)
  let A := m+1-p
  have ha : (A:ZMod p) = m+1 := by
    unfold A
    rw [Nat.cast_sub (by omega)]
    simp
  have hpos : A*B < A^2+B^2 := by
    rcases le_total A B with hle|hle <;> nlinarith
  let L := A^2+B^2-A*B
  have hl : L+A*B = A^2+B^2 := Nat.sub_add_cancel hpos.le
  have hv : p ∣ L := by
    have hu := congrArg (Nat.cast : ℕ → ZMod p) hl
    push_cast at hu
    rw [ha,hB] at hu
    rw [← ZMod.natCast_eq_zero_iff]
    linear_combination hu + he
  have hw : r^2 ∣ L := Nat.dvd_sub
    (dvd_add (pow_dvd_pow_of_dvd h _) (pow_dvd_pow_of_dvd ht _))
    (by rw [sq]; exact mul_dvd_mul h ht)
  apply le_trans (Nat.le_of_dvd (Nat.sub_pos_of_lt hpos) (hc.mul_dvd_of_dvd_of_dvd hv hw))
  have hu : A ≤ m+p := by unfold A; have := hp.two_le; omega
  change L ≤ (m+p)^2+(m+p)*B+B^2
  nlinarith [Nat.pow_le_pow_left hu 2]

/-- Combining the norm estimate with the cost of the third factor
saves a full power of r relative to the elementary bound r² < P*p. -/
private theorem cubic_bound {m p r : ℕ} (hp : 3 ≤ p) (hlt : p < r)
    (ht : r ∣ tower p 1) (hs : p^2*r ≤ m^2+m+1)
    (hb : p*r^2 ≤ (m+p)^2+(m+p)*tower p 1+tower p 1^2) :
    r^3 ≤ 4*p*(m^2+m) := by
  let B := tower p 1
  have he : B+p = p^2+1 := add_back (by omega)
  have hu : 4 ≤ B := by nlinarith
  have hl : r < p^2 := by
    have := Nat.le_of_dvd (by omega : 0 < B) ht
    omega
  have hn : p*r^2+4*p ≤ (m+p^2+1)^2 := by
    rw [show m+p^2+1 = m+p+B by omega]
    change p*r^2 ≤ (m+p)^2+(m+p)*B+B^2 at hb
    nlinarith
  rcases le_or_gt (p^2) m with h|h
  · have hh := Nat.pow_le_pow_left (show m+p^2+1 ≤ 2*m+1 by omega) 2
    have ht' : p*r^2 ≤ 4*(m^2+m) := by nlinarith
    apply Nat.le_of_mul_le_mul_left _ (show 0 < p by omega)
    calc
      p * r^3 = p*r^2*r := by ring
      _ ≤ 4*(m^2+m)*p^2 := Nat.mul_le_mul ht' hl.le
      _ = p*(4*p*(m^2+m)) := by ring
  have hh := Nat.pow_le_pow_left (show m+p^2+1 ≤ 2*p^2 by omega) 2
  have ht' : r^2+4 ≤ 4*p^3 := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < p by omega)
    nlinarith
  have hx := Nat.mul_le_mul_right r ht'
  nlinarith only [hx,Nat.mul_le_mul_left (4*p) hs,hlt]

/-- At every stage that follows a prime step, the overlap with the
first positive level of the next tower is at most the cube root of
four times its starting accumulator. -/
theorem overlap_cube {n : ℕ} (hn : (prod n+1).Prime) :
    overlap (n+1)^3 ≤ 4*prod (n+2) := by
  rcases overlap_cases (n+1) with h|⟨hr,hlt⟩
  · rw [h,one_pow]
    have := prod_ge_two (n+2)
    omega
  let p := seq (n+2)
  let r := overlap (n+1)
  have hp : p.Prime := seq_nat_prime _
  have hp3 : 3 ≤ p := by
    have hh := hp.two_le
    obtain ⟨j,hj⟩ := seq_odd (show 1 ≤ n+2 by omega)
    unfold p at *
    omega
  have hdiv : r ∣ prod (n+1)+1 ∧ r ∣ tower p 1 :=
    Nat.dvd_gcd_iff.mp (show r ∣ Nat.gcd (prod (n+1)+1) (tower p 1) from
      (overlap_eq (n+1)).symm ▸ (dvd_refl r))
  obtain ⟨c,hc,he⟩ := third_factor hn hr hlt hdiv.1 hdiv.2
  have hpe : p ∣ prod (n+1)+1 := by rw [he]; exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have hs : p^2*r ≤ prod (n+1)+1 := by
    rw [he,show p^2*r = p*r*p by ring]
    exact Nat.mul_le_mul_left _ hc
  rw [euclid_succ_of_prime hn] at hdiv hpe hs
  have hm : p ≤ prod n := by
    have h1 := hr.one_lt
    change 1 < r at h1
    have hu := Nat.mul_le_mul_left (p^2) h1.le
    by_contra! h
    nlinarith
  have hb := norm_bound hp hr hlt.ne hm hpe hdiv.1 hdiv.2
  have hu := cubic_bound hp3 hlt hdiv.2 hs hb
  have he' : prod (n+1) = prod n^2+prod n := Nat.add_right_cancel (euclid_succ_of_prime hn)
  rw [prod_succ (n+1),he']
  change r^3 ≤ 4*((prod n^2+prod n)*p)
  rwa [mul_comm _ p,← mul_assoc]

/-- At a prime, arbitrary, prime pattern the actual gcd across
the final prime step is O(E^(1/6)) in the terminal candidate E. -/
theorem sixth_power {n : ℕ} (hn : (prod n+1).Prime) (hn' : (prod (n+2)+1).Prime) :
    (Nat.gcd (prod (n+1)+1) (prod (n+3)+1))^6 < 16*(prod (n+3)+1) := by
  rw [actual (i := n+1) hn',euclid_succ_of_prime hn',show (6:ℕ) = 3*2 by rfl,pow_mul]
  have h := Nat.pow_le_pow_left (overlap_cube hn) 2
  nlinarith

end FirstReturn
