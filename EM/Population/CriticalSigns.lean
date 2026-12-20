import EM.Population.CubicDescent

/-!
# Quadratic reciprocity at the critical point

For a ≡ 2 mod 4 and T the term at distance j > 0 from a, the Jacobi
symbol of 2a+1 modulo T can be computed modulo a constant depending only
on j. In case T is a prime power this specifies a unique backward path
modulo its prime divisor. The final two signs are both positive on every
tower from the orbit after 13 has been selected.
-/

open Mullin AutonomousBranch SylvesterTower BackwardLevels CubicDescent

namespace CriticalSigns

/-- At step j, C j / D j is the j-th iterate of t ↦ t²-t+1 at 1/2. -/
def D : ℕ → ℕ
  | 0 => 2
  | j+1 => D j ^ 2

def C : ℕ → ℕ
  | 0 => 1
  | j+1 => C j ^ 2 + D j * (D j - C j)

theorem bound (j : ℕ) : C j ≤ D j := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [C,D]
    nlinarith [Nat.sub_add_cancel ih, Nat.mul_le_mul_right (C j) ih,
      congrArg (D j * ·) (Nat.sub_add_cancel ih)]

theorem even_D (j : ℕ) : 2 ∣ D j := by
  induction j with
  | zero => exact dvd_refl _
  | succ j ih => rw [D]; exact ih.trans (dvd_pow_self _ (by decide : 2 ≠ 0))

theorem odd_C (j : ℕ) : Odd (C j) := by
  induction j with
  | zero => exact odd_one
  | succ j ih =>
    rw [C]
    exact ih.pow.add_even (even_iff_two_dvd.mpr (dvd_mul_of_dvd_left (even_D j) _))

/-- The derivative vanishes modulo 2a+1, so the scaled term reduces
to a critical value. No primality or coprimality is assumed. -/
theorem critical (a j : ℕ) :
    D j * tower (a+1) j ≡ C j [MOD 2*a+1] := by
  induction j with
  | zero =>
    change 2*(a+1) % (2*a+1) = 1 % (2*a+1)
    rw [show 2*(a+1) = 1+(2*a+1) by omega,Nat.add_mod_right]
  | succ j ih =>
    rw [tower_eq] at ih
    rw [tower_eq,acc,D,C]
    rw [← ZMod.natCast_eq_natCast_iff] at ih ⊢
    rw [Nat.cast_add,Nat.cast_mul (D j) (D j - C j), Nat.cast_sub (bound j)]
    push_cast at ih ⊢
    linear_combination ((D j : ZMod (2*a+1))*(acc a j) + C j)*ih

theorem symbol {a j : ℕ} (ha : a % 4 = 2) (hj : 0 < j) :
    jacobiSym (↑(2*a+1)) (tower (a+1) j) = jacobiSym (↑(2*a+1)) (C j) := by
  have hu : (2*a+1) % 4 = 1 := by omega
  have ht : Odd (tower (a+1) j) := by
    rw [tower_eq,Nat.odd_iff]
    have h := acc_dvd a (Nat.zero_le j)
    change a ∣ acc a j at h
    have := dvd_trans (show 2 ∣ a by omega) h
    omega
  rw [jacobiSym.quadratic_reciprocity_one_mod_four hu ht,
    jacobiSym.quadratic_reciprocity_one_mod_four hu (odd_C j)]
  have he : jacobiSym (↑(D j * tower (a+1) j)) (2*a+1) =
      jacobiSym (↑(C j)) (2*a+1) := by
    apply jacobiSym.mod_left'
    simp only [← Int.natCast_mod]
    exact congrArg Nat.cast (critical a j)
  have hc : ∀ i, (D i).Coprime (2*a+1) := by
    intro i
    induction i with
    | zero => exact Nat.coprime_two_left.mpr ⟨a,rfl⟩
    | succ i ih => rw [D]; exact ih.pow_left 2
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  rw [D,Int.natCast_mul,Int.natCast_pow,jacobiSym.mul_left,
    jacobiSym.sq_one' (by rw [Int.gcd_natCast_natCast]; exact hc i),one_mul] at he
  exact he

theorem step_mod {a : ℕ} (ha : a % 4 = 2) : a*(a+1) % 4 = 2 := by
  rw [Nat.mul_mod,ha, Nat.add_mod,ha]

theorem acc_mod {a : ℕ} (ha : a % 4 = 2) (k : ℕ) : acc a k % 4 = 2 := by
  induction k with
  | zero => exact ha
  | succ k ih => exact step_mod ih

private theorem restart (a k : ℕ) : tower (a+1) (k+1) = tower (a*(a+1)+1) k := by
  induction k with
  | zero => rw [tower_eq,acc]; rfl
  | succ k ih => rw [tower_succ,ih,← tower_succ]

variable {q : ℕ} [Fact q.Prime]

/-- At each step the required sign depends on the integer seed only
through the value of 2a+1 modulo a fixed odd integer. -/
def Path (q : ℕ) [Fact q.Prime] (a : ℕ) : ℕ → ZMod q → Prop
  | 0, x => x = -1
  | k+1, x => quadraticChar (ZMod q) (2*x+1) = jacobiSym (↑(2*a+1)) (C (k+1)) ∧
      Path q (a*(a+1)) k (sylvWalk x)

theorem Path.unique {a k : ℕ} {x y : ZMod q} (hq : q % 4 = 3)
    (hx : Path q a k x) (hy : Path q a k y) : x = y := by
  induction k generalizing a x y with
  | zero => rw [Path] at hx hy; exact hx.trans hy.symm
  | succ k ih =>
    rw [Path] at hx hy
    have he := ih hx.2 hy.2
    have hm : (x-y)*(x+y+1) = 0 := by
      unfold sylvWalk at he
      linear_combination he
    rcases mul_eq_zero.mp hm with h | h
    · exact sub_eq_zero.mp h
    have hn : quadraticChar (ZMod q) (-1) = -1 := by
      rw [quadraticChar_neg_one (by rw [ZMod.ringChar_zmod_n]; omega),
        ZMod.card,ZMod.χ₄_nat_eq_if_mod_four,hq,ite_eq_right (by omega)]
      decide
    have hs := hx.1.trans hy.1.symm
    rw [show 2*x+1 = -1*(2*y+1) by linear_combination 2*h,map_mul,hn] at hs
    have hz : (2*y+1 : ZMod q) = 0 := quadraticChar_eq_zero_iff.mp (by omega)
    linear_combination h - hz


private theorem power_mod {b p : ℕ} (h : p^b % 4 = 3) : Odd b ∧ p % 4 = 3 := by
  have ho : Odd b := by
    by_contra hb
    obtain ⟨j,hj⟩ := Nat.not_odd_iff_even.mp hb
    rw [hj,pow_add,Nat.mul_mod] at h
    have := Nat.mod_lt (p^j) (by decide : 0 < 4)
    interval_cases p^j % 4 <;> norm_num at h
  refine ⟨ho,?_⟩
  obtain ⟨j,hj⟩ := ho
  rw [hj,pow_succ,Nat.mul_mod] at h
  have hh : p%2 = 1 := by
    have := Nat.mod_lt (p ^ (2*j)) (by decide : 0 < 4)
    have := Nat.mod_lt p (by decide : 0 < 4)
    by_contra he
    have he' : p%4 = 0 ∨ p%4 = 2 := by omega
    rcases he' with he'|he' <;> rw [he'] at h <;> omega
  have hs : p^2 ≡ 1 [MOD 4] := by
    rw [Nat.ModEq,sq,Nat.mul_mod]
    rcases (show p%4 = 1 ∨ p%4 = 3 by omega) with hh|hh <;> rw [hh]
  rw [pow_mul,show (p^2)^j%4 = 1%4 by simpa [Nat.ModEq] using hs.pow j] at h
  simpa using h

/-- This test for a prime power uses only rational quadratic reciprocity. -/
theorem prime_power_path {a k b : ℕ} (ha : a%4 = 2)
    (ht : tower (a+1) k = q^b) : q%4 = 3 ∧ Path q a k (a:ZMod q) := by
  have hm := acc_mod ha k
  have hp : q^b % 4 = 3 := by rw [← ht,tower_eq]; omega
  obtain ⟨hb,hq⟩ := power_mod hp
  refine ⟨hq,?_⟩
  clear hp hm
  induction k generalizing a with
  | zero =>
    rw [Path,eq_neg_iff_add_eq_zero,← Nat.cast_one (R := ZMod q),← Nat.cast_add,
      ZMod.natCast_eq_zero_iff,show a+1 = q^b from ht]
    exact dvd_pow_self q hb.pos.ne'
  | succ k ih =>
    rw [Path]
    refine ⟨?_,?_⟩
    · rw [← symbol ha (Nat.succ_pos k),ht,jacobiSym.pow_right]
      have he : quadraticChar (ZMod q) (2*(a:ZMod q)+1) = jacobiSym (↑(2*a+1)) q := by
        rw [← jacobiSym.legendreSym.to_jacobiSym,legendreSym]
        push_cast
        rfl
      rw [he]
      rcases jacobiSym.trichotomy (↑(2*a+1)) q with h|h|h <;> rw [h]
      · rw [zero_pow hb.pos.ne']
      · rw [one_pow]
      · rw [hb.neg_one_pow]
    · rw [restart] at ht
      rw [show sylvWalk (a:ZMod q) = ↑(a*(a+1)) by unfold sylvWalk; push_cast; ring]
      exact ih (step_mod ha) ht

/-- Failure forces at least two distinct prime factors. -/
theorem two_primes {a k : ℕ} (ha : a % 4 = 2) (hd : q ∣ tower (a+1) k)
    (hr : ¬(q%4 = 3 ∧ Path q a k (a:ZMod q))) : (tower (a+1) k).primeFactors.Nontrivial := by
  apply (Nat.not_isPrimePow_iff_nontrivial_of_two_le
    (BackwardOrbit.two_le_tower (show 2 ≤ a+1 by omega) k)).mp
  intro hpp
  obtain ⟨r,b,hp,_,he⟩ := (isPrimePow_nat_iff _).mp hpp
  rw [← he] at hd
  have hq : q.Prime := Fact.out
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hd)
  exact hr (prime_power_path ha he.symm)

private theorem plain {a d : ℕ} (hd : d ∣ a) : jacobiSym (↑(2*a+1)) d = 1 := by
  rw [← jacobiSym.one_left d]
  apply jacobiSym.mod_left'
  rw [Int.natCast_add,Int.natCast_one,Int.natCast_mul,Nat.cast_ofNat]
  have h : (d:ℤ) ∣ 2*a := dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hd) _
  rw [Int.add_emod,Int.emod_eq_zero_of_dvd h,zero_add,Int.emod_emod]

/-- At depth two the critical value 13 and then 3 give two positive signs. -/
theorem last_pair {a : ℕ} {x : ZMod q} (h3 : 3 ∣ a) (h13 : 13 ∣ a)
    (h : Path q a 2 x) :
    quadraticChar (ZMod q) (2*x+1) = 1 ∧
    quadraticChar (ZMod q) (2*sylvWalk x+1) = 1 ∧ sylvWalk (sylvWalk x) = -1 := by
  rw [Path,Path,Path] at h
  exact ⟨h.1.trans (plain h13),h.2.1.trans (plain (dvd_mul_of_dvd_left h3 _)),h.2.2⟩


/-- The preimage whose derivative is a square, when such a preimage exists. -/
def back (q : ℕ) [Fact q.Prime] (z : ZMod q) : ZMod q :=
  ((4*z+1)^((q+1)/4)-1)/2

theorem back_step {x : ZMod q} (hq : q%4 = 3)
    (hs : quadraticChar (ZMod q) (2*x+1) = 1) : back q (sylvWalk x) = x := by
  have hn : ringChar (ZMod q) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
  have ht : (2 : ZMod q) ≠ 0 := by
    intro ht
    have := (ZMod.natCast_eq_zero_iff 2 q).mp (by norm_cast at ht ⊢)
    have := Nat.le_of_dvd (by decide : 0 < 2) this
    omega
  have he := quadraticChar_eq_pow_of_char_ne_two' hn (2*x+1)
  rw [hs,Int.cast_one,ZMod.card] at he
  rw [back,show 4*sylvWalk x+1 = (2*x+1)^2 by unfold sylvWalk; ring,← pow_mul,
    show 2*((q+1)/4) = q/2+1 by omega,pow_succ,← he,div_eq_iff ht]
  ring

/-- The two residues at distances one and two are determined by q alone. -/
theorem recover {a k b : ℕ} (ha : a%4 = 2) (h3 : 3 ∣ a) (h13 : 13 ∣ a)
    (ht : tower (a+1) (k+2) = q^b) :
    q%4 = 3 ∧ back q (-1) = (acc a (k+1) : ZMod q) ∧
      back q (back q (-1)) = (acc a k : ZMod q) := by
  let m := acc a k
  have hd : a ∣ m := acc_dvd a (Nat.zero_le k)
  have he : tower (m+1) 2 = q^b := by
    rw [← ht,tower_eq,tower_eq]; rfl
  obtain ⟨hq,hp⟩ := prime_power_path (acc_mod ha k) he
  obtain ⟨hx,hy,hz⟩ := last_pair (h3.trans hd) (h13.trans hd) hp
  have hm : (acc a (k+1) : ZMod q) = sylvWalk (m:ZMod q) := by
    unfold m
    rw [cast_acc,cast_acc,Function.iterate_succ_apply']
  rw [hm,← hz,back_step hq hy,back_step hq hx]
  exact ⟨hq,rfl,rfl⟩

/-- A test involving q only. The quadratic reconstruction must agree
with the cubic character from Eisenstein reciprocity at both positions. -/
def Compatible (q : ℕ) [Fact q.Prime] : Prop :=
  q%4 = 3 ∧ Passes q 2 (back q (back q (-1))) ∧
    sylvWalk (back q (back q (-1))) = back q (-1)

theorem compatible (hc : CubicInput) {a k b : ℕ}
    (ha : a%4 = 2) (h3 : SingleThree a) (h13 : 13 ∣ a)
    (ht : tower (a+1) (k+2) = q^b) : Compatible q := by
  obtain ⟨hq,h₁,h₂⟩ := recover ha h3.1 h13 ht
  have he : tower (acc a k+1) 2 = q^b := by
    rw [← ht,tower_eq,tower_eq]; rfl
  have hb : 0 < b := by
    have hh := BackwardOrbit.two_le_tower (show 2 ≤ a+1 by omega) (k+2)
    by_contra! h
    obtain rfl : b = 0 := by omega
    rw [ht,pow_zero] at hh
    omega
  unfold Compatible
  rw [h₂,h₁]
  exact ⟨hq,prime_power_passes hc (h3.acc k) (by decide) Fact.out hb he.symm,
    by rw [cast_acc,cast_acc,Function.iterate_succ_apply']⟩

/-- A prime failing compatibility cannot support a prime power anywhere
in the tower at depth at least two, once 13 is in the starting product. -/
theorem incompatible_hit (hc : CubicInput) {n k : ℕ} (hn : 4 ≤ n)
    (hd : q ∣ tower (prod n+1) (k+2)) (h : ¬ Compatible q) :
    (tower (prod n+1) (k+2)).primeFactors.Nontrivial := by
  have ha := EuclidClasses.prod_mod_four n
  apply (Nat.not_isPrimePow_iff_nontrivial_of_two_le
    (BackwardOrbit.two_le_tower (show 2 ≤ prod n+1 by omega) (k+2))).mp
  intro hpp
  obtain ⟨r,b,hp,_,he⟩ := (isPrimePow_nat_iff _).mp hpp
  rw [← he] at hd
  have hq : q.Prime := Fact.out
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hd)
  exact h (compatible hc ha (single_prod (by omega))
    (by rw [← seq_four]; exact seq_dvd_prod _ _ hn) he.symm)

theorem infinitelyManyComposite_of_incompatible (hc : CubicInput)
    (h : ∀ N : ℕ, ∃ n k q : ℕ, ∃ _ : Fact q.Prime,
      N ≤ n ∧ q ∣ tower (prod n+1) (k+2) ∧ ¬ Compatible q) : InfinitelyManyComposite := by
  rw [infinitelyManyComposite_iff_no_perpetual_primality]
  intro N hpp
  obtain ⟨n,k,q,hq,hn,hd,hr⟩ := h (N+4)
  have he := incompatible_hit hc (by omega) hd hr
  have hp := perpetualPrimality_iff_tower_prime.mp
    (show PerpetualPrimality n from fun i hi => hpp i (by omega)) (k+2)
  rw [Nat.Prime.primeFactors hp] at he
  simp at he

end CriticalSigns
