import EM.Population.BackwardLevels
import EM.Population.WeakErgodicity
import EM.Population.ClassInfinitude

/-!
# The cubic character on the backward orbit

For the autonomous walk from any a divisible by 3 exactly once, a terminal
prime power with base q forces every earlier accumulator to have the same
nontrivial cubic character as 3 modulo q. At each positive depth at most
one residue in the backward orbit passes this test. The external input
is an Eisenstein reciprocity calculation checked on PF1.
-/

open Mullin AutonomousBranch SylvesterTower BackwardLevels

namespace CubicDescent

/-- Rational integer consequence of cubic reciprocity, proved on PF1. -/
def CubicInput : Prop :=
  ∀ m q d b : ℕ, 3 ∣ m → q.Prime → 0 < b → ¬3 ∣ b → q^b = m^2 + m + 1 → d ∣ m → ¬3 ∣ d →
    (d : ZMod q)^((q-1)/3) = 1

/-- The running product in the take-all recurrence, including after any
composite. The corresponding tower term is acc a k + 1. -/
def acc (a : ℕ) : ℕ → ℕ
  | 0 => a
  | k+1 => acc a k * (acc a k + 1)

theorem tower_eq (a k : ℕ) : tower (a+1) k = acc a k + 1 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [tower_succ,ih,Nat.add_sub_cancel,acc,mul_comm]

theorem cast_acc (a k q : ℕ) :
    (acc a k : ZMod q) = sylvWalk^[k] (a : ZMod q) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [acc,Nat.cast_mul,Nat.cast_add,Nat.cast_one,ih,Function.iterate_succ_apply',sylvWalk]
    ring

theorem acc_dvd (a : ℕ) {i j : ℕ} (h : i ≤ j) : acc a i ∣ acc a j := by
  induction h with
  | refl => exact dvd_rfl
  | step _ ih => rw [acc]; exact dvd_mul_of_dvd_left ih _

/-- Starting products with a single factor of 3. -/
def SingleThree (a : ℕ) : Prop := 3 ∣ a ∧ ¬9 ∣ a

theorem SingleThree.acc {a : ℕ} (ha : SingleThree a) (k : ℕ) :
    SingleThree (CubicDescent.acc a k) := by
  induction k with
  | zero => exact ha
  | succ k ih =>
    rw [CubicDescent.acc]
    obtain ⟨h3,h9⟩ := ih
    refine ⟨dvd_mul_of_dvd_left h3 _,fun h => h9 ?_⟩
    have hc : Nat.Coprime 3 (CubicDescent.acc a k + 1) :=
      Nat.prime_three.coprime_iff_not_dvd.mpr (by omega)
    exact (hc.pow_left 2).dvd_of_dvd_mul_right h

theorem single_prod {n : ℕ} (hn : 1 ≤ n) : SingleThree (prod n) :=
  ⟨EuclidClasses.three_dvd_prod hn,
    Nat.squarefree_iff_prime_squarefree.mp (prod_squarefree n) 3 Nat.prime_three⟩

/-- The cubic residue test, valued in the prime field. -/
def chi {q : ℕ} (x : ZMod q) : ZMod q := x ^ ((q-1)/3)

theorem colour_of_dvd (hc : CubicInput) {m q r b : ℕ} (hm : 3 ∣ m)
    (hq : q.Prime) (hb : 0 < b) (hb3 : ¬3 ∣ b) (he : q^b = m^2 + m + 1)
    (hr : SingleThree r) (hd : r ∣ m) :
    chi (r : ZMod q) = chi 3 := by
  obtain ⟨⟨d,rfl⟩,h9⟩ := hr
  have h3 : ¬3 ∣ d := by omega
  rw [Nat.cast_mul,Nat.cast_ofNat,chi,mul_pow,hc m q d b hm hq hb hb3 he
    ((dvd_mul_left _ _).trans hd) h3,mul_one]
  rfl

/-- If the last term is a prime power, its base q sees the preceding
accumulator as a primitive cube root. Since 3 divides q^b-1 only once,
neither b nor (q-1)/3 can be a multiple of 3. -/
private theorem terminal {m q b : ℕ} (hq : q.Prime) (hb : 0 < b)
    (he : q^b = m^2 + m + 1) (hs : SingleThree (m * (m+1))) :
    ¬3 ∣ b ∧ Even ((q-1)/3) ∧ (chi (m : ZMod q))^3 = 1 ∧ chi (m : ZMod q) ≠ 1 := by
  let : Fact q.Prime := ⟨hq⟩
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hq1 : q^b-1 = m*(m+1) := by rw [he,Nat.add_sub_cancel]; ring
  obtain ⟨h3,h9⟩ := hs
  rw [← hq1] at h3 h9
  have hq0 : q ∣ q^b := dvd_pow_self q hb.ne'
  have h0 : (m:ZMod q)^2 + m + 1 = 0 := by
    rw [← Nat.cast_pow,← Nat.cast_add,← Nat.cast_one (R := ZMod q),
      ← Nat.cast_add,← he,ZMod.natCast_eq_zero_iff]
    exact hq0
  have hcube : (m:ZMod q)^3 = 1 := by linear_combination ((m:ZMod q)-1)*h0
  have hn : (m:ZMod q) ≠ 1 := by
    intro heq
    have hz : ((3:ℕ):ZMod q) = 0 := by rw [heq] at h0; norm_num at h0 ⊢; exact h0
    have heq' := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp
      ((ZMod.natCast_eq_zero_iff _ _).mp hz)
    have hpos := pow_pos hq.pos b
    have hdiv : 3 ∣ q^b := by simpa only [heq'] using hq0
    omega
  have hne : (m:ZMod q) ≠ 0 := by intro h; rw [h] at h0; simp at h0
  have ho := orderOf_eq_prime hcube hn
  have hd : 3 ∣ q-1 := ho ▸ orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hne)
  have h9q : ¬9 ∣ q-1 := fun h => h9 (h.trans (Nat.sub_one_dvd_pow_sub_one q b))
  have h2 : q ≠ 2 := by omega
  have hodd := hq.eq_two_or_odd.resolve_left h2
  have hb' : ¬3 ∣ b := by
    intro h
    apply h9
    apply dvd_trans _ (Nat.pow_sub_one_dvd_pow_sub_one q h)
    obtain ⟨v,hv⟩ := hd
    have heq : q = 3*v+1 := by have := hq.two_le; omega
    rw [heq,show (3*v+1)^3 = 9*(3*v^3+3*v^2+v)+1 by ring,Nat.add_sub_cancel]
    exact dvd_mul_right _ _
  refine ⟨hb',⟨(q-1)/6,by omega⟩,?_,?_⟩
  · rw [chi,← pow_mul,mul_comm,pow_mul,hcube,one_pow]
  intro hx
  have h := orderOf_dvd_of_pow_eq_one hx
  rw [ho] at h
  omega

/-- For q ≡ 1 mod 3 and q ≢ 1 mod 9 the equation 3u = 1 mod
(q-1)/3 has a solution. This gives a cube root inside the kernel. -/
private theorem cube_of_chi {q : ℕ} (h9 : ¬9 ∣ q-1) (h3 : 3 ∣ q-1)
    {x : ZMod q} (h : chi x = 1) : ∃ y : ZMod q, y^3 = x := by
  let e := (q-1)/3
  have he : ¬3 ∣ e := by unfold e; omega
  have hu : ∃ u v : ℕ, u * 3 = e*v + 1 := by
    rcases (by omega : e%3 = 1 ∨ e%3 = 2) with h1|h2
    · exact ⟨(e*2+1)/3,2,by omega⟩
    exact ⟨(e+1)/3,1,by omega⟩
  obtain ⟨u,v,hv⟩ := hu
  refine ⟨x^u,?_⟩
  rw [← pow_mul,hv,pow_succ,pow_mul,show x^e = 1 from h,one_pow,one_mul]

/-- At two consecutive prime candidates all divisors of the product
before the first one have a prescribed cubic status at the second.
The unique exception among the selected primes is 3. -/
theorem cubes_at_pair (hc : CubicInput) {n : ℕ} (hn : 1 ≤ n)
    (hp : (prod n+1).Prime) (hq : (prod (n+1)+1).Prime)
    {d : ℕ} (hd : d ∣ prod n) :
    (∃ y : ZMod (prod (n+1)+1), y^3 = d) ↔ ¬3 ∣ d := by
  let q := prod (n+1)+1
  let : Fact q.Prime := ⟨hq⟩
  have he : q = prod n^2 + prod n + 1 := by
    unfold q
    rw [prod_succ,seq_succ,euclid_minFac_self_of_prime hp]
    ring
  have hs := single_prod hn
  have hs' : SingleThree (q-1) := by
    unfold q
    rw [Nat.add_sub_cancel]
    exact single_prod (by omega)
  have he' : q^1 = prod n^2 + prod n + 1 := (pow_one q).trans he
  constructor
  · rintro ⟨y,hy⟩ h3
    have hd' : SingleThree d := ⟨h3,fun h => hs.2 (h.trans hd)⟩
    have hcol : chi (d:ZMod q) = chi 3 :=
      colour_of_dvd hc hs.1 hq (by decide : 0 < 1) (by decide) he' hd' hd
    have ht := terminal hq (by decide : 0 < 1) he' (hs.acc 1)
    have hcol' : chi (prod n:ZMod q) = chi 3 :=
      colour_of_dvd hc hs.1 hq (by decide : 0 < 1) (by decide) he' hs dvd_rfl
    have nd : ¬q ∣ d := by
      intro h
      have := Nat.le_of_dvd (show 0 < prod n by have := prod_ge_two n; omega) (h.trans hd)
      omega
    have hy' : y ≠ 0 := by
      intro hz
      apply nd
      rw [← ZMod.natCast_eq_zero_iff,← hy,hz,zero_pow (by decide : 3 ≠ 0)]
    apply ht.2.2.2
    rw [hcol',← hcol,← hy,chi,← pow_mul,Nat.mul_div_cancel' hs'.1]
    exact ZMod.pow_card_sub_one_eq_one hy'
  intro h3
  exact cube_of_chi hs'.2 hs'.1 (hc _ _ _ _ hs.1 hq (by decide : 0 < 1) (by decide)
    he' hd h3)

/-- A residue allowed by the cubic test at depth k. All positions
strictly before the hit must have the prescribed character. -/
def Passes (q k : ℕ) (x : ZMod q) : Prop :=
  sylvWalk^[k] x = -1 ∧ Even ((q-1)/3) ∧ chi (3:ZMod q)^3 = 1 ∧
    chi (3:ZMod q) ≠ 1 ∧ ∀ i < k, chi (sylvWalk^[i] x) = chi 3

theorem prime_power_passes (hc : CubicInput) {a k q b : ℕ} (ha : SingleThree a)
    (hk : 0 < k) (hq : q.Prime) (hb : 0 < b) (hpow : q^b = tower (a+1) k) :
    Passes q k (a : ZMod q) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  let m := acc a j
  have he : q^b = m^2 + m + 1 := by unfold m; rw [hpow,tower_eq,acc]; ring
  obtain ⟨hb3,ht⟩ := terminal hq hb he (ha.acc (j+1))
  have hcol (i : ℕ) (hi : i ≤ j) : chi (acc a i : ZMod q) = chi 3 :=
    colour_of_dvd hc (ha.acc j).1 hq hb hb3 he (ha.acc i) (acc_dvd _ hi)
  rw [show chi (m:ZMod q) = chi 3 from hcol j le_rfl] at ht
  refine ⟨?_,ht.1,ht.2.1,ht.2.2,?_⟩
  · rw [← cast_acc,eq_neg_iff_add_eq_zero,← Nat.cast_one (R := ZMod q),← Nat.cast_add,
      ← tower_eq,← hpow,ZMod.natCast_eq_zero_iff]
    exact dvd_pow_self q hb.ne'
  intro i hi
  rw [← cast_acc]
  exact hcol i (by omega)

theorem prime_passes (hc : CubicInput) {a k : ℕ} (ha : SingleThree a) (hk : 0 < k)
    (hp : (tower (a+1) k).Prime) :
    Passes (tower (a+1) k) k (a : ZMod (tower (a+1) k)) :=
  prime_power_passes hc ha hk hp (by decide : 0 < 1) (pow_one _)

theorem Passes.step {q k : ℕ} {x : ZMod q} (h : Passes q (k+1) x) :
    Passes q k (sylvWalk x) := by
  obtain ⟨hit,he,hc,hn,hs⟩ := h
  rw [Function.iterate_succ_apply] at hit
  exact ⟨hit,he,hc,hn,fun i hi => hs (i+1) (by omega)⟩

/-- The two preimages have product minus their common image. If both
passed, their product would have character c². But the image has
character c (or 1 at the last step), incompatible with c of order three.
This also excludes a double root. -/
theorem Passes.no_pair {q k : ℕ} {x y : ZMod q}
    (hx : Passes q (k+1) x) (hy : Passes q (k+1) y) (hsum : x+y+1 = 0) : False := by
  have hmul : x*y = -sylvWalk x := by
    unfold sylvWalk
    linear_combination x*hsum
  let c := chi (3:ZMod q)
  have hc : c^3 = 1 := hx.2.2.1
  have hn : c ≠ 1 := hx.2.2.2.1
  have h1 : chi x = c := hx.2.2.2.2 0 (by omega)
  have h2 : chi y = c := hy.2.2.2.2 0 (by omega)
  have hneg (z : ZMod q) : chi (-z) = chi z := hx.2.1.neg_pow z
  have hh : c^2 = chi (sylvWalk x) := by
    calc
      c^2 = chi x * chi y := by rw [h1,h2,sq]
      _ = chi (x*y) := (mul_pow _ _ _).symm
      _ = _ := by rw [hmul,hneg]
  apply hn
  cases k with
  | zero =>
    have hlast : sylvWalk x = -1 := hx.step.1
    rw [hlast,hneg,show chi (1:ZMod q) = 1 from one_pow _] at hh
    linear_combination hc - c*hh
  | succ k =>
    have hi : chi (sylvWalk x) = c := hx.step.2.2.2.2 0 (by omega)
    rw [hi] at hh
    linear_combination hc - (c+1)*hh

theorem Passes.unique {q k : ℕ} (hq : q.Prime) {x y : ZMod q}
    (hx : Passes q k x) (hy : Passes q k y) : x = y := by
  let : Fact q.Prime := ⟨hq⟩
  induction k generalizing x y with
  | zero => exact hx.1.trans hy.1.symm
  | succ k ih =>
    have hxy := ih hx.step hy.step
    have hz : (x-y)*(x+y+1) = 0 := by
      unfold sylvWalk at hxy
      linear_combination hxy
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right (hx.no_pair hy))

/-- A modular witness that uses neither a size comparison with a tower
term nor primality tests on the intervening terms. -/
def Rejects (q k : ℕ) (x : ZMod q) : Prop :=
  sylvWalk^[k] x = -1 ∧ ¬ Passes q k x

/-- At every positive level a passing residue has a rejected reflection. -/
theorem Passes.reflect {q k : ℕ} {x : ZMod q} (hx : Passes q (k+1) x) :
    Rejects q (k+1) (-1-x) := by
  refine ⟨?_,fun hy => hx.no_pair hy (by ring)⟩
  rw [Function.iterate_succ_apply,show sylvWalk (-1-x) = sylvWalk x by unfold sylvWalk; ring]
  exact hx.step.1

/-- Two simple ways for every hit at a positive level to fail the test.
In the first case the last preimage is a cube root of unity and the
character exponent kills it. In the second the required colour is trivial. -/
theorem reject_of_modulus {q k : ℕ} {x : ZMod q} (hk : 0 < k)
    (hh : sylvWalk^[k] x = -1) (hq : 9 ∣ q-1 ∨ chi (3:ZMod q) = 1) :
    Rejects q k x := by
  refine ⟨hh,fun hp => hp.2.2.2.1 ?_⟩
  rcases hq with h9|h3
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    let z := sylvWalk^[j] x
    have hz : z*z + z = -1 := by rw [Function.iterate_succ_apply'] at hh; exact hh
    have hz3 : z^3 = 1 := by linear_combination (z-1)*hz
    have hc : chi z = chi 3 := hp.2.2.2.2 j (by omega)
    obtain ⟨v,hv⟩ : 3 ∣ (q-1)/3 := by omega
    rw [← hc,chi,hv,pow_mul,hz3,one_pow]
  exact h3

theorem hit_dvd {a k q : ℕ} (h : sylvWalk^[k] (a : ZMod q) = -1) :
    q ∣ tower (a+1) k := by
  rw [tower_eq,← ZMod.natCast_eq_zero_iff,Nat.cast_add,Nat.cast_one,cast_acc,h,neg_add_cancel]

/-- A failed test provides two distinct prime divisors, even for an
autonomous tower that has continued past an earlier composite. -/
theorem Rejects.two_primes (hc : CubicInput) {a k q : ℕ} (ha : SingleThree a)
    (hq : q.Prime) (hk : 0 < k) (h : Rejects q k (a:ZMod q)) :
    (tower (a+1) k).primeFactors.Nontrivial := by
  have hpos : 0 < a := by have := ha.2; omega
  have ht := BackwardOrbit.two_le_tower (show 2 ≤ a+1 by omega) k
  apply (Nat.not_isPrimePow_iff_nontrivial_of_two_le ht).mp
  intro hp
  obtain ⟨r,b,hr,hb,he⟩ := (isPrimePow_nat_iff _).mp hp
  have hd := hit_dvd h.1
  rw [← he] at hd
  have heq := (Nat.prime_dvd_prime_iff_eq hq hr).mp (hq.dvd_of_dvd_pow hd)
  subst r
  exact h.2 (prime_power_passes hc ha hk hq hb he)

theorem Rejects.composite (hc : CubicInput) {a k q : ℕ} (ha : SingleThree a)
    (hq : q.Prime) (hk : 0 < k) (h : Rejects q k (a:ZMod q)) :
    ¬ (tower (a+1) k).Prime := by
  intro hp
  have he := (Nat.prime_dvd_prime_iff_eq hq hp).mp (hit_dvd h.1)
  subst q
  exact h.2 (prime_passes hc ha hk hp)

/-- Among any two distinct residues at the same positive level, at
least one certifies compositeness for every seed in that class with
exactly one factor of 3. -/
theorem reject_of_pair {q k : ℕ} (hq : q.Prime) {x y : ZMod q} (hne : x ≠ y)
    (hx : sylvWalk^[k] x = -1) (hy : sylvWalk^[k] y = -1) :
    Rejects q k x ∨ Rejects q k y := by
  by_cases h : Passes q k x
  · exact Or.inr ⟨hy,fun h' => hne (h.unique hq h')⟩
  exact Or.inl ⟨hx,h⟩

/-- Application to the original orbit. A rejected hit forces an actual
composite no later than its depth, even if the run ends early. -/
theorem composite_in_window (hc : CubicInput) {n k q : ℕ} (hn : 1 ≤ n)
    (hq : q.Prime) (hk : 0 < k) (h : Rejects q k (prod n:ZMod q)) :
    ∃ i ≤ k, ¬(prod (n+i)+1).Prime := by
  by_contra! hprime
  have he (j : ℕ) (hj : j ≤ k) : prod (n+j) = acc (prod n) j := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [← Nat.add_assoc n j 1,prod_succ,seq_succ,
        euclid_minFac_self_of_prime (hprime j (by omega)),ih (by omega),acc]
  apply h.composite hc (single_prod hn) hq hk
  rw [tower_eq,← he k le_rfl]
  exact hprime k le_rfl

theorem infinitelyManyComposite_of_rejected_hits (hc : CubicInput)
    (h : ∀ N : ℕ, ∃ n k q : ℕ, N ≤ n ∧ q.Prime ∧ 0 < k ∧ Rejects q k (prod n:ZMod q)) :
    InfinitelyManyComposite := by
  intro N
  obtain ⟨n,k,q,hn,hq,hk,hr⟩ := h (N+1)
  obtain ⟨i,_,hi⟩ := composite_in_window hc (by omega) hq hk hr
  exact ⟨n+i,by omega,hi⟩

end CubicDescent
