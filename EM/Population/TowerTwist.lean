import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.LinearAlgebra.Dimension.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic
import EM.Population.CubicDescent
import EM.Population.SquareCofactor

/-!
# An elliptic curve for two successive greedy steps

For u = 2a+1, the second iterate T₂ of the candidate a+1 satisfies
16 T₂ = u⁴ + 2u² + 13. When T₂ = d e² this puts a point on a fixed
family of quadratic twists. Its first double has an even denominator
and further doubling proves that it has infinite order. Keeping both discarded cofactors
gives an analogous twist for every two greedy steps.
-/

open WeierstrassCurve WeierstrassCurve.Affine
open CubicDescent SylvesterTower

noncomputable section

namespace TowerTwist


/-- Coefficients of an even quartic u⁴ + A u² + B with B ≡ 5 modulo 8. -/
structure Form where
  A : ℤ
  B : ℤ
  pos : A^2 < 4*B
  residue : ∃ j : ℤ, B = 8*j+5

def twist (F : Form) (d : ℕ) : Affine ℚ := ⟨0,F.A*d,0,F.B*(d:ℚ)^2,0⟩

variable {F : Form} {d : ℕ}

theorem twist_elliptic (F : Form) (hd : 0 < d) : (twist F d).IsElliptic := by
  rw [isElliptic_iff, isUnit_iff_ne_zero]
  have h : (twist F d).Δ = 16*(F.B:ℚ)^2*((F.A:ℚ)^2-4*F.B)*(d:ℚ)^6 := by
    simp [twist,Δ,b₂,b₄,b₆,b₈]
    ring
  have ha : (F.A:ℚ)^2 < 4*F.B := by exact_mod_cast F.pos
  have hb : 0 < (F.B:ℚ) := by nlinarith [sq_nonneg (F.A:ℚ)]
  rw [h]
  exact mul_ne_zero (mul_ne_zero (by positivity) (sub_ne_zero.mpr ha.ne)) (by positivity)

private theorem quadratic_ne (F : Form) (hd : 0 < d) (x : ℚ) :
    x^2 + F.A*d*x + F.B*(d:ℚ)^2 ≠ 0 := by
  have ha : (F.A:ℚ)^2 < 4*F.B := by exact_mod_cast F.pos
  have hb := mul_lt_mul_of_pos_right ha (by positivity : 0 < (d:ℚ)^2)
  nlinarith [sq_nonneg (2*x+F.A*d)]

private def dbl (F : Form) (d : ℕ) (x : ℚ) : ℚ :=
  (x^2-F.B*(d:ℚ)^2)^2 / (4*x*(x^2+F.A*d*x+F.B*(d:ℚ)^2))

private theorem double {x y : ℚ} (h : (twist F d).Nonsingular x y)
    (hd : 0 < d) (hx : x ≠ 0) :
    ∃ (z : ℚ) (hz : (twist F d).Nonsingular (dbl F d x) z),
      (Point.some x y h + Point.some x y h) = Point.some _ _ hz := by
  have he := (nonsingular_iff x y).mp h |>.1
  have hy : y ≠ (twist F d).negY x y := by
    rw [equation_iff] at he
    simp [twist,negY] at he ⊢
    intro hy
    have hz : y = 0 := by linarith
    have hu := quadratic_ne F hd x
    apply mul_ne_zero hx hu
    rw [hz] at he
    linear_combination -he
  have hx' : (twist F d).addX x x ((twist F d).slope x x y y) = dbl F d x := by
    rw [addX_self_of_Y_ne he hy]
    simp [twist,b₂,b₄,b₆,b₈,dbl]
    congr 1 <;> ring
  rw [← hx',Point.add_self_of_Y_ne hy]
  exact ⟨_,_,rfl⟩

/-- We do not require a reduced fraction. Oddness of its numerator
protects the full power of two in its denominator. -/
private def Deep (k : ℕ) (x : ℚ) : Prop :=
  ∃ a b : ℤ, Odd a ∧ (2:ℤ)^k ∣ b ∧ x*b = a

private theorem Deep.ne {k : ℕ} {x : ℚ} (h : Deep k x) : x ≠ 0 := by
  obtain ⟨a,b,ha,_,he⟩ := h
  rintro rfl
  simp at he
  have hz : a = 0 := by exact_mod_cast he.symm
  simp [hz] at ha

private theorem Deep.bound {k : ℕ} {x : ℚ} (h : Deep k x) : k < x.den := by
  obtain ⟨a,b,ha,hb,he⟩ := h
  have eq : (x.den:ℤ)*a = x.num*b := by
    suffices (x.den:ℚ)*a = x.num*b by exact_mod_cast this
    rw [← he, ← Rat.den_mul_eq_num, mul_assoc]
  have hd : (2:ℤ)^k ∣ (x.den:ℤ)*a := eq.symm ▸ dvd_mul_of_dvd_right hb _
  have hn : (2:ℕ)^k ∣ x.den*a.natAbs := by
    simpa [Int.natAbs_mul,Int.natAbs_pow] using Int.natAbs_dvd_natAbs.mpr hd
  exact Nat.lt_two_pow_self.trans_le (Nat.le_of_dvd x.den_pos
    ((ha.natAbs.coprime_two_left.pow_left k).dvd_of_dvd_mul_right hn))

private theorem Deep.step {k : ℕ} {x : ℚ} (h : Deep (k+1) x) (hd : 0 < d) :
    Deep (k+2) (dbl F d x) := by
  obtain ⟨a,b,ha,hb,he⟩ := h
  have ha0 : a ≠ 0 := by intro hz; simp [hz] at ha
  have hb0 : b ≠ 0 := by
    rintro rfl
    simp at he
    exact ha0 (by exact_mod_cast he.symm)
  have hb2 : Even b := even_iff_two_dvd.mpr
    ((dvd_pow_self 2 (Nat.succ_ne_zero k)).trans hb)
  have hbs : Even (b^2) := by rw [sq]; exact hb2.mul_right _
  refine ⟨(a^2-F.B*(d:ℤ)^2*b^2)^2,
    4*a*b*(a^2+F.A*d*a*b+F.B*(d:ℤ)^2*b^2),
    (ha.pow.sub_even (hbs.mul_left _)).pow,?_,?_⟩
  · apply dvd_mul_of_dvd_left
    rw [pow_succ (2:ℤ) (k+1)]
    obtain ⟨t,ht⟩ := hb
    exact ⟨2*a*t,by rw [ht]; ring⟩
  have ha' : (a:ℚ) ≠ 0 := by exact_mod_cast ha0
  have hb' : (b:ℚ) ≠ 0 := by exact_mod_cast hb0
  have hu := quadratic_ne F hd x
  have hx : x ≠ 0 := left_ne_zero_of_mul (he ▸ ha' : x*(b:ℚ) ≠ 0)
  unfold dbl
  push_cast
  rw [div_mul_eq_mul_div, div_eq_iff (mul_ne_zero (mul_ne_zero (by norm_num) hx) hu),← he]
  ring

private def denom : (twist F d).Point → ℕ
  | .zero => 0
  | .some x _ _ => x.den

private theorem infinite_order {x y : ℚ} (h : (twist F d).Nonsingular x y)
    (hd : 0 < d) (hx : Deep 1 x) : ¬ IsOfFinAddOrder (Point.some x y h) := by
  let P := Point.some x y h
  have grow (k : ℕ) :
      ∃ (u v : ℚ) (hu : (twist F d).Nonsingular u v),
        (2:ℕ)^k • P = Point.some u v hu ∧ Deep (k+1) u := by
    induction k with
    | zero => exact ⟨x,y,h,by rw [pow_zero,one_smul],hx⟩
    | succ k ih =>
      obtain ⟨u,v,hu,he,hk⟩ := ih
      obtain ⟨w,hw,heq⟩ := double hu hd hk.ne
      exact ⟨_,w,hw,by rw [pow_succ',mul_smul,two_smul,he,heq],hk.step (F := F) hd⟩
  intro ht
  let B := (Finset.range (addOrderOf P)).sup (fun n : ℕ => denom (n • P))
  have hb : denom ((2:ℕ)^B • P) ≤ B := by
    rw [← mod_addOrderOf_nsmul P]
    exact Finset.le_sup (f := fun n : ℕ => denom (n • P))
      (Finset.mem_range.mpr (Nat.mod_lt _ ht.addOrderOf_pos))
  obtain ⟨u,v,hu,he,hk⟩ := grow B
  rw [he] at hb
  exact (not_lt_of_ge (show u.den ≤ B+1 from Nat.le_succ_of_le hb)) hk.bound

/-- Twice the natural point already has an even denominator. -/
private theorem deep_double {a e : ℕ} (hd : 0 < d) (he : 0 < e)
    (h : (2*(a:ℚ)+1)^4 + F.A*(2*(a:ℚ)+1)^2 + F.B = 16*d*e^2) :
    Deep 1 (dbl F d (d*(2*(a:ℚ)+1)^2)) := by
  let u := 2*(a:ℚ)+1
  obtain ⟨j,hj⟩ := F.residue
  let m := 4*(a:ℤ)^4+8*(a:ℤ)^3+6*(a:ℤ)^2+2*(a:ℤ)-2*j-1
  have ho : Odd m :=
    ⟨2*(a:ℤ)^4+4*(a:ℤ)^3+3*(a:ℤ)^2+(a:ℤ)-j-1,by unfold m; ring⟩
  refine ⟨m^2,4*(e:ℤ)^2*(2*(a:ℤ)+1)^2,ho.pow,?_,?_⟩
  · rw [pow_one]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide : (2:ℤ) ∣ 4) _) _
  have hx : (d*u^2)^2 + F.A*d*(d*u^2) + F.B*(d:ℚ)^2 = d^2*(16*(d:ℚ)*e^2) := by
    unfold u
    linear_combination (d:ℚ)^2 * h
  unfold dbl
  push_cast
  change (_ / (4 * (d*u^2) * _) * _ : ℚ) = _
  rw [hx,div_mul_eq_mul_div,div_eq_iff (by unfold u; positivity)]
  rw [hj]
  unfold m u
  push_cast
  ring

/-- For every positive integer d representing the square class of the
quartic value divided by 16, the d-twist has a rational point of infinite order. -/
theorem point {a e : ℕ} (hd : 0 < d) (he : 0 < e)
    (h : (2*(a:ℚ)+1)^4 + F.A*(2*(a:ℚ)+1)^2 + F.B = 16*d*e^2) :
    ∃ P : (twist F d).Point, ¬ IsOfFinAddOrder P := by
  let u := 2*(a:ℚ)+1
  have hel := twist_elliptic F hd
  have hn : (twist F d).Nonsingular (d*u^2) (4*d^2*e*u) := by
    rw [← equation_iff_nonsingular, equation_iff]
    simp [twist,u]
    linear_combination -(d:ℚ)^3*(2*(a:ℚ)+1)^2*h
  obtain ⟨v,hv,_⟩ := double hn hd (by unfold u; positivity)
  exact ⟨_,infinite_order hv hd (deep_double hd he h)⟩

theorem positive_rank {a e : ℕ} (hd : 0 < d) (he : 0 < e)
    (h : (2*(a:ℚ)+1)^4 + F.A*(2*(a:ℚ)+1)^2 + F.B = 16*d*e^2) :
    1 ≤ Module.rank ℤ (twist F d).Point := by
  obtain ⟨P,hP⟩ := point hd he h
  have hi : LinearIndependent ℤ (fun _ : Unit => P) := by
    rw [linearIndependent_iff']
    intro S g hg i hi
    have hu : S = {i} := by ext j; have : j = i := Subsingleton.elim _ _; simp [this,hi]
    rw [hu,Finset.sum_singleton] at hg
    by_contra hne
    exact hP (isOfFinAddOrder_iff_zsmul_eq_zero.mpr ⟨g i,hne,hg⟩)
  simpa using hi.cardinal_le_rank


def standard : Form := ⟨2,13,by decide,1,by decide⟩

/-- The d-twist of y² = x³ + 2x² + 13x. -/
abbrev curve (d : ℕ) := twist standard d

theorem elliptic (hd : 0 < d) : (curve d).IsElliptic := twist_elliptic standard hd

open Mullin AutonomousBranch

theorem quartic (a k : ℕ) :
    (2*acc a k+1)^4 + 2*(2*acc a k+1)^2 + 13 = 16*tower (a+1) (k+2) := by
  rw [tower_eq,acc,acc]
  ring

/-- This needs no primality of the term, nor of any preceding term. -/
theorem tower_rank {a k e : ℕ} (hd : 0 < d)
    (ht : tower (a+1) (k+2) = d*e^2) :
    1 ≤ Module.rank ℤ (curve d).Point := by
  have he : 0 < e := by
    by_contra! h
    obtain rfl : e = 0 := by omega
    rw [tower_eq] at ht
    simp at ht
  apply positive_rank (F := standard) (a := acc a k) hd he
  have h := quartic a k
  rw [ht,← mul_assoc] at h
  norm_num [standard]
  exact_mod_cast h

private theorem odd_power {a k b p : ℕ} (ha : 0 < a)
    (ht : tower (a+1) (k+2) = p^b) : Odd b := by
  by_contra h
  obtain ⟨j,hj⟩ := Nat.not_odd_iff_even.mp h
  rw [hj,pow_add,tower_eq,acc] at ht
  let m := acc a (k+1)
  have hm : 0 < m := by
    have hu := BackwardOrbit.two_le_tower (show 2 ≤ a+1 by omega) (k+1)
    rw [tower_eq] at hu
    unfold m; omega
  change m*(m+1)+1 = p^j*p^j at ht
  rcases le_or_gt (p^j) m with hle | hgt
  · nlinarith [Nat.mul_le_mul hle hle]
  have hl : m+1 ≤ p^j := hgt
  nlinarith [Nat.mul_le_mul hl hl]

/-- At any depth at least two, a rank-zero prime divisor rules out
every prime power, even at a hit that passes the cubic test. -/
theorem two_primes {a k p : ℕ} (ha : 0 < a) (hp : p.Prime)
    (hdiv : p ∣ tower (a+1) (k+2)) (hz : Module.rank ℤ (curve p).Point = 0) :
    (tower (a+1) (k+2)).primeFactors.Nontrivial := by
  apply (Nat.not_isPrimePow_iff_nontrivial_of_two_le
    (BackwardOrbit.two_le_tower (show 2 ≤ a+1 by omega) (k+2))).mp
  intro hpp
  obtain ⟨r,b,hr,_,he⟩ := (isPrimePow_nat_iff _).mp hpp
  rw [← he] at hdiv
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hp hr).mp (hp.dvd_of_dvd_pow hdiv)
  obtain ⟨j,hj⟩ := odd_power ha he.symm
  have hu := tower_rank (a := a) (k := k) (e := p^j) hp.pos
    (by rw [← he,hj,pow_succ',mul_comm 2 j,pow_mul])
  rw [hz] at hu
  exact one_ne_zero (le_antisymm hu zero_le)

/-- If the previous two candidates were prime, apply the rank bound
to the actual next candidate. -/
theorem on_orbit {n e : ℕ} (hd : 0 < d)
    (h₀ : (prod n+1).Prime) (h₁ : (prod (n+1)+1).Prime)
    (h : prod (n+2)+1 = d*e^2) :
    1 ≤ Module.rank ℤ (curve d).Point := by
  apply tower_rank (a := prod n) (k := 0) (e := e) hd
  rw [← h,tower_eq,acc,acc,show acc (prod n) 0 = prod n from rfl,
    prod_succ (n+1),seq_succ,euclid_minFac_self_of_prime h₁,prod_succ n,
    seq_succ,euclid_minFac_self_of_prime h₀]

/-- A rank-zero hit is sufficient for an actual composite, even if the
greedy orbit diverges from the tower before reaching the hit. -/
theorem composite_in_window {n k p : ℕ} (hp : p.Prime)
    (hdiv : p ∣ tower (prod n+1) (k+2)) (hz : Module.rank ℤ (curve p).Point = 0) :
    ∃ i ≤ k+2, ¬(prod (n+i)+1).Prime := by
  by_contra! hprime
  have he (j : ℕ) (hj : j ≤ k+2) : prod (n+j) = acc (prod n) j := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [← Nat.add_assoc n j 1,prod_succ,seq_succ,
        euclid_minFac_self_of_prime (hprime j (by omega)),ih (by omega),acc]
  have ht : (tower (prod n+1) (k+2)).Prime := by
    rw [tower_eq,← he _ le_rfl]
    exact hprime _ le_rfl
  have hh := tower_rank (d := p) (e := 1) (a := prod n) (k := k) hp.pos
    (by simpa using ((Nat.prime_dvd_prime_iff_eq hp ht).mp hdiv).symm)
  rw [hz] at hh
  exact one_ne_zero (le_antisymm hh zero_le)

theorem infinitelyManyComposite_of_rank_zero
    (h : ∀ N : ℕ, ∃ n k p : ℕ, N ≤ n ∧ p.Prime ∧ p ∣ tower (prod n+1) (k+2) ∧
      Module.rank ℤ (curve p).Point = 0) :
    InfinitelyManyComposite := by
  intro N
  obtain ⟨n,k,p,hn,hp,hd,hz⟩ := h N
  obtain ⟨i,_,hi⟩ := composite_in_window hp hd hz
  exact ⟨n+i,by omega,hi⟩

/-- The quartic attached to the two discarded cofactors c and b. -/
def pairForm (c b : ℕ) (hc : Odd c) (hb : 0 < b) : Form where
  A := 4*c-2
  B := 16*(c:ℤ)^2*b-4*c+1
  pos := by
    have hc' : 0 < (c:ℤ) := by obtain ⟨j,hj⟩ := hc; omega
    have hb' : (1:ℤ) ≤ b := by omega
    nlinarith [mul_le_mul_of_nonneg_left hb' (sq_nonneg (c:ℤ))]
  residue := by
    obtain ⟨j,rfl⟩ := hc
    exact ⟨2*(2*(j:ℤ)+1)^2*b-j-1,by push_cast; ring⟩

/-- Two arbitrary steps starting at a. Only the exact cofactor equations
and parity of the first cofactor are needed. -/
theorem pair_rank {a p r c b e : ℕ} (hc : Odd c) (hb : 0 < b) (hd : 0 < d)
    (h₁ : p*c = a+1) (h₂ : r*b = a*p+1) (h₃ : a*p*r+1 = d*e^2) :
    1 ≤ Module.rank ℤ (twist (pairForm c b hc hb) (b*d)).Point := by
  have he : 0 < e := by
    by_contra! h
    obtain rfl : e = 0 := by omega
    simp at h₃
  have hcp : 0 < c := by obtain ⟨j,hj⟩ := hc; omega
  apply positive_rank (a := a) (Nat.mul_pos hb hd) (Nat.mul_pos hcp he)
  have f₁ : (p:ℚ)*c = a+1 := by exact_mod_cast h₁
  have f₂ : (r:ℚ)*b = a*p+1 := by exact_mod_cast h₂
  have f₃ : (a:ℚ)*p*r+1 = d*e^2 := by exact_mod_cast h₃
  have h₄ : (c:ℚ)*(a:ℚ)*p = a*(a+1) := by linear_combination (a:ℚ)*f₁
  have h₅ : (b:ℚ)*d*e^2 = (a:ℚ)*p*(a*p+1)+b := by
    linear_combination (a:ℚ)*p*f₂ - (b:ℚ)*f₃
  simp only [pairForm]
  push_cast
  linear_combination -16*(c:ℚ)^2*h₅ -
    16*((c:ℚ)*a*p+a*(a+1)+c)*h₄

/-- On the original orbit, the two preceding cofactors fix the form.
The third candidate supplies the twist parameter up to a square. -/
theorem greedy_rank {n c b e : ℕ} (hc : Odd c) (hb : 0 < b) (hd : 0 < d)
    (h₁ : seq (n+1)*c = prod n+1) (h₂ : seq (n+2)*b = prod (n+1)+1)
    (h₃ : prod (n+2)+1 = d*e^2) :
    1 ≤ Module.rank ℤ (twist (pairForm c b hc hb) (b*d)).Point := by
  rw [prod_succ] at h₂
  rw [prod_succ,prod_succ] at h₃
  exact pair_rank hc hb hd h₁ h₂ h₃

open QuadraticStep

private theorem cofactor_odd (n : ℕ) : Odd (cofactor n) := by
  apply Nat.not_even_iff_odd.mp
  intro he
  have hd : 2 ∣ prod n + 1 := by
    rw [← seq_mul_cofactor]
    exact dvd_mul_of_dvd_right (even_iff_two_dvd.mp he) _
  exact Nat.prime_two.not_dvd_one ((Nat.dvd_add_right (EuclidClasses.two_dvd_prod n)).mp hd)

/-- A family fixed by the two steps preceding the candidate at n+2. -/
def family (n d : ℕ) : Affine ℚ :=
  twist (pairForm (cofactor n) (cofactor (n+1)) (cofactor_odd n) (cofactor_pos _))
    (cofactor (n+1)*d)

theorem family_elliptic (n : ℕ) (hd : 0 < d) : (family n d).IsElliptic :=
  twist_elliptic _ (Nat.mul_pos (cofactor_pos _) hd)

theorem family_rank {n e : ℕ} (hd : 0 < d) (h : prod (n+2)+1 = d*e^2) :
    1 ≤ Module.rank ℤ (family n d).Point :=
  greedy_rank (cofactor_odd n) (cofactor_pos _) hd
    (seq_mul_cofactor n) (seq_mul_cofactor (n+1)) h

/-- This test on the selected prime needs no prime run. A zero rank
forces a larger discarded prime of odd multiplicity. -/
theorem passed_of_rank_zero {n : ℕ}
    (hz : Module.rank ℤ (family n (seq (n+3))).Point = 0) :
    ∃ r, SquareCofactor.Passed (n+2) r := by
  apply SquareCofactor.exists_passed
  rintro ⟨e,he⟩
  have ht : prod (n+2)+1 = seq (n+3)*e^2 := by rw [← seq_mul_cofactor,he,sq]
  have hr := family_rank (seq_succ_pos (n+2)) ht
  change 1 ≤ Module.rank ℤ (family n (seq (n+3))).Point at hr
  rw [hz] at hr
  exact one_ne_zero (le_antisymm hr zero_le)

end TowerTwist
