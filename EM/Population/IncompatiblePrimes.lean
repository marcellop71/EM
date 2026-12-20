import EM.Population.CriticalSigns
import EM.Population.UniformFreezing
import EM.Population.SeedTypes
import EM.Ensemble.Structure

/-!
# Infinitely many primes admitting a two-step hit but no compatible path

The parametrization x = -t³/(t³+1) makes x/(x+1) a cube. At a prime
dividing the numerator of f(f(x))+1 neither x nor its reflection can
pass the cubic test. A Jacobi calculation rules out the other first
preimage of -1 for at least one such prime, using the derivative sign.
-/

open Finset BackwardLevels CubicDescent CriticalSigns

namespace IncompatiblePrimes

/-- Clear the denominator (y+1)⁴ in f(f(-y/(y+1))) + 1. -/
def value (y : ℕ) := y^4+3*y^3+5*y^2+3*y+1

private theorem residue {t : ℕ} (ht : ¬3 ∣ t) : (t^3)^2 % 3 = 1 := by
  rw [← pow_mul,Nat.pow_mod]
  rcases (by omega : t%3 = 1 ∨ t%3 = 2) with h|h <;> rw [h]

private theorem mod_three {t : ℕ} (ht : ¬3 ∣ t) : value (t^3) % 3 = 1 := by
  have he := residue ht
  have hd : (t^3)^4 % 3 = 1 := by
    rw [show 4 = 2*2 from rfl,pow_mul,Nat.pow_mod,he]
  unfold value
  omega

/-- This selects a factor where the reflected image has nonsquare derivative. -/
theorem jacobi {t : ℕ} (h2 : 2 ∣ t) (h3 : ¬3 ∣ t) :
    jacobiSym (-(((t^3)^2+1:ℕ):ℤ)) (value (t^3)) = -1 := by
  let y := t^3
  have h4 : 4 ∣ y := by
    obtain ⟨u,hu⟩ := h2
    exact ⟨2*u^3,by unfold y; rw [hu]; ring⟩
  have hu : (y^2+1)%4 = 1 := by
    have := h4.trans (dvd_pow_self y (by decide : 2 ≠ 0))
    omega
  have hv : value y % 4 = 1 := by
    have := h4.trans (dvd_pow_self y (by decide : 2 ≠ 0))
    have := h4.trans (dvd_pow_self y (by decide : 3 ≠ 0))
    have := h4.trans (dvd_pow_self y (by decide : 4 ≠ 0))
    unfold value
    omega
  have ho : Odd (value y) := Nat.odd_iff.mpr (by omega)
  have he : jacobiSym (↑(value y)) (y^2+1) = jacobiSym (-3) (y^2+1) := by
    apply jacobiSym.mod_left'
    have h : (value y : ℤ) = -3+((y:ℤ)^2+3*y+4)*((y^2+1:ℕ):ℤ) := by
      unfold value
      push_cast
      ring
    rw [h,Int.add_mul_emod_self_right]
  change jacobiSym (-((y^2+1:ℕ):ℤ)) (value y) = -1
  rw [← neg_one_mul,jacobiSym.mul_left,jacobiSym.at_neg_one ho,
    ZMod.χ₄_nat_one_mod_four hv,one_mul,jacobiSym.quadratic_reciprocity_one_mod_four hu ho,he,
    UniformFreezing.jacobiSym_neg_one_mod_four (by decide : (-3:ℤ) < 0) (by decide) (by omega),
    show (-3 : ℤ).natAbs = 3 by decide,
    UniformFreezing.jacobiSym_two_mod_three (by have := residue h3; unfold y; omega)]

variable {q : ℕ} [Fact q.Prime]

def Good (q : ℕ) [Fact q.Prime] : Prop :=
  ∃ x : ZMod q, Passes q 2 x ∧ IsSquare (2*sylvWalk x+1)

theorem compatible_good (hc : Compatible q) : Good q := by
  obtain ⟨hq,hp,he⟩ := hc
  refine ⟨_,hp,?_⟩
  have ht : (2 : ZMod q) ≠ 0 := by
    intro ht
    have := (ZMod.natCast_eq_zero_iff 2 q).mp (by norm_cast at ht ⊢)
    have := Nat.le_of_dvd (by decide : 0 < 2) this
    omega
  have hz : sylvWalk (back q (-1)) = -1 := by
    rw [← he]
    exact hp.1
  have hs : (4*(-1)+1 : ZMod q) = (2*back q (-1)+1)^2 := by
    unfold sylvWalk at hz
    linear_combination -4*hz
  rw [he,show 2*back q (-1)+1 = (4*(-1)+1 : ZMod q)^((q+1)/4) by
        unfold back; field_simp; ring,hs]
  exact (IsSquare.sq _).pow _

private theorem fails {w : ZMod q} (hw' : chi w = chi (w+1)) (hp : Passes q 2 w) : False := by
  have hc : chi w = chi 3 := hp.2.2.2.2 0 (by decide)
  have hd : chi (sylvWalk w) = chi 3 := hp.2.2.2.2 1 (by decide)
  have ht : chi (sylvWalk w) = chi w * chi (w+1) := by
    rw [show sylvWalk w = w*(w+1) by unfold sylvWalk; ring,chi,chi,chi,mul_pow]
  rw [← hw',hc,hd] at ht
  apply hp.2.2.2.1
  linear_combination hp.2.2.1 + (chi (3:ZMod q)+1)*ht


/-- The two preimages of z have the same cubic character under the
parametrization. Each fails the cubic test. The opposite z-branch
fails the square test. -/
theorem obstruction {x : ZMod q} (hh : sylvWalk (sylvWalk x) = -1)
    (he : chi x = chi (x+1)) (hn : ¬ IsSquare (-(2*sylvWalk x+1))) : ¬ Good q := by
  rintro ⟨w,hp,hs⟩
  have hw : sylvWalk (sylvWalk w) = -1 := hp.1
  have hz : sylvWalk w = sylvWalk x := by
    have ht : (sylvWalk w-sylvWalk x)*(sylvWalk w+sylvWalk x+1) = 0 := by
      simp only [sylvWalk] at hh hw ⊢
      linear_combination hw-hh
    rcases mul_eq_zero.mp ht with h|h
    · exact sub_eq_zero.mp h
    · exact (hn (by rw [show -(2*sylvWalk x+1) = 2*sylvWalk w+1 by linear_combination -2*h]; exact hs)).elim
  have hw' : chi w = chi (w+1) := by
    have hm : (w-x)*(w+x+1) = 0 := by
      unfold sylvWalk at hz
      linear_combination hz
    rcases mul_eq_zero.mp hm with h|h
    · rwa [sub_eq_zero.mp h]
    rw [show w+1 = -x by linear_combination h, show w = -(x+1) by linear_combination h,
      chi,chi,hp.2.1.neg_pow,hp.2.1.neg_pow]
    exact he.symm
  exact fails hw' hp

private theorem coordinates {t : ℕ} (h : q ∣ value (t^3)) :
    ∃ x : ZMod q, sylvWalk (sylvWalk x) = -1 ∧ chi x = chi (x+1) ∧
      -(((t:ZMod q)^3)^2+1) = -(2*sylvWalk x+1)*((t:ZMod q)^3+1)^2 := by
  let y := (t:ZMod q)^3
  have he : y^4+3*y^3+5*y^2+3*y+1 = 0 := by
    rw [← ZMod.natCast_eq_zero_iff] at h
    unfold value at h
    push_cast at h
    exact h
  have hy : y+1 ≠ 0 := by
    intro hy
    rw [eq_neg_of_add_eq_zero_left hy] at he
    norm_num at he
  let x := -y/(y+1)
  have hz : sylvWalk x = -y/(y+1)^2 := by
    unfold sylvWalk x
    field_simp
    ring
  have hh : sylvWalk (sylvWalk x) = -1 := by
    rw [hz,sylvWalk]
    field_simp
    linear_combination he
  refine ⟨x,hh,?_,?_⟩
  · have ht : (t:ZMod q) ≠ 0 := by
      intro ht
      unfold y at he
      simp [ht] at he
    have hc : 3 ∣ q-1 := by
      let z := sylvWalk x
      have hw : z*z+z = -1 := hh
      have hz3 : z^3 = 1 := by linear_combination (z-1)*hw
      have h1 : z ≠ 1 := by
        intro h1
        rw [h1] at hw
        have h3 : (3:ZMod q) = 0 := by linear_combination hw
        have h3' := (ZMod.natCast_eq_zero_iff 3 q).mp (by norm_cast at h3 ⊢)
        have hq : q = 3 := (Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_three).mp h3'
        subst q
        have ht3 := mod_three ((ZMod.natCast_eq_zero_iff t 3).not.mp ht)
        omega
      have h0 : z ≠ 0 := by intro h0; rw [h0] at hw; simp at hw
      exact (orderOf_eq_prime hz3 h1) ▸
        orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one h0)
    have hx : x = (-(t:ZMod q))^3*(x+1) := by
      rw [show (-(t:ZMod q))^3 = -y by unfold y; ring]
      unfold x
      field_simp
      ring
    conv_lhs => rw [hx]
    rw [chi,chi,mul_pow,← pow_mul,Nat.mul_div_cancel' hc,
      ZMod.pow_card_sub_one_eq_one (neg_ne_zero.mpr ht),one_mul]
  · change -(y^2+1) = -(2*sylvWalk x+1)*(y+1)^2
    rw [hz]
    field_simp
    ring

/-- Every prime divisor supports a rejected hit, even without the Jacobi sign. -/
theorem rejected {t : ℕ} (h : q ∣ value (t^3)) : ∃ x : ZMod q, Rejects q 2 x := by
  obtain ⟨w,hh,hw',_⟩ := coordinates h
  refine ⟨w,hh,fun hp => ?_⟩
  exact fails hw' hp

private theorem root {t : ℕ} (h : q ∣ value (t^3))
    (hn : jacobiSym (-(((t^3)^2+1:ℕ):ℤ)) q = -1) :
    (∃ x : ZMod q, sylvWalk (sylvWalk x) = -1) ∧ ¬ Good q := by
  obtain ⟨x,hh,he,hs⟩ := coordinates h
  refine ⟨⟨x,hh⟩,obstruction hh he ?_⟩
  have hns := ZMod.nonsquare_iff_jacobiSym_eq_neg_one.mp hn
  push_cast at hns
  intro hu
  apply hns
  rw [hs]
  exact hu.mul (IsSquare.sq _)

private theorem not_dvd {p t : ℕ} (hp : p.Prime) (hd : p ∣ value (t^3)) : ¬ p ∣ t := by
  intro hv
  let : Fact p.Prime := ⟨hp⟩
  rw [← ZMod.natCast_eq_zero_iff] at hd hv
  simp [value,hv] at hd

/-- A family with a prescribed lower bound on every prime factor. -/
private theorem avoid (B : ℕ) :
    ∃ t : ℕ, 2 ∣ t ∧ ¬3 ∣ t ∧ ∀ q : ℕ, q.Prime → q ∣ value (t^3) → B < q := by
  let S := (range (B+1)).filter fun p => Nat.Prime p ∧ p ≠ 3
  let t := 2 * ∏ p ∈ S, p
  have hc : Nat.Coprime 3 t := by
    apply Nat.Coprime.mul_right (by decide : Nat.Coprime 3 2)
    apply Nat.coprime_prod_right_iff.mpr
    intro p hp
    obtain ⟨-,h,hne⟩ := mem_filter.mp hp
    exact (Nat.coprime_primes Nat.prime_three h).mpr (Ne.symm hne)
  have ht := Nat.prime_three.coprime_iff_not_dvd.mp hc
  refine ⟨t,dvd_mul_right _ _,ht,?_⟩
  intro p hp hd
  by_contra! hle
  have h3 : p ≠ 3 := by
    intro he
    subst p
    have := mod_three ht
    omega
  have hv : p ∣ t :=
    dvd_mul_of_dvd_right (dvd_prod_of_mem id (show p ∈ S by
      exact mem_filter.mpr ⟨mem_range.mpr (by omega),hp,h3⟩)) _
  exact not_dvd hp hd hv

/-- Arbitrarily large prime moduli admit a two-step hit and have no
branch satisfying both character conditions. -/
theorem supply (B : ℕ) :
    ∃ q : ℕ, ∃ _ : Fact q.Prime, B < q ∧
      (∃ x : ZMod q, sylvWalk (sylvWalk x) = -1) ∧ ¬ Good q := by
  obtain ⟨t,h2,h3,hbig⟩ := avoid B
  obtain ⟨p,hp,hd,hn⟩ := jacobiSym.eq_neg_one_at_prime_divisor_of_eq_neg_one (jacobi h2 h3)
  let : Fact p.Prime := ⟨hp⟩
  exact ⟨p,⟨hp⟩,hbig p hp hd,root hd hn⟩


/-- The excluded prime class only uses the two final cubic tests and
the last positive derivative. -/
def Excluded (q : ℕ) : Prop := ∃ _ : Fact q.Prime, ¬ Good q

theorem excluded_hit (hc : CubicInput) {n k p : ℕ} (hn : 4 ≤ n) (hp : Excluded p)
    (hd : p ∣ SylvesterTower.tower (Mullin.prod n+1) (k+2)) :
    (SylvesterTower.tower (Mullin.prod n+1) (k+2)).primeFactors.Nontrivial := by
  obtain ⟨hp,hf⟩ := hp
  exact incompatible_hit hc hn hd (fun h => hf (compatible_good h))

open Mullin AutonomousBranch SylvesterTower

/-- An explicit parameter using every earlier candidate except E₀ = 3. -/
def parameter (N : ℕ) := 2 * ∏ i ∈ range N, (prod (i+1)+1)

theorem no_three (N : ℕ) : ¬3 ∣ parameter N := by
  have hc : Nat.Coprime 3 (parameter N) := by
    apply Nat.Coprime.mul_right (by decide : Nat.Coprime 3 2)
    apply Nat.coprime_prod_right_iff.mpr
    intro i _
    exact Nat.prime_three.coprime_iff_not_dvd.mpr
      (by have := EuclidClasses.euclid_mod_three (n := i+1) (by omega); omega)
  exact Nat.prime_three.coprime_iff_not_dvd.mp hc

theorem fresh_of_dvd {p N : ℕ} (hp : p.Prime) (hd : p ∣ value ((parameter N)^3)) :
    ∀ i ≤ N, ¬p ∣ prod i+1 := by
  intro i hi h
  cases i with
  | zero =>
    rw [prod_zero] at h
    obtain rfl : p = 3 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h
    have := mod_three (no_three N)
    omega
  | succ i =>
    apply not_dvd hp hd
    exact h.trans (dvd_mul_of_dvd_right
      (dvd_prod_of_mem (fun j => prod (j+1)+1) (mem_range.mpr hi)) _)

/-- For each genuine prefix, the auxiliary polynomial gives an excluded
prime that has never even divided a candidate through that prefix. -/
theorem fresh (N : ℕ) :
    ∃ p : ℕ, p.Prime ∧ p ∣ value ((parameter N)^3) ∧ Excluded p ∧
      (∃ x : ZMod p, sylvWalk (sylvWalk x) = -1) ∧
      ∀ i ≤ N, ¬p ∣ prod i+1 := by
  have ht := no_three N
  obtain ⟨p,hp,hd,hn⟩ := jacobiSym.eq_neg_one_at_prime_divisor_of_eq_neg_one
    (jacobi (t := parameter N) (dvd_mul_right _ _) ht)
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨hx,hf⟩ := root hd hn
  refine ⟨p,hp,hd,⟨⟨hp⟩,hf⟩,hx,?_⟩
  exact fresh_of_dvd hp hd

/-- If an excluded prime actually occurs, either one of the two previous
candidates is composite or the candidate has at least two prime factors. -/
theorem occurrence (hc : CubicInput) {p n : ℕ} (hn : 4 ≤ n) (hp : Excluded p)
    (hd : p ∣ prod (n+2)+1) (h₀ : (prod n+1).Prime) (h₁ : (prod (n+1)+1).Prime) :
    (prod (n+2)+1).primeFactors.Nontrivial := by
  have he : prod (n+2)+1 = tower (prod n+1) (0+2) := by
    rw [tower_eq,acc,acc,show acc (prod n) 0 = prod n from rfl,prod_succ (n+1),
      seq_succ,euclid_minFac_self_of_prime h₁,prod_succ n,seq_succ,euclid_minFac_self_of_prime h₀]
  rw [he] at hd ⊢
  exact excluded_hit hc hn hp hd

/-- It would suffice that arbitrarily late auxiliary values share even
one excluded prime with some genuine candidate. -/
theorem floor_of_shared (hc : CubicInput)
    (h : ∀ N : ℕ, ∃ n p i : ℕ, N ≤ n ∧ Excluded p ∧
      p ∣ value ((parameter n)^3) ∧ p ∣ prod i+1) : InfinitelyManyComposite := by
  rw [infinitelyManyComposite_iff_no_perpetual_primality]
  intro N hpp
  obtain ⟨n,p,i,hn,⟨hp,hf⟩,hd,hv⟩ := h (N+6)
  have hprime := hp.out
  have hi : n < i := lt_of_not_ge (fun h => fresh_of_dvd hprime hd i h hv)
  obtain ⟨j,rfl⟩ : ∃ j, i = j+2 := ⟨i-2,by omega⟩
  have hh := occurrence hc (by omega : 4 ≤ j) ⟨hp,hf⟩ hv (hpp j (by omega)) (hpp _ (by omega))
  rw [(hpp (j+2) (by omega)).primeFactors] at hh
  simp at hh

/-- The full multiplicity in W of each prime already selected by stage m
is retained. Only modular exponentiation modulo W is needed for the gcd. -/
def partialSign (N m : ℕ) : ℤ :=
  let t := parameter N
  let W := value (t^3)
  jacobiSym (-(((t^3)^2+1:ℕ):ℤ)) (Nat.gcd W (prod m ^ W))

private theorem selected {p m : ℕ} (hp : p.Prime) (hd : p ∣ prod m) :
    p = 2 ∨ ∃ i < m, p ∣ prod i+1 := by
  induction m with
  | zero =>
    rw [prod_zero] at hd
    exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd)
  | succ m ih =>
    rw [prod_succ] at hd
    rcases hp.dvd_mul.mp hd with h|h
    · rcases ih h with h|⟨i,hi,he⟩
      · exact Or.inl h
      · exact Or.inr ⟨i,by omega,he⟩
    exact Or.inr ⟨m,by omega,h.trans (seq_dvd_succ_prod m)⟩

theorem negative {N m : ℕ} (h : partialSign N m = -1) :
    ∃ p i : ℕ, Excluded p ∧ p ∣ value ((parameter N)^3) ∧ N < i ∧ i < m ∧ p ∣ prod i+1 := by
  unfold partialSign at h
  obtain ⟨p,hp,hd,hn⟩ := jacobiSym.eq_neg_one_at_prime_divisor_of_eq_neg_one h
  let : Fact p.Prime := ⟨hp⟩
  have hw := hd.trans (Nat.gcd_dvd_left _ _)
  have he := hp.dvd_of_dvd_pow (hd.trans (Nat.gcd_dvd_right _ _))
  rcases selected hp he with h2|⟨i,hi,hv⟩
  · subst p
    exact (not_dvd hp hw (dvd_mul_right _ _)).elim
  have hbad := (root hw hn).2
  exact ⟨p,i,⟨⟨hp⟩,hbad⟩,hw,lt_of_not_ge (fun h => fresh_of_dvd hp hw i h hv),hi,hv⟩

/-- A sufficient condition with no factorization of the auxiliary values. -/
theorem floor_of_negative (hc : CubicInput)
    (h : ∀ B : ℕ, ∃ N m : ℕ, B ≤ N ∧ partialSign N m = -1) : InfinitelyManyComposite := by
  apply floor_of_shared hc
  intro B
  obtain ⟨N,m,hN,hs⟩ := h B
  obtain ⟨p,i,hp,hd,_,_,hv⟩ := negative hs
  exact ⟨N,p,i,hN,hp,hd,hv⟩

/-- Mullin implies the stronger assertion of eventual negativity for
every fixed N. -/
theorem eventually_negative (h : MullinConjecture) (N : ℕ) :
    ∃ M : ℕ, ∀ m ≥ M, partialSign N m = -1 := by
  let W := value ((parameter N)^3)
  have hw : W ≠ 0 := by unfold W value; positivity
  have he (p : ℕ) : ∃ k, p.Prime → Mullin.seq k = p := by
    by_cases hp : p.Prime
    · obtain ⟨k,hk⟩ := h p ((MullinGroup.isPrime_iff_natPrime p).mpr hp)
      exact ⟨k,fun _ => hk⟩
    · exact ⟨0,fun h => (hp h).elim⟩
  choose k hk using he
  refine ⟨W.primeFactors.sup k,?_⟩
  intro m hm
  have hpos : prod m ≠ 0 := by have := prod_ge_two m; omega
  have hd : W ∣ prod m ^ W := by
    apply (Nat.dvd_pow_self_iff hw hpos).mpr
    intro p hp
    have hprime := Nat.prime_of_mem_primeFactors hp
    refine Nat.mem_primeFactors.mpr ⟨hprime,?_,hpos⟩
    exact (hk p hprime) ▸ seq_dvd_prod (k p) m ((le_sup (f := k) hp).trans hm)
  change jacobiSym _ (Nat.gcd W (prod m ^ W)) = -1
  rw [Nat.gcd_eq_left hd]
  exact jacobi (t := parameter N) (dvd_mul_right _ _) (no_three N)

/-- The residue prescribed at each prime forces that prime into the
second tower term at every point of the resulting progression. -/
private theorem progression {a : ℕ} (ha : 0 < a) (B m : ℕ) (hm : 0 < m) (k : ℕ) :
    ∃ (L t : ℕ) (S : Finset ℕ), 0 < L ∧ m ∣ L ∧ t ≡ 1 [MOD m] ∧ t.Coprime L ∧
      S.card = k ∧ ∀ p ∈ S, B < p ∧ p ∣ L ∧ Excluded p ∧
        ∀ s : ℕ, s ≡ t [MOD p] → p ∣ SylvesterTower.tower (a*s+1) 2 := by
  induction k with
  | zero =>
    exact ⟨m,1,∅,hm,dvd_refl _,Nat.ModEq.refl _,Nat.coprime_one_left _,rfl,by simp⟩
  | succ k ih =>
    obtain ⟨L,t,S,hL,hM,ht,htL,hk,hS⟩ := ih
    obtain ⟨p,hp,hbig,⟨x,hx⟩,hbad⟩ := supply (B+L+a)
    have hprime := hp.out
    have hc : p.Coprime L :=
      hprime.coprime_iff_not_dvd.mpr fun h => by have := Nat.le_of_dvd hL h; omega
    have hn : (a:ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      intro h
      have := Nat.le_of_dvd ha h
      omega
    have hx0 : x ≠ 0 := by
      intro h
      simp [h,sylvWalk] at hx
    obtain ⟨v,hv,hv'⟩ := Nat.chineseRemainder hc (x/a).val t
    have he : (v:ZMod p) = x/a := by
      rw [(ZMod.natCast_eq_natCast_iff _ _ _).mpr hv,ZMod.natCast_zmod_val]
    have hcop : v.Coprime L := by
      apply Nat.coprime_of_dvd
      intro r hr hr' hd
      exact hr.not_dvd_one ((Nat.dvd_gcd ((hv'.dvd_iff hd).mp hr') hd).trans
        (by rw [htL.gcd_eq_one]))
    have hcop' : p.Coprime v := by
      rw [hprime.coprime_iff_not_dvd,← ZMod.natCast_eq_zero_iff,he]
      exact div_ne_zero hx0 hn
    have hnew : p ∉ S := fun h => (hprime.coprime_iff_not_dvd.mp hc) (hS p h).2.1
    refine ⟨L*p,v,insert p S,Nat.mul_pos hL hprime.pos,dvd_mul_of_dvd_left hM _,
      (hv'.of_dvd hM).trans ht,hcop.mul_right hcop'.symm,
      by rw [card_insert_of_notMem hnew,hk],?_⟩
    intro r hr
    rcases mem_insert.mp hr with rfl|hr
    · refine ⟨by omega,dvd_mul_left _ _,⟨hp,hbad⟩,?_⟩
      intro s hs
      apply hit_dvd
      rw [Nat.cast_mul,(ZMod.natCast_eq_natCast_iff _ _ _).mpr hs,he,
        mul_div_cancel₀ _ hn]
      exact hx
    · obtain ⟨hB,hd,hf,hg⟩ := hS r hr
      exact ⟨hB,dvd_mul_of_dvd_left hd _,hf,fun s hs => hg s (hs.trans (hv'.of_dvd hd))⟩

/-- Arbitrarily many different excluded primes can be forced at the
same depth, keeping the seed multiplier in an arbitrary neighbourhood of 1. -/
theorem simultaneous {a : ℕ} (ha : 0 < a) (B m : ℕ) (hm : 0 < m) (k : ℕ) :
    ∃ (s : ℕ) (S : Finset ℕ), s.Prime ∧ B < s ∧ s ≡ 1 [MOD m] ∧ S.card = k ∧
      ∀ p ∈ S, B < p ∧ p < s ∧ Excluded p ∧ p ∣ SylvesterTower.tower (a*s+1) 2 := by
  obtain ⟨L,t,S,hL,hM,ht,htL,hk,hS⟩ := progression ha B m hm k
  let : NeZero L := ⟨hL.ne'⟩
  obtain ⟨s,hbig,hp,he⟩ := Nat.forall_exists_prime_gt_and_eq_mod
    ((ZMod.isUnit_iff_coprime _ _).mpr htL) (B+L)
  have he' := (ZMod.natCast_eq_natCast_iff _ _ _).mp he
  refine ⟨s,S,hp,by omega,(he'.of_dvd hM).trans ht,hk,?_⟩
  intro p h
  obtain ⟨hB,hd,hf,hg⟩ := hS p h
  exact ⟨hB,(Nat.le_of_dvd hL hd).trans_lt (by omega),hf,hg s (he'.of_dvd hd)⟩


/-- Keep any finite prefix of the greedy orbit from 2. At its end, the
tower of the new seed has k distinct excluded factors at depth two.
The two tower steps are not asserted to be greedy steps. -/
theorem after_prefix (N B k : ℕ) :
    ∃ (s : ℕ) (S : Finset ℕ), s.Prime ∧ B < s ∧ 2 < s ∧
      (∀ i < N, genSeq (2*s) i = Mullin.seq (i+1)) ∧ S.card = k ∧
      ∀ p ∈ S, B < p ∧ p < s ∧ Excluded p ∧
        p ∣ SylvesterTower.tower (genProd (2*s) N+1) 2 := by
  let y := (range N).sup (genSeq 2)
  obtain ⟨s,S,hp,hs,hc,hk,hS⟩ :=
    simultaneous (genProd_pos (by decide : 1 ≤ 2) N) (B+2) y.factorial (Nat.factorial_pos y) k
  have he : ∀ i < N, genSeq (2*s) i = genSeq 2 i :=
    SeedTypes.genSeq_prefix_eq_of_modEq (by decide) (by omega)
      (fun p h h' => Nat.dvd_factorial h.pos h')
      (show 2 ≡ 2*s [MOD y.factorial] by simpa using (hc.mul_left 2).symm)
      (fun i hi => le_sup (f := genSeq 2) (mem_range.mpr hi))
  have hg (j : ℕ) (hj : j ≤ N) : genProd (2*s) j = genProd 2 j*s := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [genProd_succ,genProd_succ,he j hj,ih (by omega),mul_right_comm]
  refine ⟨s,S,hp,by omega,by omega,fun i hi => (he i hi).trans (genSeq_two_eq_seq_succ _),hk,?_⟩
  intro p h
  rw [hg N le_rfl]
  exact ⟨by have := (hS p h).1; omega,(hS p h).2⟩

end IncompatiblePrimes
