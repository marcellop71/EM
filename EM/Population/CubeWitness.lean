import Mathlib.Data.Nat.Sqrt
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic

/-!
# Small primes detecting failure of cubic residuacity

Choose two Eisenstein integers a+ω and b+dω with ad-b=p. By taking
a=t-s and d=t+s we can keep both norms strictly below p. Varying s
produces many tests, each possible witness covering at most six of them.
The reciprocity input is checked in the OpenAI environment on PF1.
-/

namespace CubeWitness

/-- A prime where p has no inverse that is a cube. -/
def Detects (p r : ℕ) : Prop := ∀ x : ℕ, ¬ Nat.ModEq r (p*x^3) 1

/-- The arithmetic input from the two Eisenstein integers. -/
def Input : Prop :=
  ∀ p a d b : ℕ, ¬3 ∣ p → ¬9 ∣ p^2-1 → 3 ∣ a → 3 ∣ d → p+b = a*d →
    ∃ r : ℕ, r.Prime ∧ (r ∣ a^2+1-a ∨ r ∣ b^2+d^2-b*d) ∧ Detects p r

/-- Bracket a square root by consecutive multiples of L. -/
private theorem bracket (A B L : ℕ) (hA : 0 < A) (hL : 0 < L) :
    ∃ v : ℕ, L ∣ v ∧ v^2*A ≤ B ∧ B < (v+L)^2*A := by
  let w := (B/A).sqrt
  let v := L*(w/L)
  have hv : v ≤ w := Nat.mul_div_le _ _
  have hv' : w < v+L := by
    have := Nat.mod_add_div w L
    have := Nat.mod_lt w hL
    unfold v
    omega
  exact ⟨v,dvd_mul_right _ _,(Nat.le_div_iff_mul_le hA).mp (Nat.le_sqrt'.mp hv),
    (Nat.div_lt_iff_lt_mul hA).mp (Nat.sqrt_lt'.mp hv')⟩

/-- Choose t so that t²-p is slightly more than t²/C². -/
private theorem centre {C L p : ℕ} (hC : 100 ≤ C) (hL : 0 < L)
    (hp : (100*L*C^2)^2 ≤ p) :
    ∃ t : ℕ, L ∣ t ∧ 100*L*C^2 ≤ t ∧
      t^2 + p*C^2 < t^2*C^2 ∧ t^2*C^2 ≤ 2*t^2 + p*C^2 := by
  have hC2 : 1 < C^2 := by nlinarith
  obtain ⟨v,hd,hl,hu⟩ := bracket (C^2-1) (p*C^2) L (by omega) hL
  let t := v+L
  have hc : 0 < C^2 := by positivity
  have he : t^2 + p*C^2 < t^2*C^2 := by
    change p*C^2 < t^2*(C^2-1) at hu
    rw [Nat.mul_sub,Nat.mul_one] at hu
    omega
  have hpt : p < t^2 := lt_of_mul_lt_mul_right (show p*C^2 < t^2*C^2 by omega) (Nat.zero_le _)
  have ht : 100*L*C^2 ≤ t := le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (Nat.zero_le _)
    (hp.trans hpt.le)
  refine ⟨t,dvd_add hd (dvd_refl _),ht,he,?_⟩
  have hdif : t^2 ≤ v^2 + 2*L*t := by unfold t; nlinarith [Nat.zero_le (L^2)]
  have hsmall : 2*L*C^2 ≤ t := by nlinarith only [ht,Nat.zero_le (L*C^2)]
  have hva : v^2 ≤ t^2 := Nat.pow_le_pow_left (Nat.le_add_right v L) _
  rw [Nat.mul_sub,Nat.mul_one] at hl
  have hl' : v^2*C^2 ≤ p*C^2 + v^2 := by omega
  nlinarith only [hl',hva,Nat.mul_le_mul_right (C^2) hdif,Nat.mul_le_mul_right t hsmall]

/-- These inequalities leave room for J different values of s. -/
private theorem band {C L p t J : ℕ} (hC : 100 ≤ C) (hL : 0 < L)
    (ht : 100*L*C^2 ≤ t) (hJ : 100*L*J ≤ C)
    (hl : t^2 + p*C^2 < t^2*C^2) (hu : t^2*C^2 ≤ 2*t^2 + p*C^2) :
    ∃ v : ℕ, L ∣ v ∧ ∀ i < J, let s := v+L*i
      t ≤ 2*C*s ∧ C*s ≤ 2*t ∧
      p+s^2+t/3 ≤ t^2 ∧ t^2 ≤ p+s^2+2*t/3 := by
  have hC2 : 100*C^2 ≤ t := le_trans
    (by nlinarith only [Nat.mul_le_mul_right (C^2) hL] : 100*C^2 ≤ 100*L*C^2) ht
  have ht' : 100 ≤ t := by nlinarith
  have hc : 0 < C^2 := by positivity
  have hgap : p+t < t^2 := by
    apply lt_of_mul_lt_mul_right _ (Nat.zero_le (C^2))
    nlinarith only [hl, Nat.mul_le_mul_right t (show C^2 ≤ t by omega)]
  obtain ⟨v,hd,hv,hv'⟩ := bracket 1 (t^2-p-t/2) L (by decide) hL
  rw [mul_one] at hv hv'
  have hv1 : v^2+p+t/2 ≤ t^2 := by omega
  have hv2 : t^2 < (v+L)^2+p+t/2 := by omega
  have hvu : 2*C*v ≤ 3*t := by
    by_contra! h
    nlinarith only [hu,Nat.mul_le_mul_right (C^2) (show v^2+p ≤ t^2 by omega),
      Nat.pow_le_pow_left h.le 2,show 0 < t^2 by positivity]
  have hvl : t ≤ 2*C*v := by
    have hs : 10*C*L ≤ t := by
      nlinarith only [ht,Nat.mul_le_mul_right L (show 10*C ≤ 100*C^2 by nlinarith)]
    by_contra! h
    have hv3 : 5*C*(v+L) ≤ 3*t := by nlinarith only [h,hs]
    have hC' : 100*t*C^2 ≤ t^2 := by nlinarith only [Nat.mul_le_mul_right t hC2]
    have hu' : t^2 ≤ (v+L)^2+p+t := by omega
    nlinarith only [hl,hC',Nat.pow_le_pow_left hv3 2,Nat.mul_le_mul_right (C^2) hu',
      Nat.zero_le (t^2)]
  refine ⟨v,hd,?_⟩
  intro i hi
  let s := v+L*i
  have hstep : 100*C*(L*i) ≤ t := by
    have hj : 100*L*i ≤ C := le_trans (Nat.mul_le_mul_left _ hi.le) hJ
    nlinarith only [Nat.mul_le_mul_left C hj,hC2,Nat.zero_le (C^2)]
  have hsu : C*s ≤ 2*t := by unfold s; nlinarith only [hstep,hvu,Nat.zero_le t]
  have hsi : v ≤ s := Nat.le_add_right _ _
  have hs : 6*s^2 ≤ 6*v^2+t := by
    have h1 : 100*(L*i) ≤ C := le_trans (Nat.mul_le_mul_left 100
      (Nat.mul_le_mul_left L hi.le)) (by rw [← mul_assoc]; exact hJ)
    have h2 := Nat.mul_le_mul_right s h1
    have h3 : s^2 ≤ v^2 + 2*s*(L*i) := by unfold s; nlinarith [Nat.zero_le ((L*i)^2)]
    nlinarith only [hsu,h2,h3,Nat.zero_le t]
  have hs' : t^2 ≤ p+s^2+2*t/3 := by
    have hsmall : 100*C*L ≤ t := by
      nlinarith only [ht,Nat.mul_le_mul_right L (show 100*C ≤ 100*C^2 by nlinarith)]
    have h1 : 100*L ≤ C := by nlinarith [Nat.mul_le_mul_left (100*L) (show 1 ≤ J by omega)]
    have h2 : C*(v+L) ≤ 2*t := by nlinarith only [hsmall,hvu,Nat.zero_le t]
    have h3 := Nat.mul_le_mul_right (v+L) h1
    have h4 : 10*(v+L)^2 ≤ 10*v^2+t := by nlinarith only [h2,h3,Nat.zero_le (L^2)]
    have h5 := Nat.pow_le_pow_left hsi 2
    omega
  exact ⟨hvl.trans (Nat.mul_le_mul_left _ hsi),hsu,by change p+s^2+t/3 ≤ _; omega,hs'⟩

/-- Both norms save a fixed proportion of p, uniformly over the band. -/
private theorem norms {p t s C : ℕ} (hC : 100 ≤ C) (ht : 100*C ≤ t)
    (hsl : t ≤ 2*C*s) (hsu : C*s ≤ 2*t)
    (hl : p+s^2+t/3 ≤ t^2) (hu : t^2 ≤ p+s^2+2*t/3) :
    ∃ a b : ℕ, let d := t+s
      a+d = 2*t ∧ p+b = a*d ∧
      (0 < a^2+1-a ∧ 4*C*(a^2+1-a)+p < 4*C*p) ∧
      (0 < b^2+d^2-b*d ∧ 4*C*(b^2+d^2-b*d)+p < 4*C*p) := by
  let a := t-s
  let b := t^2-(p+s^2)
  let d := t+s
  have hs : 50*s ≤ t := by nlinarith only [Nat.mul_le_mul_right s hC,hsu]
  have ha : a+s = t := Nat.sub_add_cancel (by omega)
  have had : a+d = 2*t := by unfold d; omega
  have hb : p+s^2+b = t^2 := by unfold b; omega
  have he : p+b = a*d := by unfold d; nlinarith only [hb,congrArg (· * (t+s)) ha]
  have hbt : t ≤ 3*b+2 ∧ 3*b ≤ 2*t := by omega
  have hpt : 98*t^2 ≤ 100*p := by
    nlinarith only [hb,Nat.pow_le_pow_left hs 2,show b ≤ t by omega,
      Nat.mul_le_mul_right t (show 100 ≤ t by omega),Nat.zero_le t]
  have hp : 0 < p := by nlinarith [show 100 ≤ t by omega]
  refine ⟨a,b,had,he,?_,?_⟩
  · have hf : 0 < a^2+1-a := by
      have : a ≤ a^2 := by nlinarith [show 1 ≤ a by omega]
      omega
    refine ⟨hf,lt_of_le_of_lt (Nat.add_le_add_right
      (Nat.mul_le_mul_left _ (show a^2+1-a ≤ a^2 by omega)) _) ?_⟩
    have hda : d = a+2*s := by omega
    rw [hda] at he
    nlinarith only [Nat.mul_le_mul_left a hsl, Nat.mul_le_mul_right t (show 50*a ≥ 49*t by omega),
      Nat.mul_le_mul_left C (show b ≤ t by omega),Nat.mul_le_mul_right t ht,
      congrArg (· * C) he,show p ≤ t^2 by omega,hp]
  · have hdb : t ≤ 3*(d-b) := by omega
    have hx : b*d < b^2+d^2 := by
      have : b*d < d*d := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
      nlinarith only [this,Nat.zero_le (b^2)]
    have hg : b^2+d^2-b*d + b*d = b^2+d^2 := Nat.sub_add_cancel (by omega)
    have h2 := Nat.mul_le_mul (show 8*t ≤ 25*b by omega) hdb
    have h3 : b*(d-b)+b*b = b*d := by rw [← Nat.mul_add,Nat.sub_add_cancel (by omega)]
    have h4 : 40*(b^2+d^2-b*d) ≤ 39*p := by
      nlinarith only [h2,h3,hg,hpt,Nat.pow_le_pow_left (show 50*d ≤ 51*t by omega) 2,
        Nat.zero_le (t^2)]
    refine ⟨Nat.sub_pos_of_lt hx,?_⟩
    nlinarith only [Nat.mul_le_mul_left C h4,Nat.mul_le_mul_right p hC,hp]

theorem Detects.split {p r : ℕ} (h : Detects p r) (hp : p.Prime) (hr : r.Prime)
    (hlt : r < p) : r % 3 = 1 := by
  let : Fact r.Prime := ⟨hr⟩
  have hn : (p : ZMod r) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff, Nat.prime_dvd_prime_iff_eq hr hp]
    exact hlt.ne
  by_contra h3
  obtain ⟨e,k,he⟩ : ∃ e k : ℕ, 1+e*3 = (r-1)*k := by
    by_cases h0 : 3 ∣ r
    · have h' := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hr).mp h0
      exact ⟨1,2,by omega⟩
    exact ⟨r/3,1,by omega⟩
  apply h (p^e)
  rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,Nat.cast_one,
    ← pow_mul,← pow_succ',Nat.add_comm _ 1,he,pow_mul,ZMod.pow_card_sub_one_eq_one hn,one_pow]

open Polynomial Finset

/-- Each r covers at most six distinct residues of d. -/
private noncomputable def test (r p t : ℕ) : Polynomial (ZMod r) :=
  let A := X - C (↑(2*t : ℕ) : ZMod r)
  let B := A*X + C (p : ZMod r)
  (A^2+1+A)*(B^2+X^2+B*X)

private theorem test_ne {p r t : ℕ} [Fact r.Prime] (hp : p.Prime) (hr : r.Prime)
    (hlt : r < p) : test r p t ≠ 0 := by
  have hn : (p : ZMod r) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff, Nat.prime_dvd_prime_iff_eq hr hp]
    exact hlt.ne
  have hne : test r p t ≠ 0 := by
    unfold test
    apply mul_ne_zero
    · intro h
      simpa using congrArg (eval (↑(2*t : ℕ) : ZMod r)) h
    · intro h
      simpa [hn] using congrArg (eval (0 : ZMod r)) h
  exact hne

private theorem test_degree (p r t : ℕ) [Fact r.Prime] : (test r p t).natDegree ≤ 6 := by
  dsimp only [test]
  generalize (↑(2*t : ℕ) : ZMod r) = z
  generalize (p : ZMod r) = w
  compute_degree

private theorem test_zero {p r a b d t : ℕ}
    (had : a+d = 2*t) (he : p+b = a*d)
    (h : r ∣ a^2+1-a ∨ r ∣ b^2+d^2-b*d) :
    (test r p t).eval (d : ZMod r) = 0 := by
  have h1 : (d : ZMod r) - ↑(2*t : ℕ) = -(a:ZMod r) := by
    rw [← had,Nat.cast_add]; ring
  have h2 : -(a:ZMod r)*d+p = -(b:ZMod r) := by
    rw [neg_mul,← Nat.cast_mul,← he,Nat.cast_add]; ring
  unfold test
  simp only [eval_mul,eval_add,eval_sub,eval_X,eval_C,eval_pow,eval_one,h1,h2]
  rcases h with h | h
  · have ha : a ≤ a^2+1 := by nlinarith
    rw [← ZMod.natCast_eq_zero_iff,Nat.cast_sub ha,Nat.cast_add,Nat.cast_pow,Nat.cast_one] at h
    rw [neg_sq,← sub_eq_add_neg,h,zero_mul]
  · have hb : b*d ≤ b^2+d^2 := by
      rcases le_total b d with h' | h'
      · nlinarith [Nat.mul_le_mul_right d h']
      · nlinarith [Nat.mul_le_mul_left b h']
    rw [← ZMod.natCast_eq_zero_iff,Nat.cast_sub hb,Nat.cast_add,Nat.cast_pow,Nat.cast_pow,
      Nat.cast_mul] at h
    rw [neg_sq (b : ZMod r),neg_mul,← sub_eq_add_neg _ ((b : ZMod r)*d),h,mul_zero]

private theorem test_avoids {p r t d : ℕ} (hp : p.Prime) (hr : r.Prime)
    (hlt : r < p) (hz : (test r p t).eval (d : ZMod r) = 0)
    (ht : r ∣ t) : ¬ r ∣ d := by
  let : Fact r.Prime := ⟨hr⟩
  have hn : (p : ZMod r) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff, Nat.prime_dvd_prime_iff_eq hr hp]
    exact hlt.ne
  intro hd
  rw [← ZMod.natCast_eq_zero_iff] at ht hd
  simp [test,ht,hd,hn] at hz

private noncomputable def cover (p t v L J r : ℕ) : Finset ℕ := by
  classical
  exact (range J).filter fun i => (test r p t).eval (↑(t+(v+L*i)) : ZMod r) = 0

private theorem cover_size {p t v L J r : ℕ} (hp : p.Prime) (hr : r.Prime)
    (hlt : r < p) (hj : J ≤ r) (hl : ¬ r ∣ L) : (cover p t v L J r).card ≤ 6 := by
  let : Fact r.Prime := ⟨hr⟩
  let f : ℕ → ZMod r := fun i => ↑(t+(v+L*i))
  have hi : Set.InjOn f ↑(cover p t v L J r) := by
    intro i hi j hj' he
    have hu : i < J := mem_range.mp (mem_filter.mp hi).1
    have hv : j < J := mem_range.mp (mem_filter.mp hj').1
    dsimp only [f] at he
    push_cast at he
    have hz : (L : ZMod r) ≠ 0 := mt (ZMod.natCast_eq_zero_iff _ _).mp hl
    have he' := mul_left_cancel₀ hz (add_left_cancel (add_left_cancel he))
    exact ((ZMod.natCast_eq_natCast_iff _ _ _).mp he').eq_of_lt_of_lt (hu.trans_le hj)
      (hv.trans_le hj)
  have hs : (cover p t v L J r).image f ⊆ (test r p t).roots.toFinset := by
    intro x hx
    obtain ⟨i,hi',rfl⟩ := mem_image.mp hx
    exact Multiset.mem_toFinset.mpr ((mem_roots (test_ne hp hr hlt)).mpr
      (mem_filter.mp hi').2)
  rw [← card_image_of_injOn hi]
  exact (card_le_card hs).trans ((Multiset.toFinset_card_le _).trans
    ((card_roots' _).trans (test_degree _ _ _)))

/-- The factor 6 is the combined degree of the two norm polynomials.
L can absorb small primes at which the progression would wrap around. -/
theorem many (H : Input) {p L J C : ℕ} (hL : 0 < L) (hl : 3 ∣ L)
    (hC : 100 ≤ C) (hJ : 100*L*J ≤ C) (hp : p.Prime)
    (h3 : ¬3 ∣ p) (h9 : ¬9 ∣ p^2-1) (hbig : (100*L*C^2)^2 ≤ p)
    (hsmall : ∀ r : ℕ, r.Prime → r < p → Detects p r → ¬ r ∣ L → J ≤ r) :
    ∃ S : Finset ℕ, J ≤ 6*S.card ∧ ∀ r ∈ S, r.Prime ∧ r < p ∧ r % 3 = 1 ∧
      4*C*r+p < 4*C*p ∧ Detects p r ∧ ¬ r ∣ L := by
  classical
  obtain ⟨t,htL,ht,htl,htu⟩ := centre hC hL hbig
  obtain ⟨v,hvL,hv⟩ := band hC hL ht hJ htl htu
  have ht' : 100*C ≤ t := by
    nlinarith only [ht,Nat.mul_le_mul_right (C^2) hL,show C ≤ C^2 by nlinarith]
  let S := (range p).filter fun r => r.Prime ∧ 4*C*r+p < 4*C*p ∧ Detects p r ∧ ¬ r ∣ L
  have hcover : range J ⊆ S.biUnion (cover p t v L J) := by
    intro i hi
    let s := v+L*i
    have hsL : L ∣ s := dvd_add hvL (dvd_mul_right _ _)
    have hdL := dvd_add htL hsL
    obtain ⟨hsl,hsu,hlow,hup⟩ := hv i (mem_range.mp hi)
    obtain ⟨a,b,had,he,hf,hg⟩ := norms hC ht' hsl hsu hlow hup
    have haL : L ∣ a := (Nat.dvd_add_left hdL).mp
      (had.symm ▸ (dvd_mul_of_dvd_right htL 2) : L ∣ a+(t+s))
    obtain ⟨r,hr,hd,hdc⟩ := H p a (t+s) b h3 h9 (hl.trans haL) (hl.trans hdL) he
    have hbound : 4*C*r+p < 4*C*p := by
      rcases hd with h|h
      · exact lt_of_le_of_lt (Nat.add_le_add_right
          (Nat.mul_le_mul_left _ (Nat.le_of_dvd hf.1 h)) _) hf.2
      · exact lt_of_le_of_lt (Nat.add_le_add_right
          (Nat.mul_le_mul_left _ (Nat.le_of_dvd hg.1 h)) _) hg.2
    have hlt : r < p := lt_of_mul_lt_mul_left
      (show 4*C*r < 4*C*p by omega) (Nat.zero_le _)
    have hz := test_zero had he hd
    have hrl : ¬ r ∣ L := fun h =>
      test_avoids hp hr hlt hz (h.trans htL) (h.trans hdL)
    exact mem_biUnion.mpr ⟨r,mem_filter.mpr ⟨mem_range.mpr hlt,hr,hbound,hdc,hrl⟩,
      mem_filter.mpr ⟨hi,hz⟩⟩
  refine ⟨S,?_,?_⟩
  · calc
      J = (range J).card := (card_range _).symm
      _ ≤ _ := card_le_card hcover
      _ ≤ _ := card_biUnion_le
      _ ≤ ∑ _r ∈ S, 6 := by
        apply sum_le_sum
        intro r hr
        obtain ⟨hr',hrp,_,hd,hl'⟩ := mem_filter.mp hr
        have hlt := mem_range.mp hr'
        exact cover_size hp hrp hlt (hsmall r hrp hlt hd hl') hl'
      _ = 6*S.card := by simp [Nat.mul_comm]
  · intro r hr
    obtain ⟨hr',hrp,hb,hd,hl'⟩ := mem_filter.mp hr
    have hlt := mem_range.mp hr'
    exact ⟨hrp,hlt,hd.split hp hrp hlt,hb,hd,hl'⟩

end CubeWitness
