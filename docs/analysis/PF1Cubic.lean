import OAI.NumberTheory.CubicGram.Reciprocity
import Mathlib

/-!
Cubic residues at prime power values of X²+X+1.
The join script uses this calculation unchanged in the PF1 environment.
-/

namespace PF1Cubic
open OAI.CubicFirstMoment UniqueFactorizationMonoid

private theorem norm_coords (a b : ℤ) :
    (normNat (ofCoords a b) : ℤ) = a^2-a*b+b^2 := by
  apply Int.cast_injective (α := ℝ)
  rw [Int.cast_natCast,normNat_cast,← algebra_norm_cast,algebra_norm_ofCoords]

private theorem symbol_one {p : Eisenstein} (hp : primary p) : cubicSymbol p 1 = 1 := by
  rw [cubic_reciprocity hp (show primary 1 by simp [primary]),cubicSymbol_one_lower]

private theorem symbol_trivial {p v : Eisenstein} (hp : primary p)
    (hv : primary v) (hd : v ∣ p-1) :
    cubicSymbol p v = 1 := by
  rw [cubic_reciprocity hp hv]
  exact (cubicSymbol_congr_prime_divisors fun _ h => (dvd_of_mem_normalizedFactors h).trans hd).trans
    (symbol_one hv)

private theorem euler_one {p v : Eisenstein} (hp : primaryPrime p)
    (h : cubicSymbolAtPrime p v = 1) : p ∣ v ^ ((normNat p - 1)/3) - 1 := by
  have hu : IsUnit (Ideal.Quotient.mk (modulus p) v) := by
    by_contra hu
    simp [cubicSymbolAtPrime,hu] at h
  obtain ⟨j,hj⟩ := (cubicSymbol_euler_exists_unique hp hu).exists
  have hω := (cubicSymbol_euler_value hp hu j hj).symm.trans h
  have hj0 : (j:ℕ) = 0 := by
    have := omega_primitive.dvd_of_pow_eq_one _ hω
    omega
  rw [hj0,pow_zero,map_one] at hj
  rw [← Ideal.mem_span_singleton]
  change _ ∈ modulus p
  rw [← Ideal.Quotient.eq_zero_iff_mem,map_sub,map_one,hj,sub_self]

private theorem cast_dvd {p : Eisenstein} {a : ℤ} (hp : (normNat p).Prime)
    (hd : p ∣ (a:Eisenstein)) : (normNat p : ℤ) ∣ a := by
  have hd' : p ∣ ofCoords a 0 := by simpa [ofCoords] using hd
  have h : (normNat p : ℤ) ∣ (normNat (ofCoords a 0) : ℤ) := by
    obtain ⟨z,hz⟩ := hd'
    rw [hz,normNat_mul,Nat.cast_mul]
    exact dvd_mul_right _ _
  rw [norm_coords,mul_zero,sub_zero,zero_pow (by decide : 2 ≠ 0),add_zero] at h
  exact (Int.prime_iff_natAbs_prime.mpr (by simpa using hp)).dvd_of_dvd_pow h

/-- For a norm q^b all factors of the primary element above q lie on
one side of the splitting. Its conjugate shares no primes with it. -/
private theorem pure_power {p : Eisenstein} {m q b : ℕ} (hp : primary p)
    (he : p = 1 - (m:Eisenstein)*omegaE) (hq : q.Prime) (hb : 0 < b)
    (hn : normNat p = q^b) (hval : q^b = m^2+m+1) :
    ∃ r : Eisenstein, primaryPrime r ∧ normNat r = q ∧ p = r^b := by
  have hnu : ¬IsUnit p := fun h =>
    (one_lt_pow₀ hq.one_lt hb.ne').ne' (hn.symm.trans (normNat_of_isUnit h))
  obtain ⟨s,hs,hsp⟩ := WfDvdMonoid.exists_irreducible_factor hnu (primary_ne_zero hp)
  let r := primaryNormalize s
  have hr : primaryPrime r := ⟨primaryNormalize_primary (unit_residue_of_dvd_primary hp hsp),
    prime_primaryNormalize hs.prime⟩
  have hd : r ∣ p := (primaryNormalize_associated s).dvd_iff_dvd_left.mp hsp
  let z := 1 - (m:Eisenstein)*omegaE^2
  have hfact : (q:Eisenstein)^b = p*z := by
    rw [← Nat.cast_pow,hval,he]
    unfold z
    push_cast
    linear_combination ((m:Eisenstein) - (m:Eisenstein)^2*(omegaE-1))*omegaE_quadratic
  have hcop : ¬ r ∣ z := by
    intro hz
    have hu : z - omegaE*p = 1-omegaE := by rw [he]; unfold z; ring
    have hv := dvd_sub hz (dvd_mul_of_dvd_right hd omegaE)
    rw [hu] at hv
    apply primaryPrime_not_dvd_three hr
    rw [← omegaE_difference_product]
    exact dvd_mul_of_dvd_left (by simpa using dvd_neg.mpr hv) _
  have hrq : r ∣ (q:Eisenstein) :=
    hr.2.dvd_of_dvd_pow (n := b) (by rw [hfact]; exact dvd_mul_of_dvd_left hd _)
  have hdv : r^b ∣ p := hr.2.pow_dvd_of_dvd_mul_right b hcop
    (by rw [← hfact]; exact pow_dvd_pow_of_dvd hrq b)
  obtain ⟨u,hu⟩ := hdv
  have hnr : normNat (r^b) = normNat r ^ b := map_pow normNatHom _ _
  have hdiv : normNat r ^ b ∣ q^b :=
    ⟨normNat u, by rw [← hn,hu,normNat_mul,hnr]⟩
  have hnrq : normNat r = q := by
    have h := (pow_dvd_pow_iff_dvd hb.ne').mp hdiv
    exact ((Nat.dvd_prime hq).mp h).resolve_left (fun h1 => hr.2.not_isUnit
      (isUnit_of_norm_eq_one (by rw [← normNat_cast,h1,Nat.cast_one])))
  have hunit : normNat u = 1 := by
    rw [hu,normNat_mul,hnr,hnrq] at hn
    exact Nat.eq_of_mul_eq_mul_left (pow_pos hq.pos _) (hn.trans (mul_one _).symm)
  have hrb : primary (r^b) := by
    rw [primary_iff_residue_one,map_pow,(primary_iff_residue_one r).mp hr.1,one_pow]
  have hu1 := primary_unit_eq_one
    (isUnit_of_norm_eq_one (by rw [← normNat_cast,hunit,Nat.cast_one]))
    (primary_of_mul hrb (hu ▸ hp))
  exact ⟨r,hr,hnrq,by rw [hu,hu1,mul_one]⟩

private theorem descend {r v : Eisenstein} (hr : primaryPrime r) {b : ℕ}
    (hb : ¬3 ∣ b) (hs : cubicSymbol (r^b) v = 1) :
    cubicSymbolAtPrime r v = 1 := by
  have hpow (i : ℕ) : cubicSymbol (r^i) v = cubicSymbolAtPrime r v ^ i := by
    induction i with
    | zero => rw [pow_zero,pow_zero,cubicSymbol_one_lower]
    | succ i ih =>
      rw [pow_succ,cubicSymbol_mul_lower (pow_ne_zero _ hr.2.ne_zero) hr.2.ne_zero,
        ih,cubicSymbol_prime hr,pow_succ]
  rw [hpow] at hs
  have hu : IsUnit (Ideal.Quotient.mk (modulus r) v) := by
    by_contra hu
    have h0 : b ≠ 0 := by omega
    simp [cubicSymbolAtPrime,hu,h0] at hs
  have ht := cubicSymbolAtPrime_unit_cube hr hu
  by_contra hn
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hd := orderOf_dvd_of_pow_eq_one hs
  rw [orderOf_eq_prime ht hn] at hd
  exact hb hd

/-- If Φ₃(m) = q^b with 3 ∣ m and 3 ∤ b, every divisor of m prime
to 3 has trivial cubic character modulo q. -/
theorem criterion (m q d b : ℕ) (hm : 3 ∣ m) (hq : q.Prime)
    (hb : 0 < b) (hb3 : ¬3 ∣ b) (he : q^b = m^2 + m + 1) (hd : d ∣ m) (h3 : ¬3 ∣ d) :
    (d : ZMod q)^((q-1)/3) = 1 := by
  let p := ofCoords 1 (-(m:ℤ))
  have hn : normNat p = q^b := by
    have h := norm_coords 1 (-(m:ℤ))
    change (normNat p : ℤ) = _ at h
    apply Int.ofNat_injective
    change (normNat p : ℤ) = ((q^b:ℕ):ℤ)
    rw [h,he]
    push_cast
    ring
  have hsub : p-1 = -(m:Eisenstein) * omegaE := by simp [p,ofCoords,add_sub_cancel_left]
  have hv (r : ℕ) (hr : r ∣ m) : (r:Eisenstein) ∣ p-1 := by
    rw [hsub]
    exact dvd_mul_of_dvd_left (dvd_neg.mpr (map_dvd (Nat.castRingHom Eisenstein) hr)) _
  have hp : primary p := by simpa [primary] using hv 3 hm
  obtain ⟨r,hr,hnr,hpr⟩ := pure_power hp (m := m) (by simp [p,ofCoords,sub_eq_add_neg])
    hq hb hn he
  have hs : cubicSymbolAtPrime r (d:Eisenstein) = 1 := by
    have hmod : d%3 = 1 ∨ d%3 = 2 := by omega
    rcases hmod with h|h
    · have h' : (d:Eisenstein) = 3 * (↑(d/3):Eisenstein) + 1 := by
        exact_mod_cast (show d = 3 * (d/3) + 1 by omega)
      apply descend hr hb3
      rw [← hpr]
      exact symbol_trivial hp (by rw [primary,h',add_sub_cancel_right]; exact dvd_mul_right _ _)
        (hv d hd)
    · rw [← cubicSymbolAtPrime_neg hr]
      have h' : (d:Eisenstein) + 1 = 3 * (↑(d/3+1):Eisenstein) := by
        exact_mod_cast (show d + 1 = 3 * (d/3+1) by omega)
      apply descend hr hb3
      rw [← hpr]
      apply symbol_trivial hp _ (neg_dvd.mpr (hv d hd))
      rw [primary,← neg_add',h']
      exact dvd_neg.mpr (dvd_mul_right _ _)
  have heul := euler_one hr hs
  rw [hnr] at heul
  have hcast : r ∣ (((d:ℤ)^((q-1)/3)-1:ℤ) : Eisenstein) := by push_cast; exact heul
  have hf := cast_dvd (p := r) (by rwa [hnr]) hcast
  rw [hnr] at hf
  have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hf
  push_cast at hz
  exact sub_eq_zero.mp hz

end PF1Cubic

#print axioms PF1Cubic.criterion

/-! Cubic characters at arbitrary norms, retaining multiplicities modulo three. -/
namespace PF1Cubic
open OAI.CubicFirstMoment

private theorem symbol_omega {p : Eisenstein} (hp : primary p) :
    3 ∣ normNat p - 1 ∧ cubicSymbol p omegaE = omega ^ ((normNat p - 1)/3) := by
  apply primary_induction (b := p) ?_ ?_ hp
  · rw [cubicSymbol_one_lower,show normNat 1 = 1 from map_one normNatHom]
    simp
  intro r b hr hb ih
  have he : cubicSymbolAtPrime r omegaE = omega ^ ((normNat r - 1)/3) := by
    let j := (normNat r - 1)/3
    have hω : omega ^ (j%3) = omega ^ j := by
      simpa only [omega_primitive.eq_orderOf.symm] using pow_mod_orderOf omega j
    have hE : omegaE ^ (j%3) = omegaE ^ j := by
      simpa only [omegaE_primitive.eq_orderOf.symm] using pow_mod_orderOf omegaE j
    exact (cubicSymbol_euler_value hr ((residue_omega_primitive hr).isUnit (by decide))
      ⟨j%3,by omega⟩ (congrArg _ hE.symm)).trans hω
  obtain ⟨x,hx⟩ := primaryPrime_norm_sub_one_dvd_three hr
  obtain ⟨⟨y,hy⟩,hs⟩ := ih
  have h1 := normNat_ne_zero hr.2.ne_zero
  have h2 := normNat_ne_zero (primary_ne_zero hb)
  have hn : normNat r * normNat b - 1 = 3*(x+y+3*(x*y)) := by
    rw [show normNat r = 3*x+1 by omega,show normNat b = 3*y+1 by omega]
    exact Nat.sub_eq_of_eq_add (by ring)
  rw [normNat_mul,hn,cubicSymbol_mul_lower hr.2.ne_zero (primary_ne_zero hb),
    cubicSymbol_prime hr,he,hs,hx,hy]
  refine ⟨dvd_mul_right _ _,?_⟩
  rw [Nat.mul_div_cancel_left _ (by decide : 0 < 3),
    Nat.mul_div_cancel_left _ (by decide : 0 < 3),
    Nat.mul_div_cancel_left _ (by decide : 0 < 3),
    pow_add _ (x+y),pow_mul,omega_cube,one_pow,mul_one,pow_add]

private theorem split_norm {r : Eisenstein} (hr : primaryPrime r)
    (hc : ¬r ∣ conjugate r) : (normNat r).Prime := by
  have h2 : 2 ≤ normNat r := by
    have hn := normNat_ne_zero hr.2.ne_zero
    have h1 : normNat r ≠ 1 := fun h => hr.2.not_isUnit
      (isUnit_of_norm_eq_one (by rw [← normNat_cast,h,Nat.cast_one]))
    omega
  have hd (x : ℕ) (hx : r ∣ (x:Eisenstein)) : normNat r ∣ x := by
    have hu : conjugate r ∣ (x:Eisenstein) := by simpa using map_dvd conjugate hx
    obtain ⟨a,ha⟩ := hu
    rw [ha] at hx
    have hb := (hr.2.dvd_mul.mp hx).resolve_left hc
    have hv : (normNat r : Eisenstein) ∣ (x:Eisenstein) := by
      rw [normNat_cast_eq_mul_conjugate,ha,mul_comm r]
      exact mul_dvd_mul_left _ hb
    have hw := map_dvd normNatHom hv
    have hcast (y : ℕ) : normNatHom (y:Eisenstein) = y^2 := by
      apply Nat.cast_injective (R := Eisenstein)
      change (normNat (y:Eisenstein) : Eisenstein) = _
      rw [normNat_cast_eq_mul_conjugate,map_natCast,Nat.cast_pow,sq]
    rw [hcast,hcast] at hw
    exact (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp hw
  refine Nat.prime_def_lt'.mpr ⟨h2,?_⟩
  rintro a ha hlt ⟨b,hb⟩
  have hu : r ∣ (a:Eisenstein)*b := by
    rw [← Nat.cast_mul,← hb,normNat_cast_eq_mul_conjugate]
    exact dvd_mul_right _ _
  rcases hr.2.dvd_mul.mp hu with h|h
  · exact hlt.not_ge (Nat.le_of_dvd (by omega) (hd _ h))
  have hpos : 0 < b := Nat.pos_of_ne_zero (by intro he; rw [he,mul_zero] at hb; omega)
  have := Nat.le_of_dvd hpos (hd _ h)
  nlinarith

private theorem find_factor {p v : Eisenstein} (hp : primary p) (h : cubicSymbol p v ≠ 1) :
    ∃ r : Eisenstein, primaryPrime r ∧ r ∣ p ∧ cubicSymbolAtPrime r v ≠ 1 := by
  revert h
  apply primary_induction (b := p) ?_ ?_ hp
  · exact fun h => (h (cubicSymbol_one_lower v)).elim
  intro r b hr hb ih h
  by_cases he : cubicSymbolAtPrime r v = 1
  · rw [cubicSymbol_mul_lower hr.2.ne_zero (primary_ne_zero hb),cubicSymbol_prime hr,
      he,one_mul] at h
    obtain ⟨s,hs,hd,hn⟩ := ih h
    exact ⟨s,hs,dvd_mul_of_dvd_right hd _,hn⟩
  exact ⟨r,hr,dvd_mul_right _ _,he⟩

/-- If a contributing prime occurs at least three times, peel off
three copies. The global character does not change. -/
private theorem extract {v : Eisenstein} (n : ℕ) (p : Eisenstein)
    (hp : primary p) (hn : normNat p = n)
    (hc : ∀ r : Eisenstein, primaryPrime r → r ∣ p → ¬r ∣ conjugate p)
    (hz : cubicSymbol p v ≠ 0) (h : cubicSymbol p v ≠ 1) :
    ∃ r : Eisenstein, primaryPrime r ∧ (normNat r).Prime ∧ normNat r ∣ n ∧
      ¬3 ∣ n.factorization (normNat r) ∧ cubicSymbolAtPrime r v ≠ 1 ∧
      IsUnit (Ideal.Quotient.mk (modulus r) v) := by
  induction n using Nat.strong_induction_on generalizing p with
  | h n ih =>
    obtain ⟨r,hr,hd,hs⟩ := find_factor hp h
    have hu : IsUnit (Ideal.Quotient.mk (modulus r) v) := by
      by_contra hu
      obtain ⟨a,ha⟩ := hd
      rw [ha,cubicSymbol_mul_lower hr.2.ne_zero
        (primary_ne_zero (primary_of_mul hr.1 (ha ▸ hp))),cubicSymbol_prime hr] at hz
      simp [cubicSymbolAtPrime,hu] at hz
    have hq := split_norm hr (fun he => hc r hr hd (he.trans (map_dvd conjugate hd)))
    have hd' : normNat r ∣ n := hn ▸ (show normNat r ∣ normNat p from map_dvd normNatHom hd)
    by_cases h3 : 3 ∣ n.factorization (normNat r)
    · have hpos : n ≠ 0 := hn ▸ normNat_ne_zero (primary_ne_zero hp)
      have hd3 := (hq.pow_dvd_iff_le_factorization hpos).mpr
        (Nat.le_of_dvd (hq.factorization_pos_of_dvd hpos hd') h3)
      have hr3 : r^3 ∣ p := by
        apply hr.2.pow_dvd_of_dvd_mul_right 3 (hc r hr hd)
        have hw : ((normNat r : Eisenstein)^3) ∣ (n:Eisenstein) := by
          rw [← Nat.cast_pow]
          exact map_dvd (Nat.castRingHom Eisenstein) hd3
        rw [← hn,normNat_cast_eq_mul_conjugate p] at hw
        exact (pow_dvd_pow_of_dvd (show r ∣ (normNat r:Eisenstein) by
          rw [normNat_cast_eq_mul_conjugate]; exact dvd_mul_right _ _) 3).trans hw
      obtain ⟨b,hb⟩ := hr3
      have hb' : primary b := by
        refine primary_of_mul ?_ (hb ▸ hp)
        rw [primary_iff_residue_one,map_pow,(primary_iff_residue_one r).mp hr.1,one_pow]
      have hbn := normNat_ne_zero (primary_ne_zero hb')
      have hnr : normNat (r^3) = normNat r ^ 3 := map_pow normNatHom _ _
      rw [hb,normNat_mul,hnr] at hn
      have hlt : normNat b < n := by
        rw [← hn]
        exact lt_mul_of_one_lt_left (Nat.pos_of_ne_zero hbn) (one_lt_pow₀ hq.one_lt (by decide))
      have hs3 : cubicSymbol (r^3) v = 1 := by
        rw [show r^3 = r*r*r by ring,cubicSymbol_mul_lower
          (mul_ne_zero hr.2.ne_zero hr.2.ne_zero) hr.2.ne_zero,
          cubicSymbol_mul_lower hr.2.ne_zero hr.2.ne_zero,cubicSymbol_prime hr]
        convert cubicSymbolAtPrime_unit_cube hr hu using 1
        ring
      rw [hb,cubicSymbol_mul_lower (pow_ne_zero _ hr.2.ne_zero) (primary_ne_zero hb'),
        hs3,one_mul] at hz h
      have hbp : b ∣ p := hb ▸ (dvd_mul_left b (r^3))
      obtain ⟨s,hs',hsq,hsd,hs3',hsv,hsu⟩ := ih (normNat b) hlt b hb' rfl
        (fun s hs hsb he => hc s hs (hsb.trans hbp) (he.trans (map_dvd conjugate hbp))) hz h
      refine ⟨s,hs',hsq,?_,?_,hsv,hsu⟩
      · rw [← hn]; exact dvd_mul_of_dvd_right hsd _
      rw [← hn,Nat.factorization_mul (pow_ne_zero _ hq.ne_zero) hbn,Nat.factorization_pow,
        Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul]
      omega
    exact ⟨r,hr,hq,hd',h3,hs,hu⟩

private theorem supported {p : Eisenstein} (hp : primary p) {d j : ℕ} (h3 : ¬3 ∣ d)
    (hd : (d:Eisenstein) ∣ (p-1)^j) : cubicSymbol p (d:Eisenstein) = 1 := by
  have aux (v : Eisenstein) (hv : primary v) (hdv : v ∣ (p-1)^j) : cubicSymbol p v = 1 := by
    rw [cubic_reciprocity hp hv]
    apply Eq.trans _ (symbol_one hv)
    apply cubicSymbol_congr_prime_divisors
    intro r hr
    exact (UniqueFactorizationMonoid.prime_of_normalized_factor r hr).dvd_of_dvd_pow
      ((UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hr).trans hdv)
  rcases (by omega : d%3 = 1 ∨ d%3 = 2) with h|h
  · have h' : (d:Eisenstein) = 3 * (↑(d/3):Eisenstein) + 1 := by
      exact_mod_cast (show d = 3 * (d/3) + 1 by omega)
    exact aux _ (by rw [primary,h',add_sub_cancel_right]; exact dvd_mul_right _ _) hd
  rw [← cubicSymbol_neg hp]
  have h' : (d:Eisenstein) + 1 = 3 * (↑(d/3+1):Eisenstein) := by
    exact_mod_cast (show d + 1 = 3 * (d/3+1) by omega)
  apply aux _ _ (neg_dvd.mpr hd)
  rw [primary,← neg_add',h']
  exact dvd_neg.mpr (dvd_mul_right _ _)

/-- Test any 3d supported on the prime divisors of m, with 3 coprime
to d. At least one prime of the norm contributes a nontrivial value. -/
theorem witness (m d j : ℕ) (hm : 3 ∣ m) (hm9 : ¬9 ∣ m) (hd : d ∣ m^j) (h3 : ¬3 ∣ d) :
    ∃ q : ℕ, q.Prime ∧ q ∣ m^2+m+1 ∧ ¬3 ∣ (m^2+m+1).factorization q ∧
      3 ∣ q-1 ∧ ((↑(3*d) : ZMod q)^((q-1)/3)) ≠ 1 := by
  let p := 1 - (m:Eisenstein)*omegaE
  have hn : normNat p = m^2+m+1 := by
    have h := norm_coords 1 (-(m:ℤ))
    rw [show ofCoords 1 (-(m:ℤ)) = p by simp [ofCoords,p,sub_eq_add_neg]] at h
    apply Int.ofNat_injective
    change (normNat p : ℤ) = ((m^2+m+1:ℕ):ℤ)
    rw [h]; push_cast; ring
  have hv : (m:Eisenstein) ∣ p-1 := by
    unfold p
    rw [sub_right_comm,sub_self,zero_sub]
    exact dvd_neg.mpr (dvd_mul_right _ _)
  have hp : primary p := by
    have ht : (↑(3:ℕ):Eisenstein) ∣ (m:Eisenstein) := map_dvd (Nat.castRingHom Eisenstein) hm
    simpa [primary] using ht.trans hv
  have hc (r : Eisenstein) (hr : primaryPrime r) (hrp : r ∣ p) : ¬ r ∣ conjugate p := by
    intro hz
    have hu : conjugate p - omegaE*p = 1-omegaE := by
      simp only [p,map_sub,map_one,map_mul,map_natCast,conjugate_omegaE]; ring
    have ht := dvd_sub hz (dvd_mul_of_dvd_right hrp omegaE)
    rw [hu] at ht
    apply primaryPrime_not_dvd_three hr
    rw [← omegaE_difference_product]
    exact dvd_mul_of_dvd_left (by simpa using dvd_neg.mpr ht) _
  have hs : cubicSymbol p (↑(3*d):Eisenstein) = cubicSymbol p (m:Eisenstein) := by
    obtain ⟨b,hb⟩ := hm
    have hd' : (d:Eisenstein) ∣ (p-1)^j := by
      apply dvd_trans _ (pow_dvd_pow_of_dvd hv j)
      rw [← Nat.cast_pow]; exact map_dvd (Nat.castRingHom Eisenstein) hd
    have hb' : (b:Eisenstein) ∣ (p-1)^1 := by
      rw [pow_one]
      exact dvd_trans (map_dvd (Nat.castRingHom Eisenstein)
        (show b ∣ m by rw [hb]; exact dvd_mul_left _ _)) hv
    rw [hb,Nat.cast_mul,Nat.cast_mul,cubicSymbol_mul_upper hp,cubicSymbol_mul_upper hp,
      supported hp h3 hd',supported hp (by omega : ¬3 ∣ b) hb']
  have he : cubicSymbol p (↑(3*d):Eisenstein) * omega ^ ((normNat p-1)/3) = 1 := by
    rw [hs,← (symbol_omega hp).2,← cubicSymbol_mul_upper hp]
    apply Eq.trans _ (symbol_one hp)
    apply cubicSymbol_congr_prime_divisors
    intro r hr
    apply (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hr).trans
    rw [show (m:Eisenstein)*omegaE - 1 = -p by unfold p; ring]
    exact dvd_neg.mpr dvd_rfl
  have hz : cubicSymbol p (↑(3*d):Eisenstein) ≠ 0 := left_ne_zero_of_mul_eq_one he
  have hx : cubicSymbol p (↑(3*d):Eisenstein) ≠ 1 := by
    intro h
    rw [h,one_mul] at he
    have h9 := omega_primitive.dvd_of_pow_eq_one _ he
    obtain ⟨a,ha⟩ := hm
    rw [hn,ha,Nat.add_sub_cancel,show (3*a)^2 = 9*a^2 by ring] at h9
    omega
  obtain ⟨r,hr,hq,hdiv,hmul,hsym,hu⟩ := extract _ p hp hn hc hz hx
  refine ⟨normNat r,hq,hdiv,hmul,primaryPrime_norm_sub_one_dvd_three hr,?_⟩
  intro h
  apply hsym
  have hv' : (normNat r : ℤ) ∣ (↑(3*d:ℕ) : ℤ)^((normNat r-1)/3)-1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,Int.cast_pow,Int.cast_natCast,
      Int.cast_one,h,sub_self]
  have hr' : r ∣ (↑(3*d):Eisenstein)^((normNat r-1)/3)-1 := by
    have ht := map_dvd (Int.castRingHom Eisenstein) hv'
    simp only [map_sub,map_pow,map_one,map_natCast,
      normNat_cast_eq_mul_conjugate] at ht
    exact (dvd_mul_right _ _).trans ht
  have heul := (Ideal.Quotient.eq (I := modulus r)).mpr (Ideal.mem_span_singleton.mpr hr')
  simpa using cubicSymbol_euler_value hr hu 0 (by simpa using heul)

end PF1Cubic

#print axioms PF1Cubic.witness
