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
