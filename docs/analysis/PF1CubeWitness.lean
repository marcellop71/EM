import OAI.NumberTheory.CubicGram.Reciprocity
import Mathlib

/-!
Two small Eisenstein norms force a rational prime where p is not an
invertible cube. The proof uses the primary convention u ≡ 1 modulo 3.
-/

namespace PF1CubeWitness

open OAI.CubicFirstMoment UniqueFactorizationMonoid

private theorem norm_coords (a b : ℤ) :
    (normNat (ofCoords a b) : ℤ) = a^2-a*b+b^2 := by
  apply Int.cast_injective (α := ℝ)
  rw [Int.cast_natCast,normNat_cast,← algebra_norm_cast,algebra_norm_ofCoords]

private theorem norm_nat (a : ℕ) : normNat (a:Eisenstein) = a^2 := by
  have h := norm_coords a 0
  simp [ofCoords] at h
  exact_mod_cast h

private theorem symbol_one {p : Eisenstein} (hp : primary p) : cubicSymbol p 1 = 1 := by
  rw [cubic_reciprocity hp primary_one,cubicSymbol_one_lower]

private theorem omega_prime {p : Eisenstein} (hp : primaryPrime p) :
    cubicSymbolAtPrime p omegaE = omega^((normNat p - 1)/3) := by
  let n := (normNat p - 1)/3
  let j : Fin 3 := ⟨n % 3, Nat.mod_lt _ (by decide)⟩
  have h (z : ℂ) (hz : z^3 = 1) : z^(j:ℕ) = z^n := by
    change z^(n%3) = _
    conv_rhs => rw [← Nat.mod_add_div n 3]
    rw [pow_add,pow_mul,hz,one_pow,mul_one]
  rw [← show omega^(j:ℕ) = omega^((normNat p - 1)/3) from h omega omega_cube]
  apply cubicSymbol_euler_value hp (omegaE_isUnit.map _) j
  apply congrArg
  change omegaE^n = omegaE^(n%3)
  conv_lhs => rw [← Nat.mod_add_div n 3]
  rw [pow_add,pow_mul,omegaE_cube,one_pow,mul_one]

private theorem omega_symbol {z : Eisenstein} (hz : primary z) :
    3 ∣ normNat z - 1 ∧ cubicSymbol z omegaE = omega^((normNat z - 1)/3) := by
  apply primary_induction (b := z) ?_ ?_ hz
  · simp [normNat_one,cubicSymbol_one_lower]
  · intro p b hp hb ih
    obtain ⟨h3,he⟩ := ih
    rw [cubicSymbol_mul_lower hp.2.ne_zero (primary_ne_zero hb),cubicSymbol_prime hp,
      omega_prime hp,he,normNat_mul]
    have hn (a : Eisenstein) (ha : primary a) : 0 < normNat a :=
      Nat.pos_of_ne_zero (normNat_ne_zero (primary_ne_zero ha))
    have hnp := hn p hp.1
    have hnb := hn b hb
    obtain ⟨x,hx⟩ := primaryPrime_norm_sub_one_dvd_three hp
    obtain ⟨y,hy⟩ := h3
    have hval : normNat p * normNat b - 1 = 3 * (x+y+3*(x*y)) := by
      rw [show normNat p = 3*x+1 by omega,show normNat b = 3*y+1 by omega,
        show (3*x+1)*(3*y+1) = 3*(x+y+3*(x*y))+1 by ring,Nat.add_sub_cancel]
    refine ⟨⟨_,hval⟩,?_⟩
    rw [hval,hx,hy,Nat.mul_div_cancel_left _ (by decide : 0 < 3),
      Nat.mul_div_cancel_left _ (by decide : 0 < 3),Nat.mul_div_cancel_left _ (by decide : 0 < 3),
      pow_add,pow_add,pow_mul,omega_cube,one_pow,mul_one]

private theorem rational_factor {z : Eisenstein} (hz : Prime z) {n : ℕ}
    (hn : 0 < n) (hd : z ∣ (n:Eisenstein)) :
    ∃ r : ℕ, r.Prime ∧ r ∣ n ∧ z ∣ (r:Eisenstein) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hne : n ≠ 1 := by
      intro h
      rw [h,Nat.cast_one] at hd
      exact hz.not_dvd_one hd
    let r := n.minFac
    have hr : r.Prime := Nat.minFac_prime hne
    obtain ⟨s,hs⟩ : r ∣ n := Nat.minFac_dvd _
    have hl : s < n := by
      have ht : 2*s ≤ n := (Nat.mul_le_mul_right s hr.two_le).trans hs.ge
      omega
    have hsp : 0 < s := by by_contra! h; rw [show s=0 by omega,mul_zero] at hs; omega
    rw [hs,Nat.cast_mul] at hd
    rcases hz.dvd_or_dvd hd with h|h
    · exact ⟨r,hr,⟨_,hs⟩,h⟩
    obtain ⟨u,hu,hus,huz⟩ := ih s hl hsp h
    exact ⟨u,hu,hus.trans ⟨r,hs.trans (mul_comm _ _)⟩,huz⟩

private theorem trivial_at_small_norm {p : ℕ} {z : Eisenstein} (hz : primary z)
    (h : ∀ r : ℕ, r.Prime → r ∣ normNat z → ∃ x : ℕ, Nat.ModEq r (p*x^3) 1) :
    cubicSymbol z (p:Eisenstein) = 1 := by
  revert h
  apply primary_induction (b := z) ?_ ?_ hz
  · exact fun _ => cubicSymbol_one_lower _
  · intro v b hv hb ih h
    rw [normNat_mul] at h
    rw [cubicSymbol_mul_lower hv.2.ne_zero (primary_ne_zero hb),ih
      (fun r hr hd => h r hr (dvd_mul_of_dvd_right hd _)),mul_one,cubicSymbol_prime hv]
    have hdiv : v ∣ (normNat v:Eisenstein) := by
      rw [normNat_cast_eq_mul_conjugate]
      exact dvd_mul_right _ _
    obtain ⟨r,hr,hrv,hvr⟩ := rational_factor hv.2
      (Nat.pos_of_ne_zero (normNat_ne_zero hv.2.ne_zero)) hdiv
    obtain ⟨x,hx⟩ := h r hr (dvd_mul_of_dvd_left hrv _)
    have he : v ∣ (p:Eisenstein)*(x:Eisenstein)^3-1 := by
      have ht := Nat.modEq_iff_dvd.mp hx.symm
      have hu := map_dvd (Int.castRingHom Eisenstein) ht
      apply hvr.trans
      push_cast at hu
      simpa only [map_natCast,map_mul,map_pow,map_one,map_sub] using hu
    have ht : cubicSymbolAtPrime v (p * (x:Eisenstein)^3) = 1 := by
      refine (cubicSymbolAtPrime_congr ?_).trans (cubicSymbolAtPrime_one hv)
      rw [← sub_eq_zero,← map_sub,Ideal.Quotient.eq_zero_iff_mem,modulus,Ideal.mem_span_singleton]
      exact he
    rw [cubicSymbolAtPrime_mul hv,pow_succ,sq,cubicSymbolAtPrime_mul hv,
      cubicSymbolAtPrime_mul hv,← sq,← pow_succ] at ht
    have hu : IsUnit (Ideal.Quotient.mk (modulus v) (x:Eisenstein)) := by
      by_contra hu
      have hz : cubicSymbolAtPrime v x = 0 := by simp only [cubicSymbolAtPrime,ite_eq_right hu]
      simp [hz] at ht
    rwa [cubicSymbolAtPrime_unit_cube hv hu,mul_one] at ht

private theorem sign_primary {p : ℕ} (h : ¬3 ∣ p) :
    primary (p:Eisenstein) ∨ primary (-(p:Eisenstein)) := by
  rcases (by omega : p%3 = 1 ∨ p%3 = 2) with he|he
  · have h' : (p:Eisenstein) = 3 * (↑(p/3):Eisenstein) + 1 := by
      exact_mod_cast (show p = 3 * (p/3) + 1 by omega)
    left
    rw [primary,h',add_sub_cancel_right]
    exact dvd_mul_right _ _
  · have h' : (p:Eisenstein) + 1 = 3 * (↑(p/3+1):Eisenstein) := by
      exact_mod_cast (show p + 1 = 3 * (p/3+1) by omega)
    right
    rw [primary,← neg_add',h']
    exact dvd_neg.mpr (dvd_mul_right _ _)

private theorem norm_neg (z : Eisenstein) : normNat (-z) = normNat z := by
  rw [← neg_one_mul,normNat_mul,normNat_of_isUnit (isUnit_one.neg),one_mul]

private theorem reciprocity_small {p : ℕ} {u z : Eisenstein} (hu : primary u)
    (hu' : u = p ∨ u = -(p:Eisenstein)) (hz : primary z ∨ primary (-z))
    (h : ∀ r : ℕ, r.Prime → r ∣ normNat z → ∃ x : ℕ, Nat.ModEq r (p*x^3) 1) :
    cubicSymbol u z = 1 := by
  have aux {w : Eisenstein} (hw : primary w) (hn : normNat w = normNat z) :
      cubicSymbol u w = 1 := by
    have ht := trivial_at_small_norm (p := p) hw (by rwa [hn])
    rw [cubic_reciprocity hu hw]
    rcases hu' with he|he
    · rwa [he]
    rwa [he,cubicSymbol_neg hw]
  rcases hz with h1|h1
  · exact aux h1 rfl
  rw [← cubicSymbol_neg hu]
  exact aux h1 (norm_neg _)

/-- If all prime divisors of both norms were good, the character at ±p
would be trivial on ω. The hypothesis on p² modulo 9 forbids this. -/
theorem witness (p a d b : ℕ) (h3 : ¬3 ∣ p) (h9 : ¬9 ∣ p^2-1)
    (ha : 3 ∣ a) (hd : 3 ∣ d) (he : p+b = a*d) :
    ∃ r : ℕ, r.Prime ∧ (r ∣ a^2+1-a ∨ r ∣ b^2+d^2-b*d) ∧
      ∀ x : ℕ, ¬ Nat.ModEq r (p*x^3) 1 := by
  by_contra! h
  obtain ⟨u,hu,hu'⟩ : ∃ u : Eisenstein, primary u ∧ (u = p ∨ u = -(p:Eisenstein)) := by
    rcases sign_primary h3 with ht|ht
    · exact ⟨_,ht,Or.inl rfl⟩
    exact ⟨_,ht,Or.inr rfl⟩
  have hnorm : normNat u = p^2 := by
    rcases hu' with hu'|hu'
    · rw [hu',norm_nat]
    rw [hu',norm_neg _,norm_nat]
  let α := ofCoords a 1
  let β := ofCoords b d
  let γ := omegaE^2 * α
  have heα : α = (a:Eisenstein)+omegaE := by simp [α,ofCoords]
  have heβ : β = (d:Eisenstein)*α - p := by
    have hh : (p:Eisenstein) + b = (a:Eisenstein)*d := by exact_mod_cast he
    rw [heα,show β = b + (d:Eisenstein)*omegaE by simp [β,ofCoords]]
    linear_combination hh
  have hg : primary γ := by
    have h : (3:Eisenstein) ∣ a := by simpa using map_dvd (Nat.castRingHom Eisenstein) ha
    rw [primary,show γ-1 = omegaE^2 * a by
      unfold γ; rw [heα]; linear_combination omegaE_cube]
    exact dvd_mul_of_dvd_right h _
  have hb : primary β ∨ primary (-β) := by
    have h : (3:Eisenstein) ∣ d := by simpa using map_dvd (Nat.castRingHom Eisenstein) hd
    rw [heβ,primary,primary]
    rcases sign_primary h3 with hp|hp
    · right
      rw [show -(↑d*α-↑p)-1 = (↑p-1) - ↑d*α by ring]
      exact dvd_sub hp (dvd_mul_of_dvd_left h _)
    · left
      rw [show ↑d*α-↑p-1 = -↑p-1+↑d*α by ring]
      exact dvd_add hp (dvd_mul_of_dvd_left h _)
  have hnα : normNat γ = a^2+1-a := by
    have h1 := norm_coords a 1
    change (normNat α : ℤ) = _ at h1
    have hn : (normNat α : ℤ) + a = ((a^2+1 : ℕ):ℤ) := by push_cast; linear_combination h1
    have h2 : normNat α + a = a^2+1 := by exact_mod_cast hn
    unfold γ
    rw [normNat_mul,normNat_of_isUnit (omegaE_isUnit.pow 2),one_mul]
    omega
  have hnβ : normNat β = b^2+d^2-b*d := by
    have h1 := norm_coords b d
    change (normNat β : ℤ) = _ at h1
    have hn : (normNat β : ℤ) + b*d = ((b^2+d^2 : ℕ):ℤ) := by push_cast; linear_combination h1
    have h2 : normNat β + b*d = b^2+d^2 := by exact_mod_cast hn
    omega
  have hγ := reciprocity_small hu hu' (Or.inl hg) (fun r hr hdv =>
    h r hr (Or.inl (hnα ▸ hdv)))
  have hβ := reciprocity_small hu hu' hb (fun r hr hdv =>
    h r hr (Or.inr (hnβ ▸ hdv)))
  have hc : cubicSymbol u β = cubicSymbol u (d*α) := by
    apply cubicSymbol_congr
    rw [← sub_eq_zero,← map_sub,Ideal.Quotient.eq_zero_iff_mem,modulus,Ideal.mem_span_singleton,
      heβ,sub_right_comm,sub_self,zero_sub]
    rcases hu' with hu'|hu' <;> simp [hu']
  have hucon : conjugate u = u := by rcases hu' with e|e <;> simp [e]
  have hid : cubicSymbol u d ^ 2 = cubicSymbol u d := by
    rw [cubicSymbol_sq_eq_star hu,← cubicSymbol_conjugate hu,hucon,map_natCast]
  rw [hc,cubicSymbol_mul_upper hu] at hβ
  have hunit : cubicSymbol u d = 1 := by
    apply (mul_left_cancel₀ (left_ne_zero_of_mul (hβ.trans_ne one_ne_zero)))
    rw [mul_one,← sq,hid]
  rw [hunit,one_mul] at hβ
  have hω : cubicSymbol u omegaE = 1 := by
    have hmul := cubicSymbol_mul_upper hu omegaE γ
    have heq : omegaE*γ = α := by
      unfold γ
      rw [← mul_assoc,← pow_succ',omegaE_cube,one_mul]
    rwa [heq,hβ,hγ,mul_one,eq_comm] at hmul
  obtain ⟨hdiv,hsym⟩ := omega_symbol hu
  rw [hnorm] at hdiv hsym
  have := omega_primitive.dvd_of_pow_eq_one _ (hsym.symm.trans hω)
  omega

end PF1CubeWitness

#print axioms PF1CubeWitness.witness
