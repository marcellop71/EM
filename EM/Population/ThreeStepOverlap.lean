import EM.Population.TwoStepOverlap

/-!
# Common divisors three steps apart

For D dividing both candidates write the first as A*D. The quotient
of the return window minus one by D gives a second bound on the
first intervening multiplier. The cases where one multiplier takes
a whole candidate are handled separately by congruences.
-/

open Mullin EuclidClasses QuadraticStep

namespace ThreeStepOverlap

private structure Data (a A D p s t : ℕ) : Prop where
  factor : a+1 = A*D
  pos : 0 < D
  hp : 2 ≤ p
  hs : 2 ≤ s
  ht : 2 ≤ t
  small : p ≤ A
  odd : Odd p
  oddA : Odd A
  first : s ∣ a*p+1
  second : t ∣ a*p*s+1
  hit : D ∣ p*s*t-1

namespace Data
variable {a A D p s t : ℕ}

private theorem first_eq (h : Data a A D p s t) :
    (p:ZMod s)*A*D = p-1 := by
  have hh := (ZMod.natCast_eq_zero_iff _ _).mpr h.first
  have he := congrArg (Nat.cast : ℕ → ZMod s) h.factor
  push_cast at hh he
  linear_combination hh - (p:ZMod s)*he

private theorem scale (h : Data a A D p s t) :
    a*p+1 ≤ A^2*D ∧ a*p*s+1 ≤ A^2*D*s := by
  have hp := h.hp
  have hs := h.hs
  have hu : a*p+1 ≤ A^2*D := calc
    a*p+1 ≤ (a+1)*p := by nlinarith
    _ ≤ (a+1)*A := Nat.mul_le_mul_left _ h.small
    _ = _ := by rw [h.factor]; ring
  exact ⟨hu,by nlinarith [Nat.mul_le_mul_right s hu]⟩

private theorem target (h : Data a A D p s t) {j : ℕ} (hj : j ≤ 14)
    (hu : D ≤ 16*A^j) : D ≤ 16*A^14 :=
  hu.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (h.hp.trans' (by decide : 1 ≤ 2)
    |>.trans h.small) hj))

/-- The selected s divides p*A + (p-1)*L for the exact return
quotient L. This matters when both intervening steps are composite. -/
private theorem short (h : Data a A D p s t) {L : ℕ} (hL : p*s*t = D*L+1) :
    s ≤ p*A+(p-1)*L := by
  have hp := h.hp
  have hpA := h.small
  apply Nat.le_of_dvd (by nlinarith)
  rw [← ZMod.natCast_eq_zero_iff]
  have hu := congrArg (Nat.cast : ℕ → ZMod s) hL
  push_cast at hu
  rw [ZMod.natCast_self,mul_zero,zero_mul] at hu
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (by omega),Nat.cast_one]
  linear_combination -(p:ZMod s)*A*hu - (L:ZMod s)*h.first_eq

private theorem both_small (h : Data a A D p s t) (hs : s^2 ≤ a*p+1)
    (ht : t^2 ≤ a*p*s+1) : D ≤ 16*A^14 := by
  have hp := h.hp
  have hpA := h.small
  have hD := h.pos
  have hs2 := h.hs
  have ht2 := h.ht
  obtain ⟨L,hL⟩ := h.hit
  have hL' : p*s*t = D*L+1 := by
    have := Nat.mul_pos (Nat.mul_pos (by omega : 0 < p) (by omega : 0 < s)) (by omega : 0 < t)
    omega
  have hl := h.short hL'
  have hu := ht.trans h.scale.2
  have hv := hs.trans h.scale.1
  by_cases hsmall : s ≤ 2*A^2
  · have hd : D ≤ p*s*t := Nat.le_of_dvd (by nlinarith : 0 < p*s*t-1)
      h.hit |>.trans (Nat.sub_le _ _)
    apply h.target (j := 10) (by decide)
    apply Nat.le_of_mul_le_mul_right _ hD
    calc
      D*D ≤ (p*s*t)^2 := by rw [← sq]; exact Nat.pow_le_pow_left hd 2
      _ ≤ (A*s)^2*(A^2*D*s) := by
        rw [mul_pow (p*s)]
        exact Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ hpA) 2) hu
      _ = A^4*D*s^3 := by ring
      _ ≤ A^4*D*(2*A^2)^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hsmall 3)
      _ = 8*A^10*D := by ring
      _ ≤ 16*A^10*D := by gcongr; norm_num
  have hb : s ≤ 2*A*L := by
    have := Nat.mul_le_mul_right L (show p-1 ≤ A by omega)
    nlinarith [Nat.mul_le_mul_right A hpA]
  have hw : D ≤ 2*A^2*t := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < s by omega)
    calc
      D*s ≤ D*(2*A*L) := Nat.mul_le_mul_left _ hb
      _ = 2*A*(D*L) := by ring
      _ ≤ 2*A*(A*s*t) := Nat.mul_le_mul_left _ ((show D*L ≤ p*s*t by omega).trans
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hpA)))
      _ = _ := by ring
  have hx : D ≤ 4*A^6*s := by
    apply Nat.le_of_mul_le_mul_right _ hD
    calc
      D*D ≤ (2*A^2*t)^2 := by rw [← sq]; exact Nat.pow_le_pow_left hw _
      _ ≤ (2*A^2)^2*(A^2*D*s) := by rw [mul_pow]; exact Nat.mul_le_mul_left _ hu
      _ = _ := by ring
  apply Nat.le_of_mul_le_mul_right _ hD
  calc
    D*D ≤ (4*A^6*s)^2 := by rw [← sq]; exact Nat.pow_le_pow_left hx _
    _ ≤ (4*A^6)^2*(A^2*D) := by rw [mul_pow]; exact Nat.mul_le_mul_left _ hv
    _ = _ := by ring

private theorem modular (h : Data a A D p s t) :
    (a:ZMod D) = -1 ∧ (p:ZMod D)*s*t = 1 := by
  have hp := h.hp
  have hs := h.hs
  have ht := h.ht
  have hu := (ZMod.natCast_eq_zero_iff _ _).mpr h.hit
  have ha := congrArg (Nat.cast : ℕ → ZMod D) h.factor
  have hw : 1 ≤ p*s*t := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
  rw [Nat.cast_sub hw,sub_eq_zero] at hu
  push_cast at ha hu
  rw [ZMod.natCast_self,mul_zero] at ha
  exact ⟨eq_neg_iff_add_eq_zero.mpr ha,hu⟩

private theorem last_full (h : Data a A D p s t) (hs : s^2 ≤ a*p+1)
    (ht : t = a*p*s+1) : D ≤ 16*A^14 := by
  have hp := h.hp
  have hpA := h.small
  have hs2 := h.hs
  have hd := h.pos
  have hps : 2 ≤ p*s := by nlinarith
  have hdiv : D ∣ p*s*(p*s-1)+1 := by
    have hu := h.modular.2
    rw [ht,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,h.modular.1,Nat.cast_one] at hu
    rw [← ZMod.natCast_eq_zero_iff,Nat.cast_add,Nat.cast_mul,Nat.cast_sub (by omega)]
    push_cast
    linear_combination -hu
  obtain ⟨V,hV⟩ := hdiv
  have hV' : D*V+p*s = (p*s)^2+1 := by
    rw [← hV]
    nlinarith [congrArg (p*s * ·) (Nat.sub_add_cancel (by omega : 1 ≤ p*s))]
  have hh : D ≤ (p*s)^2 := (Nat.le_of_dvd (by omega : 0 < p*s*(p*s-1)+1) ⟨V,hV⟩).trans
    (by omega)
  have hv : V ≤ A^4 := by
    apply Nat.le_of_mul_le_mul_left _ hd
    calc
      D*V ≤ (p*s)^2 := by omega
      _ ≤ A^2*(A^2*D) := by
        rw [mul_pow]; exact Nat.mul_le_mul (Nat.pow_le_pow_left hpA _) (hs.trans h.scale.1)
      _ = _ := by ring
  have he : (p:ZMod s)*A = ((p-1:ℕ):ZMod s)*V := by
    have hu := congrArg (Nat.cast : ℕ → ZMod s) hV'
    push_cast at hu
    rw [ZMod.natCast_self,mul_zero,add_zero,zero_pow (by decide : 2 ≠ 0),zero_add] at hu
    rw [Nat.cast_sub (by omega),Nat.cast_one]
    linear_combination -(p:ZMod s)*A*hu + (V:ZMod s)*h.first_eq
  have hsmall : s ≤ A^5 := by
    by_contra! hgt
    have hu : p*A < s := lt_of_le_of_lt (by
      calc
        p*A ≤ A^2 := by rw [sq]; exact Nat.mul_le_mul_right _ hpA
        _ ≤ A^5 := Nat.pow_le_pow_right (by omega) (by decide)) hgt
    have hw : (p-1)*V < s := lt_of_le_of_lt (by
      rw [pow_succ']
      exact Nat.mul_le_mul (by omega) hv) hgt
    rw [← Nat.cast_mul,← Nat.cast_mul, ZMod.natCast_eq_natCast_iff] at he
    have ha := he.eq_of_lt_of_lt hu hw
    have heven : Even ((p-1)*V) := (show Even (p-1) by
      obtain ⟨b,hb⟩ := h.odd; exact ⟨b,by omega⟩).mul_right _
    exact Nat.not_even_iff_odd.mpr (h.odd.mul h.oddA) (ha.symm ▸ heven)
  apply h.target (j := 12) (by decide)
  calc
    D ≤ (p*s)^2 := hh
    _ ≤ (A*A^5)^2 := Nat.pow_le_pow_left (Nat.mul_le_mul hpA hsmall) _
    _ = A^12 := by ring
    _ ≤ _ := Nat.le_mul_of_pos_left _ (by decide)

private theorem full_divisor (h : Data a A D p s t) (hs : s = a*p+1) :
    D ∣ p*(p-1)*t+1 := by
  have hp := h.hp
  have hu := h.modular.2
  rw [hs,Nat.cast_add,Nat.cast_mul,h.modular.1,Nat.cast_one] at hu
  rw [← ZMod.natCast_eq_zero_iff,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (by omega)]
  push_cast
  linear_combination -hu

private theorem both_full (h : Data a A D p s t) (hs : s = a*p+1)
    (ht : t = a*p*s+1) : D ≤ 16*A^14 := by
  let B := p*(p-1)
  have hp := h.hp
  have hpA := h.small
  have he : D ∣ B*(B+1)+1 := by
    have hu := (ZMod.natCast_eq_zero_iff _ _).mpr (h.full_divisor hs)
    rw [ht,hs] at hu
    unfold B
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast [Nat.cast_sub (show 1 ≤ p by omega)] at hu ⊢
    rw [h.modular.1] at hu
    linear_combination hu
  have hb : B+1 ≤ A^2 := by
    have hw := Nat.mul_le_mul_left p (show p-1+1 ≤ p by omega)
    unfold B
    nlinarith [Nat.pow_le_pow_left hpA 2]
  apply h.target (j := 4) (by decide)
  calc
    D ≤ B*(B+1)+1 := Nat.le_of_dvd (by omega) he
    _ ≤ (B+1)^2 := by nlinarith
    _ ≤ (A^2)^2 := Nat.pow_le_pow_left hb _
    _ = A^4 := by ring
    _ ≤ _ := Nat.le_mul_of_pos_left _ (by decide)

/-- If s takes the whole first intervening candidate, then t divides
s²-s+1. Reducing the same norm at a smaller representative of s*H
gives a bound independent of D. -/
private theorem norm_cost {s t H p A : ℕ} (hH : 0 < H)
    (hH' : H ≤ A^4) (hp : 2 ≤ p) (hpA : p ≤ A)
    (he : (s:ZMod t)^2-s+1 = 0)
    (hu : (s:ZMod t)*H = p*A-((p:ZMod t)-1)*H) : t ≤ 3*A^10 := by
  let z : ℤ := (p:ℤ)*A - ((p:ℤ)-1)*H
  have hz : (z:ZMod t) = (s:ZMod t)*H := by unfold z; push_cast; exact hu.symm
  have hd : (t:ℤ) ∣ z^2-z*H+H^2 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [hz]
    linear_combination (H:ZMod t)^2*he
  have hpos : 0 < z^2-z*H+H^2 := by
    have hh : 0 < (H:ℤ) := by exact_mod_cast hH
    nlinarith [sq_nonneg (z-H)]
  have hx : (p:ℤ)*A ≤ (A:ℤ)^5 := by
    exact_mod_cast (show p*A ≤ A^5 from (Nat.mul_le_mul_right A hpA).trans
      (by rw [← sq]; exact Nat.pow_le_pow_right (by omega) (by decide)))
  have hy : (p:ℤ)*H ≤ (A:ℤ)^5 := by
    exact_mod_cast (show p*H ≤ A^5 by rw [pow_succ']; exact Nat.mul_le_mul hpA hH')
  have hp' : (2:ℤ) ≤ p := by exact_mod_cast hp
  have h5 : (H:ℤ) ≤ (A:ℤ)^5 := by nlinarith
  have h1 : z ≤ (A:ℤ)^5 := by unfold z; nlinarith
  have h2 : -(A:ℤ)^5 ≤ z := by unfold z; nlinarith
  have hc : (t:ℤ) ≤ 3*(A:ℤ)^10 := by
    apply le_trans (Int.le_of_dvd hpos hd)
    nlinarith only [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2),
      mul_le_mul_of_nonneg_right (neg_le.mp h2) (Nat.cast_nonneg H : (0:ℤ) ≤ H),
      mul_le_mul_of_nonneg_left h5 (show (0:ℤ) ≤ A^5 by positivity),
      mul_le_mul_of_nonneg_right h5 (Nat.cast_nonneg H : (0:ℤ) ≤ H)]
  exact_mod_cast hc

private theorem first_full (h : Data a A D p s t) (hs : s = a*p+1)
    (ht : t^2 ≤ a*p*s+1) : D ≤ 16*A^14 := by
  have hp := h.hp
  have hpA := h.small
  have ht2 := h.ht
  have hd := h.pos
  have ht' : t ≤ A^2*D := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    have hu : s ≤ A^2*D := hs.le.trans h.scale.1
    exact (ht.trans h.scale.2).trans (by rw [sq (A^2*D)]; exact Nat.mul_le_mul_left _ hu)
  obtain ⟨H,hH⟩ := h.full_divisor hs
  have hH0 : 0 < H := by by_contra! h0; rw [show H = 0 by omega,mul_zero] at hH; omega
  have hv : D*H ≤ p^2*t := by
    rw [← hH]
    nlinarith [congrArg (fun x => p*x*t) (Nat.sub_add_cancel (by omega : 1 ≤ p))]
  have hH' : H ≤ A^4 := by
    apply Nat.le_of_mul_le_mul_left _ hd
    exact hv.trans ((Nat.mul_le_mul (Nat.pow_le_pow_left hpA 2) ht').trans (by apply le_of_eq; ring))
  have he : (s:ZMod t)^2-s+1 = 0 := by
    have hu := (ZMod.natCast_eq_zero_iff _ _).mpr h.second
    have hw := congrArg (Nat.cast : ℕ → ZMod t) hs
    push_cast at hu hw
    linear_combination hu + (s:ZMod t)*hw
  have hu : (s:ZMod t)*H = p*A-((p:ZMod t)-1)*H := by
    have hb := congrArg (Nat.cast : ℕ → ZMod t) hH
    rw [Nat.cast_add,Nat.cast_mul (p*(p-1)),ZMod.natCast_self,mul_zero,zero_add,
      Nat.cast_one,Nat.cast_mul] at hb
    have ha := congrArg (Nat.cast : ℕ → ZMod t) h.factor
    have hw := congrArg (Nat.cast : ℕ → ZMod t) hs
    push_cast at ha hw
    linear_combination (H:ZMod t)*hw + (p:ZMod t)*H*ha - (p:ZMod t)*A*hb
  have hsmall := norm_cost hH0 hH' hp hpA he hu
  apply h.target (j := 12) (by decide)
  calc
    D ≤ D*H := Nat.le_mul_of_pos_right _ hH0
    _ ≤ p^2*t := hv
    _ ≤ A^2*(3*A^10) := Nat.mul_le_mul (Nat.pow_le_pow_left hpA _) hsmall
    _ = 3*A^12 := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (by decide)

end Data

private theorem alternative (n : ℕ) :
    seq (n+1) = prod n+1 ∨ seq (n+1)^2 ≤ prod n+1 := by
  by_cases h : seq (n+1) = prod n+1
  · exact Or.inl h
  have he := lt_of_le_of_ne (Nat.le_of_dvd (Nat.succ_pos _) (seq_succ_dvd_euclid n)) h
  right
  rw [seq_succ,sq]
  exact Euclid.minFac_sq_le _ (by have := prod_ge_two n; omega) he

/-- Uniform in the primality pattern of both intervening stages. -/
theorem quotient {i D A : ℕ} (he : prod i+1 = A*D) (hb : D ∣ prod (i+3)+1) :
    D ≤ 16*A^14 := by
  let a := prod i
  let p := seq (i+1)
  let s := seq (i+2)
  let t := seq (i+3)
  have hd : D ∣ prod i+1 := by rw [he]; exact dvd_mul_left _ _
  have hD := Nat.pos_of_dvd_of_pos hd (Nat.succ_pos _)
  have hp := seq_nat_prime (i+1)
  have hs : 2 ≤ s := (seq_nat_prime _).two_le
  have ht : 2 ≤ t := (seq_nat_prime _).two_le
  have hpa : p ≤ A := by
    have hc : p.Coprime D := hp.coprime_iff_not_dvd.mpr fun h =>
      hp.not_dvd_one ((Nat.dvd_add_right (seq_dvd_prod (i+1) (i+3) (by omega))).mp
        (h.trans hb))
    apply Nat.le_of_mul_le_mul_right _ hD
    rw [← he]
    exact Nat.le_of_dvd (Nat.succ_pos _) (hc.mul_dvd_of_dvd_of_dvd (seq_succ_dvd_euclid i) hd)
  have hodd : Odd A := by
    apply Nat.not_even_iff_odd.mp
    intro h
    have ha : 2 ∣ prod i+1 := by rw [he]; exact dvd_mul_of_dvd_left (even_iff_two_dvd.mp h) _
    have := EuclidClasses.two_dvd_prod i
    omega
  have hhit : D ∣ p*s*t-1 := by
    have hw : (prod i+1)*(p*s*t) = prod (i+3)+p*s*t := by
      change (a+1)*(p*s*t) = a*p*s*t+p*s*t
      ring
    have hv := Nat.dvd_sub (dvd_mul_of_dvd_left hd (p*s*t)) hb
    rwa [hw,Nat.add_sub_add_left] at hv
  have h : Data a A D p s t := ⟨he,hD,hp.two_le,hs,ht,hpa,seq_odd (by omega),hodd,
    seq_succ_dvd_euclid (i+1),seq_succ_dvd_euclid (i+2),hhit⟩
  rcases alternative (i+1) with hs'|hs' <;> rcases alternative (i+2) with ht'|ht'
  · exact h.both_full hs' ht'
  · exact h.first_full hs' ht'
  · exact h.last_full hs' ht'
  exact h.both_small hs' ht'

theorem gcd_bound (i : ℕ) :
    (Nat.gcd (prod i+1) (prod (i+3)+1))^15 ≤ 16*(prod i+1)^14 := by
  let D := Nat.gcd (prod i+1) (prod (i+3)+1)
  obtain ⟨A,hA⟩ := (show D ∣ prod i+1 from Nat.gcd_dvd_left _ _)
  have hu := quotient (i := i) (hA.trans (Nat.mul_comm _ _)) (Nat.gcd_dvd_right _ _)
  change D^15 ≤ _
  rw [hA,mul_pow,show D^15 = D^14*D by ring]
  exact (Nat.mul_le_mul_left (D^14) hu).trans (by apply le_of_eq; ring)

end ThreeStepOverlap
