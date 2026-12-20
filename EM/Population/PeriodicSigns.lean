import EM.Population.CriticalSigns
import Mathlib.Dynamics.PeriodicPts.Lemmas

/-!
# Recovering an arbitrary fixed suffix from a deep endpoint

On a cycle of x ↦ x(x+1) modulo m the endpoint determines all the earlier
cycle states. Apply this at the critical moduli, then use the resulting
Jacobi signs to choose square roots backwards in the prime field.
-/

open Mullin AutonomousBranch SylvesterTower BackwardLevels CubicDescent CriticalSigns
open Function

namespace PeriodicSigns

private theorem repeat_cycle {α : Type*} (f : α → α) (x : α) {k i j : ℕ}
    (hij : i < j) (hik : i ≤ k) (h : f^[i] x = f^[j] x) :
    f^[k] x ∈ periodicPts f := by
  have hh : IsPeriodicPt f (j-i) (f^[i] x) := by
    change f^[j-i] (f^[i] x) = _
    rw [← iterate_add_apply,Nat.sub_add_cancel hij.le,h]
  have hu := hh.apply_iterate (k-i)
  rw [← iterate_add_apply,Nat.sub_add_cancel hik] at hu
  exact mk_mem_periodicPts (by omega) hu

def Cyclic (m i : ℕ) : Prop :=
  ∀ a : ℕ, (acc a i : ZMod m) ∈ periodicPts sylvWalk

/-- The two representatives x and m-1-x always have the same image. -/
private def foldRep {m : ℕ} [NeZero m] (x : ZMod m) : ℕ :=
  min x.val (m-1-x.val)

private theorem image_fold {m : ℕ} [NeZero m] (x : ZMod m) :
    sylvWalk (foldRep x : ZMod m) = sylvWalk x := by
  have hx := ZMod.val_lt x
  unfold foldRep
  rcases le_total x.val (m-1-x.val) with h|h
  · rw [min_eq_left h,ZMod.natCast_zmod_val]
  · rw [min_eq_right h,Nat.cast_sub (by omega),Nat.cast_sub (by omega),
      ZMod.natCast_self,ZMod.natCast_zmod_val,Nat.cast_one]
    unfold sylvWalk
    ring

/-- After at most ⌈m/2⌉ steps all orbits lie on cycles, even for
composite m. We count pairs of reflected states before applying f. -/
theorem cyclic_of_le {m k : ℕ} [NeZero m] (hk : m ≤ 2*k) : Cyclic m k := by
  intro a
  rw [cast_acc]
  let x := (a:ZMod m)
  let g (i : Fin (k+1)) : Fin k :=
    ⟨foldRep (sylvWalk^[i.val] x), by
      have := ZMod.val_lt (sylvWalk^[i.val] x)
      unfold foldRep
      omega⟩
  obtain ⟨i,j,hne,he⟩ := Fintype.exists_ne_map_eq_of_card_lt g (by simp)
  have he' : foldRep (sylvWalk^[i.val] x) = foldRep (sylvWalk^[j.val] x) :=
    congrArg Fin.val he
  have hf : sylvWalk^[i.val+1] x = sylvWalk^[j.val+1] x := by
    rw [iterate_succ_apply',iterate_succ_apply',← image_fold (sylvWalk^[i.val] x),
      he',image_fold]
  rcases lt_or_gt_of_ne hne with h|h
  · exact repeat_cycle _ _ (by omega : i.val+1 < j.val+1) (by omega) hf
  · exact repeat_cycle _ _ (by omega : j.val+1 < i.val+1) (by omega) hf.symm

private theorem period {a m i n : ℕ} :
    IsPeriodicPt sylvWalk n (acc a i : ZMod m) ↔ acc a (i+n) ≡ acc a i [MOD m] := by
  rw [← ZMod.natCast_eq_natCast_iff,cast_acc,cast_acc,add_comm i n,iterate_add_apply]
  rfl

theorem Cyclic.mul {m n i : ℕ} (hm : Cyclic m i) (hn : Cyclic n i)
    (hc : m.Coprime n) : Cyclic (m*n) i := by
  intro a
  obtain ⟨r,hr,h₁⟩ := mem_periodicPts.mp (hm a)
  obtain ⟨s,hs,h₂⟩ := mem_periodicPts.mp (hn a)
  apply mk_mem_periodicPts (Nat.mul_pos hr hs)
  rw [period,← Nat.modEq_and_modEq_iff_modEq_mul hc]
  exact ⟨period.mp (h₁.mul_const s),period.mp (h₂.const_mul r)⟩

/-- Reverse d steps on the periodic part. The factorial serves only
as a common multiple of the possible periods. -/
def earlier (m d : ℕ) (x : ZMod m) : ZMod m :=
  sylvWalk^[d * (m.factorial - 1)] x

theorem earlier_eq {m i : ℕ} [NeZero m] (hi : Cyclic m i) (a d : ℕ) :
    earlier m d ((tower (a+1) (i+d) : ZMod m) - 1) = (acc a i : ZMod m) := by
  have h := isPeriodicPt_factorial_card_of_mem_periodicPts
    (hi a)
  rw [ZMod.card,cast_acc] at h
  rw [earlier,tower_eq,Nat.cast_add,Nat.cast_one,add_sub_cancel_right,cast_acc,
    cast_acc,add_comm i d,iterate_add_apply,← iterate_add_apply]
  rw [show d*(m.factorial-1)+d = d*m.factorial by
        rw [← Nat.mul_succ, Nat.succ_eq_add_one,Nat.sub_add_cancel (Nat.factorial_pos m)]]
  exact h.const_mul d

/-- The state modulo C d inferred from a proposed endpoint t. -/
def state (t d : ℕ) : ℕ :=
  (earlier (C d) d ((t:ZMod (C d))-1)).val

def sign (t d : ℕ) : ℤ := jacobiSym (↑(2*state t d+1)) (C d)

theorem sign_eq {a i d t : ℕ} (hi : Cyclic (C d) i)
    (ht : tower (a+1) (i+d) ≡ t [MOD C d]) :
    sign t d = jacobiSym (↑(2*acc a i+1)) (C d) := by
  have : NeZero (C d) := ⟨by obtain ⟨j,hj⟩ := odd_C d; omega⟩
  have he : state t d ≡ acc a i [MOD C d] := by
    rw [state,← (ZMod.natCast_eq_natCast_iff _ _ _).mpr ht,earlier_eq hi,ZMod.val_natCast]
    exact Nat.mod_mod _ _
  apply jacobiSym.mod_left'
  simp only [← Int.natCast_mod]
  exact congrArg Nat.cast ((he.mul_left 2).add_right 1)

theorem suffix (a i d : ℕ) : tower (a+1) (i+d) = tower (acc a i+1) d := by
  induction d with
  | zero => exact tower_eq a i
  | succ d ih => rw [← Nat.add_assoc,tower_succ,ih,← tower_succ]

variable {q : ℕ} [Fact q.Prime]

/-- At a prime 3 mod 4, the signed root is unique even at the branch point. -/
def liftAt (q : ℕ) [Fact q.Prime] (s : ℤ) (z : ZMod q) : ZMod q :=
  ((s:ZMod q)*(4*z+1)^((q+1)/4)-1)/2

theorem lift_eq {x : ZMod q} (hq : q%4 = 3) :
    liftAt q (quadraticChar (ZMod q) (2*x+1)) (sylvWalk x) = x := by
  have hn : ringChar (ZMod q) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
  have ht : (2 : ZMod q) ≠ 0 := by
    intro ht
    have := (ZMod.natCast_eq_zero_iff 2 q).mp (by norm_cast at ht ⊢)
    have := Nat.le_of_dvd (by decide : 0 < 2) this
    omega
  have hp (u : ZMod q) : u^q = u := by
    by_cases h : u = 0
    · rw [h,zero_pow (by omega : q ≠ 0)]
    · calc
        _ = u^(q-1+1) := by rw [Nat.sub_add_cancel (by omega : 1 ≤ q)]
        _ = u := by rw [pow_succ,ZMod.pow_card_sub_one_eq_one h,one_mul]
  rw [liftAt,quadraticChar_eq_pow_of_char_ne_two' hn,ZMod.card,
    show 4*sylvWalk x+1 = (2*x+1)^2 by unfold sylvWalk; ring,← pow_mul,
    ← pow_add,show q/2+2*((q+1)/4) = q by omega,hp,div_eq_iff ht]
  ring

/-- Reconstruct the residue at distance d before a putative endpoint
t with prime divisor q. For a prime endpoint take t=q. -/
def prev (q : ℕ) [Fact q.Prime] (t : ℕ) : ℕ → ZMod q
  | 0 => -1
  | d+1 => liftAt q (sign t (d+1)) (prev q t d)

/-- These conditions concern only the proposed length of the suffix,
the total depth, and the critical values. -/
def Deep (k d : ℕ) : Prop := ∀ j, 0 < j → j ≤ d → Cyclic (C j) (k-j)

/-- The input t can be replaced by any representative at the indicated
critical moduli. No hypothesis on earlier tower terms is needed. -/
theorem recover_suffix {a k b d t : ℕ} (ha : a%4 = 2)
    (ht : tower (a+1) k = q^b) (hd : d ≤ k) (hdeep : Deep k d)
    (hmod : ∀ j, 0 < j → j ≤ d → q^b ≡ t [MOD C j]) :
    prev q t d = (acc a (k-d) : ZMod q) := by
  induction d with
  | zero =>
    rw [prev,Nat.sub_zero]
    have he := prime_power_path (a := acc a k) (k := 0) (acc_mod ha k)
      ((suffix a k 0).symm.trans ht)
    rw [CriticalSigns.Path] at he
    exact he.2.symm
  | succ d ih =>
    let i := k-(d+1)
    have he : i+(d+1) = k := Nat.sub_add_cancel hd
    have h₀ : tower (a+1) (i+(d+1)) = q^b := by rwa [he]
    have hs := prime_power_path (a := acc a i) (k := d+1) (acc_mod ha i)
      ((suffix a i (d+1)).symm.trans h₀)
    rw [CriticalSigns.Path] at hs
    have hh := sign_eq (a := a) (i := i) (d := d+1) (t := t)
      (hdeep (d+1) (by omega) le_rfl)
      (by rw [h₀]; exact hmod _ (by omega) le_rfl)
    rw [prev,ih (by omega) (fun j hj h => hdeep j hj (by omega))
      (fun j hj h => hmod j hj (by omega)),hh,← hs.2.1,show k-d = i+1 by omega,
      show (acc a (i+1) : ZMod q) = sylvWalk (acc a i : ZMod q) by
        rw [cast_acc,cast_acc,iterate_succ_apply']]
    exact lift_eq hs.1


/-- A common depth bound for all signatures of length d. -/
theorem deep_of_le {k d : ℕ} (h : C d + 2*d ≤ 2*k) : Deep k d := by
  have hc : Monotone C := monotone_nat_of_le_succ (by
    intro n
    have hu := odd_C n
    rw [C]
    nlinarith [Nat.zero_le (D n*(D n-C n))])
  intro j hj hjd
  let : NeZero (C j) := ⟨by obtain ⟨b,hb⟩ := odd_C j; omega⟩
  apply cyclic_of_le
  have := hc hjd
  omega

/-- 217 = 7 · 31. The cycles can be treated separately. -/
theorem deep_three {k : ℕ} (hk : 19 ≤ k) : Deep k 3 := by
  intro j hj hj'
  interval_cases j
  · change Cyclic 3 (k-1)
    exact cyclic_of_le (by omega)
  · change Cyclic 13 (k-2)
    exact cyclic_of_le (by omega)
  · change Cyclic (7*31) (k-3)
    exact Cyclic.mul (cyclic_of_le (by omega)) (cyclic_of_le (by omega)) (by decide)

/-- This condition depends on the proposed prime q and the chosen
suffix length only. Every step must actually lift its target. -/
def Test (q : ℕ) [Fact q.Prime] (d : ℕ) : Prop :=
  q%4 = 3 ∧ ∀ j, 0 < j → j ≤ d →
    sylvWalk (prev q q j) = prev q q (j-1) ∧
    quadraticChar (ZMod q) (2*prev q q j+1) = sign q j ∧
    Passes q j (prev q q j)

/-- In an arbitrary tower the test applies even to a prime-power
endpoint whose exponent leaves the critical residues unchanged. -/
theorem test (hc : CubicInput) {a k b d : ℕ} (ha : a%4 = 2)
    (h3 : SingleThree a) (ht : tower (a+1) k = q^b) (hd : d ≤ k) (hdeep : Deep k d)
    (hmod : ∀ j, 0 < j → j ≤ d → q^b ≡ q [MOD C j]) : Test q d := by
  have hb : 0 < b := by
    have hh := BackwardOrbit.two_le_tower (show 2 ≤ a+1 by omega) k
    by_contra! h
    obtain rfl : b = 0 := by omega
    rw [ht,pow_zero] at hh
    omega
  have hu (j : ℕ) (hj : j ≤ d) : prev q q j = (acc a (k-j):ZMod q) :=
    recover_suffix ha ht (by omega) (fun u h₀ h₁ => hdeep u h₀ (by omega))
      (fun u h₀ h₁ => hmod u h₀ (by omega))
  refine ⟨(prime_power_path ha ht).1,?_⟩
  intro j hj hjd
  rw [hu j hjd,hu (j-1) (by omega)]
  have he : tower (a+1) (k-j+j) = q^b := by rwa [Nat.sub_add_cancel (by omega)]
  have hv := (suffix a (k-j) j).symm.trans he
  refine ⟨?_,?_,prime_power_passes hc (h3.acc _) hj Fact.out hb hv.symm⟩
  · rw [cast_acc,cast_acc,show k-(j-1) = k-j+1 by omega,iterate_succ_apply']
  · rw [sign_eq (a := a) (hdeep j hj hjd) (he ▸ hmod j hj hjd : tower (a+1) (k-j+j) ≡ q [MOD C j])]
    obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
    have hh := (prime_power_path (acc_mod ha _) hv).2
    rw [CriticalSigns.Path] at hh
    exact hh.1

theorem test_prime (hc : CubicInput) {a k d : ℕ} (ha : a%4 = 2)
    (h3 : SingleThree a) (ht : tower (a+1) k = q) (hd : d ≤ k) (hdeep : Deep k d) :
    Test q d :=
  test (b := 1) hc ha h3 (ht.trans (pow_one _).symm) hd hdeep
    (by intro j _ _; rw [pow_one])

/-- An excluded prime dividing a deep term forces the actual run to
end by that term, even if an earlier composite changes the trajectory. -/
theorem window (hc : CubicInput) {n k d : ℕ} (hn : 1 ≤ n) (hd : d ≤ k)
    (hdeep : Deep k d) (hv : q ∣ tower (prod n+1) k) (hf : ¬ Test q d) :
    ∃ i ≤ k, ¬ (prod (n+i)+1).Prime := by
  by_contra! hprime
  have he (j : ℕ) (hj : j ≤ k) : prod (n+j) = acc (prod n) j := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [← Nat.add_assoc n j 1,prod_succ,seq_succ,
        euclid_minFac_self_of_prime (hprime j (by omega)),ih (by omega),acc]
  have ht : (tower (prod n+1) k).Prime := by
    rw [tower_eq,← he _ le_rfl]
    exact hprime _ le_rfl
  exact hf (test_prime hc (EuclidClasses.prod_mod_four n) (single_prod hn)
    ((Nat.prime_dvd_prime_iff_eq Fact.out ht).mp hv).symm hd hdeep)

end PeriodicSigns
