import EM.Population.GeometricSieve
import EM.Population.GeometricOrders

/-!
# Shared prime factors at consecutive Euclid numbers

For t² < d ≤ 2t² the sum of the binary weights of the shared factors
of E_n^d - 1 and E_(n+1)^d - 1 is at most 48 t³ log₂ E_n.
This is uniform in the stage n. A lower bound for simple factors at
the first base therefore survives deletion of all factors of the second
base at all but O(t) lengths. The PF1 check supplies the lower bound.
-/

open Finset Mullin EuclidClasses QuadraticStep GeometricOrders GeometricSieve
open scoped Classical

namespace GeometricOverlap

variable {n t d : ℕ}

private theorem big (n : ℕ) : 1 < prod n+1 := by have := prod_ge_two n; omega

private theorem next_le (n : ℕ) : prod (n+1)+1 ≤ (prod n+1)^2 := by
  have hh := Nat.le_of_dvd (Nat.succ_pos _) (seq_succ_dvd_euclid n)
  rw [prod_succ]
  nlinarith [Nat.mul_le_mul_left (prod n) hh]

private theorem upper {a : ℕ} (ha : 1 < a) : a ≤ 2^(2*Nat.log 2 a) := by
  have hl := Nat.log_pos (by decide : 1 < 2) ha
  exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) a).le.trans
    (Nat.pow_le_pow_right (by decide) (by omega))

private def monomial (n t : ℕ) (u : Fin (2*t) × Fin (2*t)) :=
  (prod n+1)^u.1.val * (prod (n+1)+1)^u.2.val

private theorem distinct (n t : ℕ) : Function.Injective (monomial n t) := by
  let p := seq (n+1)
  have hp : p.Prime := seq_nat_prime _
  have hn := hp.factorization_pos_of_dvd (Nat.succ_ne_zero _) (seq_succ_dvd_euclid n)
  have hz : (prod (n+1)+1).factorization p = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    intro h
    exact hp.not_dvd_one ((Nat.dvd_add_right (seq_dvd_prod (n+1) (n+1) le_rfl)).mp h)
  rintro ⟨i,j⟩ ⟨i',j'⟩ he
  have hv := congrArg (fun x : ℕ => x.factorization p) he
  simp only [monomial,Nat.factorization_mul (pow_ne_zero _ (Nat.succ_ne_zero _))
    (pow_ne_zero _ (Nat.succ_ne_zero _)),Nat.factorization_pow,Finsupp.add_apply,
    Finsupp.smul_apply,smul_eq_mul,hz,mul_zero,add_zero] at hv
  have hi : i = i' := Fin.ext (Nat.mul_right_cancel hn hv)
  subst i'
  have hj : j = j' := Fin.ext ((pow_right_strictMono₀ (big (n+1))).injective
    (Nat.mul_left_cancel (pow_pos (Nat.succ_pos _) _) he))
  rw [hj]

private def box (n t : ℕ) := univ.image (monomial n t)

private theorem height {x : ℕ} (h : x ∈ box n t) :
    x ≤ 2^(12*t*Nat.log 2 (prod n+1)) := by
  obtain ⟨⟨i,j⟩,_,rfl⟩ := mem_image.mp h
  have ha := upper (big n)
  have hb := (next_le n).trans (Nat.pow_le_pow_left ha 2)
  calc
    _ ≤ (2^(2*Nat.log 2 (prod n+1)))^(2*t) * ((2^(2*Nat.log 2 (prod n+1)))^2)^(2*t) :=
      Nat.mul_le_mul ((Nat.pow_le_pow_left ha _).trans (Nat.pow_le_pow_right (by positivity) i.isLt.le))
        ((Nat.pow_le_pow_left hb _).trans (Nat.pow_le_pow_right (by positivity) j.isLt.le))
    _ = _ := by simp only [← pow_mul,← pow_add]; ring

/-- Upper bound for an arbitrary collection of shared primes, counting a
prime anew at every length at which it occurs. -/
theorem shared_bound (n t : ℕ) (F : ℕ → Finset ℕ)
    (hf : ∀ d ∈ Ioc 0 (2*t^2), ∀ p ∈ F d, Nat.Prime p ∧
      p ∣ (prod n+1)^d-1 ∧ p ∣ (prod (n+1)+1)^d-1) :
    (∑ d ∈ Ioc 0 (2*t^2), ∑ p ∈ F d, Nat.log 2 p) ≤ 48*t^3*Nat.log 2 (prod n+1) := by
  let D := 2*t^2
  let S := box n t
  let P := (Ioc 0 D).biUnion F
  have hp (p : ℕ) (h : p ∈ P) : p.Prime := by
    obtain ⟨d,hd,h⟩ := mem_biUnion.mp h
    exact (hf d hd p h).1
  have hs : 2*D ≤ S.card := by
    rw [show S = univ.image (monomial n t) from rfl,card_image_of_injective _ (distinct n t),
      card_univ,Fintype.card_prod,Fintype.card_fin]
    unfold D
    exact le_of_eq (by ring)
  have hroot (p m : ℕ) {d : ℕ} (hd : 0 < d) (h : p ∣ (prod m+1)^d-1) :
      ((prod m+1 : ℕ) : ZMod p)^d = 1 := by
    rw [← Nat.modEq_iff_dvd' (Nat.one_lt_pow hd.ne' (big m)).le,
      ← ZMod.natCast_eq_natCast_iff,Nat.cast_one,Nat.cast_pow] at h
    exact h.symm
  have hl (d : ℕ) (hd : d ∈ Ioc 0 D) (p : ℕ) (h : p ∈ F d) :
      d ∈ lengths D S p := by
    refine mem_filter.mpr ⟨hd,?_⟩
    intro x hx
    obtain ⟨⟨i,j⟩,_,rfl⟩ := mem_image.mp hx
    have hh := hf d hd p h
    have hn := (mem_Ioc.mp hd).1
    rw [monomial,Nat.cast_mul,mul_pow,Nat.cast_pow,Nat.cast_pow,
      ← pow_mul,Nat.mul_comm _ d,pow_mul,hroot p n hn hh.2.1,one_pow,one_mul,
      ← pow_mul,Nat.mul_comm _ d,pow_mul,hroot p (n+1) hn hh.2.2,one_pow]
  calc
    _ ≤ ∑ d ∈ Ioc 0 D, ∑ p ∈ P, if d ∈ lengths D S p then Nat.log 2 p else 0 := by
      apply sum_le_sum
      intro d hd
      have hut : F d ⊆ P := fun _ h => mem_biUnion.mpr ⟨d,hd,h⟩
      refine le_trans ?_ (sum_le_sum_of_subset hut)
      exact sum_le_sum fun p h => by simp only [hl d hd p h,ite_true,le_refl]
    _ = ∑ p ∈ P, Nat.log 2 p * (lengths D S p).card := by
      rw [sum_comm]
      apply sum_congr rfl
      intro p _
      have hut : lengths D S p ⊆ Ioc 0 D := filter_subset _ _
      rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hut,sum_const,smul_eq_mul,mul_comm]
    _ ≤ 2*D * (12*t*Nat.log 2 (prod n+1)) := sieve hp hs (fun _ hx => height hx)
    _ = _ := by unfold D; ring

/-- Simple factors from the PF1 bound that are lost when also excluding
divisors at the very next stage. -/
def lost (n d : ℕ) := (fresh n d 0 1).filter (fun p => p ∣ (prod (n+1)+1)^d-1)

def kept (n d : ℕ) := (fresh n d 0 1).filter (fun p => ¬ p ∣ (prod (n+1)+1)^d-1)

theorem lost_bound (n t : ℕ) :
    (∑ d ∈ Ioc 0 (2*t^2), ∑ p ∈ lost n d, Nat.log 2 p) ≤
      48*t^3*Nat.log 2 (prod n+1) := by
  apply shared_bound
  intro d _ p h
  obtain ⟨h,hh⟩ := mem_filter.mp h
  have hu := spec h
  exact ⟨hu.1,by simpa using hu.2.1,hh⟩

private theorem loss (hm : (prod n+1)^d ≤ (∏ p ∈ fresh n d 0 1, p)^5)
    (hk : (∏ p ∈ kept n d, p)^10 < (prod n+1)^d) :
    d * Nat.log 2 (prod n+1) ≤ 20 * ∑ p ∈ lost n d, Nat.log 2 p := by
  let A := prod n+1
  let W := ∏ p ∈ lost n d, p
  let V := ∏ p ∈ kept n d, p
  have he : W * V = ∏ p ∈ fresh n d 0 1, p := prod_filter_mul_prod_filter_not _ _ _
  rw [← he] at hm
  have ha : 0 < A^d := pow_pos (Nat.succ_pos _) d
  have hw : A^d ≤ W^10 := by
    apply Nat.le_of_mul_le_mul_right _ ha
    calc
      _ = ((prod n+1)^d)^2 := by rw [sq]
      _ ≤ ((W*V)^5)^2 := Nat.pow_le_pow_left hm _
      _ = W^10 * V^10 := by rw [← pow_mul,mul_pow]
      _ ≤ _ := Nat.mul_le_mul_left _ hk.le
  have hu : W ≤ 2^(2*∑ p ∈ lost n d, Nat.log 2 p) := by
    rw [mul_sum,← prod_pow_eq_pow_sum]
    exact Finset.prod_le_prod fun _ h => upper (spec (mem_filter.mp h).1).1.one_lt
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  calc
    _ = (2^Nat.log 2 (prod n+1))^d := by rw [Nat.mul_comm d,pow_mul]
    _ ≤ A^d := Nat.pow_le_pow_left (Nat.pow_log_le_self _ (Nat.succ_ne_zero _)) _
    _ ≤ (2^(2*∑ p ∈ lost n d, Nat.log 2 p))^10 := hw.trans (Nat.pow_le_pow_left hu _)
    _ = _ := by rw [← pow_mul]; ring

def exceptions (n t : ℕ) := (Ioc (t^2) (2*t^2)).filter fun d =>
  (∏ p ∈ kept n d, p)^10 < (prod n+1)^d

/-- The factor 960 is absolute. Neither the length threshold nor
the constant depends on the stage once the mass hypothesis holds. -/
theorem few_exceptions (ht : 2 ≤ t)
    (hm : ∀ d : ℕ, 5 ≤ d → (prod n+1)^d ≤ (∏ p ∈ fresh n d 0 1, p)^5) :
    (exceptions n t).card ≤ 960*t := by
  let L := Nat.log 2 (prod n+1)
  have hl : 0 < L := Nat.log_pos (by decide) (big n)
  have hs : exceptions n t ⊆ Ioc 0 (2*t^2) := by
    intro d h
    obtain ⟨hd,hD⟩ := mem_Ioc.mp (mem_filter.mp h).1
    exact mem_Ioc.mpr ⟨by omega,hD⟩
  apply Nat.le_of_mul_le_mul_right _ (show 0 < t^2 * L by positivity)
  calc
    _ = ∑ _d ∈ exceptions n t, t^2 * L := by simp
    _ ≤ ∑ d ∈ exceptions n t, 20 * ∑ p ∈ lost n d, Nat.log 2 p := by
      apply sum_le_sum
      intro d h
      obtain ⟨hd,h⟩ := mem_filter.mp h
      have hu := (mem_Ioc.mp hd).1
      exact (Nat.mul_le_mul_right L hu.le).trans (loss (hm d (by nlinarith)) h)
    _ ≤ 20 * (48*t^3*L) := by
      rw [← mul_sum]
      exact Nat.mul_le_mul_left _ ((sum_le_sum_of_subset hs).trans (lost_bound n t))
    _ = _ := by ring

/-- The surviving primes distinguish the normalized geometric sums too. -/
theorem separates {p : ℕ} (h : p ∈ kept n d) :
    p ∣ GeometricCore.core d n ∧ ¬ p^2 ∣ GeometricCore.core d n ∧
    ¬ p ∣ GeometricCore.core d (n+1) := by
  obtain ⟨hr,hh⟩ := mem_filter.mp h
  have hc := simple_core hr
  simp only [zero_add,pow_one,one_mul] at hc
  refine ⟨hc.1,hc.2,fun hp => hh ?_⟩
  rw [← GeometricWindows.series_spec,Nat.add_sub_cancel]
  exact dvd_mul_of_dvd_left (hp.trans (GeometricCore.core_dvd_series _ _)) _

end GeometricOverlap
