import EM.Population.GeometricSieve

/-!
# An unconditional upper bound on the mean over geometric lengths

Use the seed 2 and one Euclid number from each of k adjacent pairs.
Each of the 2^k choices gives a different box of products. Earlier
bases admit larger exponent ranges at the same height. Counting
collisions for each box bounds the sum over lengths by D times
a factor smaller than every fixed positive power of D.
-/

open Finset Mullin GeometricProducts GeometricDivisors GeometricSieve
open scoped Classical

namespace GeometricMean

def weighted (D : ℕ) (s : ℕ → ℕ) :=
  ∑ d ∈ Ioc 0 D, ∑ p ∈ remaining d (s d), Nat.log 2 p

variable {k L D : ℕ}

def slot (σ : Fin k → Fin 2) : Fin (k+1) → ℕ :=
  Fin.cases 0 fun i => 2*i.val + (σ i).val + 1

theorem slot_mono (σ : Fin k → Fin 2) : StrictMono (slot σ) := by
  intro i j h
  change i.val < j.val at h
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp only [slot,Fin.cases_zero,Fin.cases_succ,Fin.val_zero,Fin.val_succ] at * <;> omega

/-- Slot zero is the seed. The two possible bases at slot i+1
are E_(2i) and E_(2i+1). -/
theorem slot_bound (σ : Fin k → Fin 2) (i : Fin (k+1)) :
    base (slot σ i) ≤ 2^(4^i.val) := by
  cases i using Fin.cases with
  | zero => simp [slot,base]
  | succ i =>
    simp only [slot,Fin.cases_succ,base,Fin.val_succ]
    apply (CompositeFloor.prod_add_one_le_three_pow _).trans
    calc
      _ ≤ ((2:ℕ)^2)^(2^(2*i.val + (σ i).val)) := Nat.pow_le_pow_left (by decide) _
      _ ≤ _ := by
        rw [← pow_mul,← pow_succ',show 4 = (2:ℕ)^2 by decide,← pow_mul]
        exact Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) (by omega))

def width (k L : ℕ) (i : Fin (k+1)) := 4^(k-i.val)*L

def sample (L : ℕ) (σ : Fin k → Fin 2) :=
  univ.image fun w : (i : Fin (k+1)) → Fin (width k L i) =>
    product (slot σ) (fun i => (w i).val)

private theorem volume (k L : ℕ) :
    (∏ i : Fin (k+1), width k L i) = 2^(k*(k+1)) * L^(k+1) := by
  induction k with
  | zero => simp [width]
  | succ k ih =>
    rw [Fin.prod_univ_succ]
    have he (i : Fin (k+1)) : width (k+1) L i.succ = width k L i := by simp [width]
    simp_rw [he,ih]
    simp only [width,Fin.val_zero,Nat.sub_zero]
    rw [show 4 = (2:ℕ)^2 by decide,← pow_mul,
      show (k+1)*(k+1+1) = 2*(k+1) + k*(k+1) by ring,pow_add,pow_succ L (k+1)]
    ring

theorem sample_card (σ : Fin k → Fin 2) (L : ℕ) :
    (sample L σ).card = 2^(k*(k+1)) * L^(k+1) := by
  unfold sample
  rw [card_image_of_injective,card_univ,Fintype.card_pi]
  · simpa only [Fintype.card_fin] using volume k L
  intro u v he
  have hh := independent (slot_mono σ) he
  exact funext fun i => Fin.ext (congrFun hh i)

theorem sample_height (σ : Fin k → Fin 2) {x : ℕ} (hx : x ∈ sample L σ) :
    x ≤ 2^(4^k * L * (k+1)) := by
  obtain ⟨w,_,rfl⟩ := mem_image.mp hx
  calc
    _ ≤ ∏ _i : Fin (k+1), 2^(4^k * L) := by
      apply Finset.prod_le_prod
      intro i _
      apply (Nat.pow_le_pow_left (slot_bound σ i) _).trans
      rw [← pow_mul]
      apply Nat.pow_le_pow_right (by decide)
      apply (Nat.mul_le_mul_left (4^i.val) (w i).isLt.le).trans
      rw [width,← mul_assoc,← pow_add,Nat.add_sub_of_le (Nat.le_of_lt_succ i.isLt)]
    _ = _ := by simp [← pow_mul]

private theorem choose_slots {d p t : ℕ} (hp : p.Prime) (hd : 0 < d)
    (ht : 2*k ≤ t+2) (hr : p ∈ remaining d t) :
    ∃ σ : Fin k → Fin 2, ∀ i, (base (slot σ i) : ZMod p)^d = 1 := by
  have hh := ((mem_remaining hd).mp hr).2
  have hs (i : Fin k) : ∃ j : Fin 2, (base (2*i.val+j.val+1) : ZMod p)^d = 1 := by
    have hu := (hh (2*i.val) (by omega)).trans (Nat.gcd_dvd_right _ _)
    rcases hp.dvd_mul.mp hu with h|h
    · exact ⟨0,root_of_core h⟩
    exact ⟨1,root_of_core h⟩
  choose σ hσ using hs
  refine ⟨σ,?_⟩
  intro i
  cases i using Fin.cases with
  | zero =>
    have h := (hh 0 (Nat.zero_le _)).trans (Nat.gcd_dvd_left _ _)
    have h2 := Nat.one_lt_pow hd.ne' (show 1 < (2:ℕ) by decide)
    rw [← Nat.modEq_iff_dvd' h2.le,← ZMod.natCast_eq_natCast_iff,Nat.cast_one,Nat.cast_pow] at h
    exact h.symm
  | succ i => exact hσ i

/-- Every surviving prime-length incidence belongs to the order test
for one of the boxes. The chosen box may depend on both p and d. -/
theorem covered {p d t : ℕ} (hd : d ∈ Ioc 0 D)
    (ht : 2*k ≤ t+2) (hr : p ∈ remaining d t) (L : ℕ) :
    ∃ σ : Fin k → Fin 2, d ∈ lengths D (sample L σ) p := by
  have hpos := (mem_Ioc.mp hd).1
  obtain ⟨σ,hσ⟩ := choose_slots ((mem_remaining hpos).mp hr).1 hpos ht hr
  refine ⟨σ,mem_filter.mpr ⟨hd,?_⟩⟩
  intro x hx
  obtain ⟨w,_,rfl⟩ := mem_image.mp hx
  rw [product,Nat.cast_prod,← prod_pow]
  apply prod_eq_one
  intro i _
  rw [Nat.cast_pow,← pow_mul,mul_comm,pow_mul,hσ,one_pow]

theorem cost_le_weighted (D : ℕ) (s : ℕ → ℕ) : cost D s ≤ weighted D s := by
  apply sum_le_sum
  intro d hd
  calc
    _ = ∑ _p ∈ remaining d (s d), 1 := by simp
    _ ≤ _ := sum_le_sum fun p hp =>
      Nat.log_pos (by decide) (((mem_remaining (mem_Ioc.mp hd).1).mp hp).1.two_le)

/-- The weighted sum is bounded simultaneously for all choices of
prefixes containing the first k disjoint pairs. -/
theorem weighted_bound {s : ℕ → ℕ} (ht : ∀ d ∈ Ioc 0 D, 2*k ≤ s d + 2)
    (hb : 2*D ≤ 2^(k*(k+1)) * L^(k+1)) :
    weighted D s ≤ 2^k * (2*D * (4^k * L * (k+1))) := by
  let P := (Ioc 0 D).biUnion fun d => remaining d (s d)
  have hp (p : ℕ) (h : p ∈ P) : p.Prime := by
    obtain ⟨d,hd,hr⟩ := mem_biUnion.mp h
    exact ((mem_remaining (mem_Ioc.mp hd).1).mp hr).1
  let f (d p : ℕ) (σ : Fin k → Fin 2) :=
    if d ∈ lengths D (sample L σ) p then Nat.log 2 p else 0
  calc
    _ ≤ ∑ d ∈ Ioc 0 D, ∑ p ∈ P, ∑ σ, f d p σ := by
      apply sum_le_sum
      intro d hd
      have hs : remaining d (s d) ⊆ P := fun _ h => mem_biUnion.mpr ⟨d,hd,h⟩
      refine le_trans ?_ (sum_le_sum_of_subset hs)
      apply sum_le_sum
      intro p hr
      obtain ⟨σ,hσ⟩ := covered hd (ht d hd) hr L
      exact le_trans (by simp [f,hσ] : Nat.log 2 p ≤ f d p σ)
        (single_le_sum (f := f d p) (fun _ _ => Nat.zero_le _) (mem_univ σ))
    _ = ∑ σ : Fin k → Fin 2, ∑ p ∈ P, Nat.log 2 p * (lengths D (sample L σ) p).card := by
      rw [sum_comm]
      conv_rhs => rw [sum_comm]
      apply sum_congr rfl
      intro p _
      rw [sum_comm]
      apply sum_congr rfl
      intro σ _
      have hs : lengths D (sample L σ) p ⊆ Ioc 0 D := filter_subset _ _
      rw [show (∑ d ∈ Ioc 0 D, f d p σ) =
          ∑ _d ∈ (Ioc 0 D).filter (fun d => d ∈ lengths D (sample L σ) p), Nat.log 2 p by
        rw [sum_filter],filter_mem_eq_inter,inter_eq_right.mpr hs,sum_const,smul_eq_mul,mul_comm]
    _ ≤ ∑ _σ : Fin k → Fin 2, 2*D * (4^k * L * (k+1)) := by
      apply sum_le_sum
      intro σ _
      exact sieve hp (by rw [sample_card]; exact hb) (fun _ hx => sample_height σ hx)
    _ = _ := by simp

theorem cost_bound {s : ℕ → ℕ} (ht : ∀ d ∈ Ioc 0 D, 2*k ≤ s d + 2)
    (hb : 2*D ≤ 2^(k*(k+1)) * L^(k+1)) :
    cost D s ≤ 2 * D * (8^k * L * (k+1)) := by
  apply (cost_le_weighted D s).trans
  apply (weighted_bound ht hb).trans
  exact le_of_eq (by rw [show (8:ℕ) = 2*4 by decide,mul_pow]; ring)

/-- Only the starts through twice the integer square root of the binary
logarithm are needed. This is a bound for the actual finite prefix. -/
theorem short_prefix {s : ℕ → ℕ}
    (ht : ∀ d ∈ Ioc 0 D, 2*(Nat.log 2 D).sqrt ≤ s d) :
    weighted D s ≤ D * 2^(4*(Nat.log 2 D).sqrt + 5) := by
  let m := (Nat.log 2 D).sqrt
  let k := m+1
  have hh : ∀ d ∈ Ioc 0 D, 2*k ≤ s d + 2 := by
    intro d hd
    have := ht d hd
    unfold k m
    omega
  have hD : D ≤ 2^(k^2) := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) D).le.trans
    (Nat.pow_le_pow_right (by decide) (Nat.lt_succ_sqrt' _))
  have hb : 2*D ≤ 2^(k*(k+1)) * 1^(k+1) := by
    rw [one_pow,mul_one]
    apply (Nat.mul_le_mul_left 2 hD).trans
    rw [← pow_succ']
    exact Nat.pow_le_pow_right (by decide) (by unfold k; nlinarith)
  apply (weighted_bound hh hb).trans
  calc
    _ ≤ 2^k * (2*D * (4^k * 1 * 2^k)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
      (Nat.mul_le_mul_left _ Nat.lt_two_pow_self))
    _ = D * 2^(4*m + 5) := by
      rw [show (4:ℕ) = 2^2 by decide,← pow_mul,
        show 2^2*m + 5 = k+1+2*k+k by unfold k; ring]
      simp only [pow_add,pow_one,two_mul]
      ring

/-- An explicit D^(1+1/r) bound, for every fixed positive r.
This does not give a constant upper bound on the mean. -/
theorem subpower {r : ℕ} (hD : 2^((9*r+1)^2) ≤ D) {s : ℕ → ℕ}
    (ht : ∀ d ∈ Ioc 0 D, 2*(Nat.log 2 D).sqrt ≤ s d) :
    (cost D s)^r ≤ D^(r+1) := by
  let m := (Nat.log 2 D).sqrt
  have hm : 9*r+1 ≤ m := by
    apply Nat.le_sqrt.mpr
    rw [← sq]
    exact Nat.le_log_of_pow_le (by decide) hD
  have he : (4*m+5)*r ≤ Nat.log 2 D := by
    apply le_trans _ (Nat.sqrt_le _)
    change _ ≤ m*m
    nlinarith [Nat.mul_le_mul_right m (show 9*r ≤ m by omega),
      Nat.mul_le_mul_right r (show 4*m+5 ≤ 9*m by omega)]
  refine (Nat.pow_le_pow_left ((cost_le_weighted D s).trans (short_prefix ht)) r).trans ?_
  rw [mul_pow,← pow_mul,pow_succ D r]
  apply Nat.mul_le_mul_left
  exact (Nat.pow_le_pow_right (by decide) he).trans
    (Nat.pow_log_le_self _ (Nat.ne_of_gt ((by positivity : 0 < 2^((9*r+1)^2)).trans_le hD)))

end GeometricMean
