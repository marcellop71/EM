import EM.Population.GeometricDivisors

/-!
# Multiplicative independence and a size bound for persistent factors

Each Euclid number has a prime divisor dividing no later Euclid
number. Products with distinct exponent vectors are therefore distinct
integers. If all the bases are d-th roots of unity modulo p then at most
d residues are possible. This bounds p without computing large powers.
-/

open Finset Mullin MullinGroup QuadraticStep GeometricWindows GeometricCore GeometricDivisors

namespace GeometricProducts

/-- Prepend the seed to the list of Euclid numbers. -/
def base : ℕ → ℕ
  | 0 => 2
  | n+1 => prod n + 1

theorem base_pos (i : ℕ) : 0 < base i := by cases i <;> simp [base]

theorem divides_own (i : ℕ) : seq i ∣ base i := by
  cases i with
  | zero => simp [seq_zero,base]
  | succ n => exact seq_succ_dvd_euclid n

theorem avoids_later {i j : ℕ} (h : i < j) : ¬ seq i ∣ base j := by
  cases j with
  | zero => omega
  | succ n => exact SecondChances.not_dvd_euclid_of_captured (by omega : i ≤ n)

variable {k : ℕ}

def product (a w : Fin k → ℕ) : ℕ := ∏ i, base (a i) ^ w i

private theorem val_product (a w : Fin k → ℕ) (p : ℕ) :
    (product a w).factorization p = ∑ i, w i * (base (a i)).factorization p := by
  rw [product,Nat.factorization_prod (fun i _ => pow_ne_zero _ (base_pos _).ne'),
    Finsupp.finsetSum_apply]
  simp only [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]

/-- At the first unequal exponent, the selected prime detects that
difference. Earlier exponents agree and all later valuations vanish. -/
theorem independent {a : Fin k → ℕ} (ha : StrictMono a) :
    Function.Injective (product a) := by
  intro u v he
  by_contra hne
  let S := univ.filter fun i => u i ≠ v i
  have hs : S.Nonempty := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  let i := S.min' hs
  let p := seq (a i)
  have hc : 0 < (base (a i)).factorization p := by
    apply Nat.pos_of_ne_zero
    rw [Ne,Nat.factorization_eq_zero_iff]
    exact not_or.mpr ⟨not_not.mpr (EuclidClasses.seq_nat_prime _),
      not_or.mpr ⟨not_not.mpr (divides_own _),(base_pos _).ne'⟩⟩
  have hh := congrArg (fun x : ℕ => x.factorization p) he
  rw [val_product,val_product,← sum_erase_add _ _ (mem_univ i),
    ← sum_erase_add univ (fun j => v j * (base (a j)).factorization p) (mem_univ i)] at hh
  have hrest : (∑ j ∈ univ.erase i, u j * (base (a j)).factorization p) =
      ∑ j ∈ univ.erase i, v j * (base (a j)).factorization p := by
    apply sum_congr rfl
    intro j hj
    rcases lt_or_gt_of_ne (mem_erase.mp hj).1 with h|h
    · have heq : u j = v j := by
        by_contra hu
        exact h.not_ge (min'_le S j (mem_filter.mpr ⟨mem_univ j,hu⟩))
      rw [heq]
    have hz : (base (a j)).factorization p = 0 :=
      Nat.factorization_eq_zero_of_not_dvd (avoids_later (ha h))
    rw [hz,mul_zero,mul_zero]
  rw [hrest] at hh
  exact (mem_filter.mp (S.min'_mem hs)).2 (Nat.mul_right_cancel hc (Nat.add_left_cancel hh))

/-- The box may have different side lengths, so the early, smaller
Euclid numbers can be used to larger powers. -/
theorem box_bound {p d : ℕ} [Fact p.Prime] (hd : 0 < d)
    {a : Fin k → ℕ} (ha : StrictMono a)
    (hr : ∀ i, (base (a i) : ZMod p)^d = 1)
    (b : Fin k → ℕ) (hb : d < ∏ i, (b i + 1)) :
    p ≤ product a b := by
  by_contra! hlt
  let W := (i : Fin k) → Fin (b i + 1)
  let f (w : W) (i : Fin k) := (w i).val
  have hl (w : W) : product a (f w) < p := by
    apply lt_of_le_of_lt _ hlt
    exact Finset.prod_le_prod fun i _ =>
      Nat.pow_le_pow_right (base_pos _) (Nat.lt_succ_iff.mp (w i).isLt)
  have hi : Function.Injective (fun w : W => (product a (f w) : ZMod p)) := by
    intro u v he
    have hu := independent ha
      (((ZMod.natCast_eq_natCast_iff ..).mp he).eq_of_lt_of_lt (hl u) (hl v))
    exact funext fun i => Fin.ext (congrFun hu i)
  have hs : (univ.image fun w : W => (product a (f w) : ZMod p)) ⊆
      Polynomial.nthRootsFinset d (1 : ZMod p) := by
    intro z hz
    obtain ⟨w,_,rfl⟩ := mem_image.mp hz
    apply (Polynomial.mem_nthRootsFinset hd _).mpr
    rw [product,Nat.cast_prod,← prod_pow]
    apply prod_eq_one
    intro i _
    rw [Nat.cast_pow,← pow_mul,mul_comm,pow_mul,hr,one_pow]
  rw [Polynomial.nthRootsFinset_def] at hs
  have hc := (card_le_card hs).trans ((Multiset.toFinset_card_le _).trans
    (Polynomial.card_nthRoots d (1 : ZMod p)))
  rw [card_image_of_injective _ hi,card_univ] at hc
  simp only [W,Fintype.card_pi,Fintype.card_fin] at hc
  exact hb.not_ge hc

theorem root_of_core {p d n : ℕ} (h : p ∣ core d n) :
    (base (n+1) : ZMod p)^d = 1 := by
  have hz := (ZMod.natCast_eq_zero_iff _ _).mpr (h.trans (core_dvd_series d n))
  rw [base,← Nat.cast_pow,← series_spec,Nat.cast_add,Nat.cast_mul,hz,zero_mul,zero_add,Nat.cast_one]

/-- At each of k disjoint pairs, choose an endpoint that is a root.
The larger endpoint bounds its size, whichever endpoint was chosen. -/
theorem persistent_bound {p d : ℕ} (hp : p.Prime) (hd : 0 < d)
    (h : ∀ i : Fin k, p ∣ common d (2*i.val))
    (b : Fin k → ℕ) (hb : d < ∏ i, (b i + 1)) :
    p ≤ ∏ i : Fin k, (prod (2*i.val+1)+1)^b i := by
  let : Fact p.Prime := ⟨hp⟩
  have hh (i : Fin k) : ∃ t : ℕ, 2*i.val ≤ t ∧ t ≤ 2*i.val+1 ∧ p ∣ core d t := by
    have hu := (h i).trans (Nat.gcd_dvd_right _ _)
    rcases hp.dvd_mul.mp hu with hl|hr
    · exact ⟨_,le_rfl,by omega,hl⟩
    exact ⟨_,by omega,le_rfl,hr⟩
  choose t hlo hhi ht using hh
  have hmono : StrictMono (fun i => t i + 1) := by
    intro i j hij
    have := hhi i
    have := hlo j
    simp only
    omega
  apply (box_bound hd hmono (fun i => root_of_core (ht i)) b hb).trans
  apply Finset.prod_le_prod
  intro i _
  apply Nat.pow_le_pow_left
  rw [base]
  exact Nat.add_le_add_right (Nat.le_of_dvd
    (by have := prod_ge_two (2*i.val+1); omega) (HeadDynamics.prod_dvd_prod_of_le (hhi i))) _

/-- A bound depending only on the length and two free integer parameters.
Taking b = 2^k handles every d below 2^(k²). -/
theorem uniform_bound {p d b : ℕ} (hp : p.Prime) (hd : 0 < d)
    (h : ∀ i : Fin k, p ∣ common d (2*i.val)) (hb : d < (b+1)^k) :
    p ≤ 3^(2^(2*k)*b*k) := by
  apply (persistent_bound hp hd h (fun _ => b) (by simpa using hb)).trans
  calc
    _ ≤ ∏ _i : Fin k, (3^(2^(2*k)))^b := by
      apply Finset.prod_le_prod
      intro i _
      apply Nat.pow_le_pow_left
      apply (CompositeFloor.prod_add_one_le_three_pow _).trans
      exact Nat.pow_le_pow_right (by decide)
        (Nat.pow_le_pow_right (by decide) (by omega))
    _ = _ := by simp [← pow_mul]

end GeometricProducts
