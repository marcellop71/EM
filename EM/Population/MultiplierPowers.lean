import EM.Population.ClassInfinitude
import EM.Population.WeakMullin

/-!
# Common exponents of earlier or later Euclid–Mullin multipliers

Consider any family of stages. At a stage with multiplier p, ask if all
earlier (or all later) multipliers of the family satisfy x^e = 1 modulo p for some common
0 < e < p-1. The exceptional stages where this happens have a convergent
reciprocal sum. The exponent can vary with p.

The second moment and triple-product argument come from SquareCofactor.
Replace the quadratic character by the difference of two translates
of the indicator of the kernel of the e-th power map.
-/

open Finset Mullin EuclidClasses
open scoped Classical

namespace MultiplierPowers

/-- Which side of the selected stage to test. -/
inductive Side
  | earlier
  | later

def Side.rel : Side → ℕ → ℕ → Prop
  | .earlier, i, j => j < i
  | .later, i, j => i < j

/-- On one side of the stage all family members have a common
exponent smaller than p-1. -/
def Restricted (side : Side) (P : ℕ → Prop) (i : ℕ) : Prop :=
  ∃ e : ℕ, 0 < e ∧ e < seq (i+1)-1 ∧ ∀ j, side.rel i j → P j →
    (seq (j+1) : ZMod (seq (i+1)))^e = 1

/-- Assign an exponent by prime, using injectivity of the sequence. -/
private theorem assign {side : Side} {P : ℕ → Prop} (h : ∀ i, P i → Restricted side P i) :
    ∃ d : ℕ → ℕ, ∀ i, P i → 0 < d (seq (i+1)) ∧ d (seq (i+1)) < seq (i+1)-1 ∧
      ∀ j, side.rel i j → P j → (seq (j+1) : ZMod (seq (i+1)))^(d (seq (i+1))) = 1 := by
  have ha (p : ℕ) : ∃ e : ℕ, ∀ i, P i → seq (i+1) = p →
      0 < e ∧ e < seq (i+1)-1 ∧ ∀ j, side.rel i j → P j →
      (seq (j+1) : ZMod (seq (i+1)))^e = 1 := by
    by_cases hp : ∃ i, P i ∧ seq (i+1) = p
    · obtain ⟨i,hi,rfl⟩ := hp
      obtain ⟨e,he⟩ := h i hi
      refine ⟨e,fun j _ hj => ?_⟩
      have := Nat.succ.inj (seq_injective _ _ hj)
      subst j
      exact he
    exact ⟨0,fun i hi he => False.elim (hp ⟨i,hi,he⟩)⟩
  choose d hd using ha
  exact ⟨d,fun i hi => hd _ _ hi rfl⟩

private noncomputable def generator (p : ℕ) : (ZMod p)ˣ :=
  if h : p.Prime then
    let _ : Fact p.Prime := ⟨h⟩
    Classical.choose (IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod p)ˣ))
  else 1

private theorem generator_order {p : ℕ} (hp : p.Prime) :
    orderOf (generator p : ZMod p) = p-1 := by
  let : Fact p.Prime := ⟨hp⟩
  rw [orderOf_units,generator,dite_eq_left hp]
  exact (Classical.choose_spec (IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod p)ˣ))).trans
    ((Nat.card_eq_fintype_card).trans (ZMod.card_units p))

section
variable (d : ℕ → ℕ) (shift : ∀ p : ℕ, (ZMod p)ˣ)

variable (target : ∀ p : ℕ, ZMod p)

private noncomputable def score (p : ℕ) (x : ZMod p) : ℤ :=
  (if x^(d p) = target p then 1 else 0) -
    (if ((shift p : ZMod p)*x)^(d p) = target p then 1 else 0)

private noncomputable def chi (p n : ℕ) : ℤ := score d shift target p n

private theorem chi_abs (p n : ℕ) : |chi d shift target p n| ≤ 1 := by
  unfold chi score
  split_ifs <;> norm_num

private theorem chi_add_mul (p n t : ℕ) : chi d shift target p (n + p*t) = chi d shift target p n := by
  simp [chi]

private theorem mean (p : ℕ) [Fact p.Prime] : ∑ x : ZMod p, score d shift target p x = 0 := by
  unfold score
  rw [sum_sub_distrib,sub_eq_zero]
  exact (Equiv.sum_comp (shift p).mulLeft
    (fun x : ZMod p => if x^(d p) = target p then (1:ℤ) else 0)).symm

private theorem on_coset {p n : ℕ} (hp : p.Prime) (hd : 0 < d p ∧ d p < p-1)
    (ht : target p ≠ 0) (hn : (n : ZMod p)^(d p) = target p) :
    chi d generator target p n = 1 := by
  let : Fact p.Prime := ⟨hp⟩
  have hne : (generator p : ZMod p)^(d p) ≠ 1 := by
    intro he
    have hu := orderOf_dvd_of_pow_eq_one he
    rw [generator_order hp] at hu
    exact hd.2.not_ge (Nat.le_of_dvd hd.1 hu)
  have hu : (generator p : ZMod p)^(d p) * target p ≠ target p :=
    fun he => hne (mul_right_cancel₀ ht (he.trans (one_mul _).symm))
  simp [chi,score,mul_pow,hn,hu]

private theorem complete {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hne : p ≠ q) :
    ∑ i ∈ range (p*q), chi d shift target p i * chi d shift target q i = 0 := by
  let : Fact p.Prime := ⟨hp⟩
  let : Fact q.Prime := ⟨hq⟩
  let e := ZMod.chineseRemainder ((Nat.coprime_primes hp hq).mpr hne)
  let f : ZMod p × ZMod q → ℤ := fun x =>
    score d shift target p x.1 * score d shift target q x.2
  calc
    _ = ∑ x : ZMod (p*q), f (e x) := by
      refine sum_bij' (fun i _ => (i : ZMod (p*q))) (fun x _ => x.val)
        (fun _ _ => mem_univ _) (fun x _ => mem_range.mpr (ZMod.val_lt x))
        (fun i hi => ?_) (fun x _ => ZMod.natCast_zmod_val x) (fun i _ => ?_)
      · rw [ZMod.val_natCast, Nat.mod_eq_of_lt (mem_range.mp hi)]
      · rw [map_natCast]
        rfl
    _ = ∑ x, f x := e.toEquiv.sum_comp f
    _ = 0 := by
      have hz := mean d shift target p
      rw [Fintype.sum_prod_type, sum_comm]
      simp only [f, ← sum_mul, hz, zero_mul, sum_const_zero]

private theorem incomplete {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hne : p ≠ q) (L : ℕ) :
    ∑ i ∈ range L, chi d shift target p i * chi d shift target q i ≤ (p : ℤ) * q := by
  induction L using Nat.strong_induction_on with
  | _ L ih =>
    by_cases h : L < p*q
    · calc
        _ ≤ ∑ _i ∈ range L, (1 : ℤ) := by
          refine sum_le_sum fun i _ => le_trans (le_abs_self _) ?_
          rw [abs_mul]
          exact (mul_le_mul (chi_abs d shift target p i) (chi_abs d shift target q i) (abs_nonneg _) (by decide)).trans
            (by decide)
        _ ≤ (p : ℤ)*q := by simp; exact_mod_cast h.le
    · have hpos := Nat.mul_pos hp.pos hq.pos
      have hh := ih (L - p*q) (by omega)
      conv_lhs => arg 1; arg 1; rw [← Nat.add_sub_of_le (le_of_not_gt h)]
      rw [sum_range_add, complete d shift target hp hq hne, zero_add]
      refine le_trans (le_of_eq (sum_congr rfl fun i _ => ?_)) hh
      rw [Nat.add_comm (p*q), chi_add_mul, Nat.mul_comm p q, chi_add_mul]

/-- A second moment with one incomplete block per off-diagonal pair. -/
private theorem moment {A : Finset ℕ} {X : ℕ}
    (ha : ∀ p ∈ A, p.Prime ∧ (0 < d p ∧ d p < p-1) ∧ p < X) :
    ∑ i ∈ range (X^3), (∑ p ∈ A, chi d shift target p i)^2 ≤
      (A.card : ℤ) * ((X : ℤ)^3 + A.card * (X : ℤ)^2) := by
  have pair (p : ℕ) (hp : p ∈ A) (q : ℕ) (hq : q ∈ A) :
      ∑ i ∈ range (X^3), chi d shift target p i * chi d shift target q i ≤
        (if p = q then (X : ℤ)^3 else 0) + (X : ℤ)^2 := by
    split_ifs with h
    · subst q
      calc
        _ ≤ ∑ _i ∈ range (X^3), (1 : ℤ) := by
          apply sum_le_sum
          intro i _
          nlinarith [abs_le.mp (chi_abs d shift target p i) |>.1, abs_le.mp (chi_abs d shift target p i) |>.2]
        _ ≤ _ := by simp
    · rw [zero_add, sq]
      exact (incomplete d shift target (ha p hp).1 (ha q hq).1 h _).trans
        (by exact_mod_cast Nat.mul_le_mul (ha p hp).2.2.le (ha q hq).2.2.le)
  simp_rw [sq (∑ _p ∈ A, _), sum_mul, mul_sum]
  rw [sum_comm]
  calc
    _ ≤ ∑ _p ∈ A, ((X : ℤ)^3 + A.card * (X : ℤ)^2) := by
      refine sum_le_sum fun p hp => ?_
      rw [sum_comm]
      exact (sum_le_sum (pair p hp)).trans (by simp [sum_add_distrib, hp])
    _ = _ := by simp

/-- The translation can be chosen independently at each modulus.
A positive mean on the distinct triple products gives a second moment bound. -/
private theorem triples {A B : Finset ℕ} {X K : ℕ}
    (hb : ∀ q ∈ B, q.Prime ∧ q < X)
    (htest : ∀ p ∈ A, (B.card.choose 3 : ℤ) ≤
      K * ∑ s ∈ B.powersetCard 3, chi d shift target p (∏ q ∈ s, q)) :
    (B.card.choose 3 : ℤ) * (A.card : ℤ)^2 ≤
      (K:ℤ)^2 * ∑ i ∈ range (X^3), (∑ p ∈ A, chi d shift target p i)^2 := by
  let v (s : Finset ℕ) := ∏ q ∈ s, q
  have inj : Set.InjOn v ↑(B.powersetCard 3) := by
    intro s hs t ht he
    have hh := congrArg Nat.primeFactors he
    unfold v at hh
    rwa [Nat.primeFactors_prod (s := s) (fun q hq =>
      (hb q ((mem_powersetCard.mp hs).1 hq)).1),
      Nat.primeFactors_prod (s := t) (fun q hq =>
      (hb q ((mem_powersetCard.mp ht).1 hq)).1)] at hh
  have sub : (B.powersetCard 3).image v ⊆ range (X^3) := by
    intro i hi
    obtain ⟨s, hs, rfl⟩ := mem_image.mp hi
    obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp hs
    have hx : 0 < X := by
      obtain ⟨q,hq⟩ := card_pos.mp (by omega : 0 < s.card)
      exact (hb q (hsub hq)).1.pos.trans (hb q (hsub hq)).2
    apply mem_range.mpr
    calc
      _ ≤ (X-1)^s.card := prod_le_pow_card _ _ _ (fun q hq => by
        have := (hb q (hsub hq)).2; omega)
      _ < X^3 := by rw [hcard]; exact Nat.pow_lt_pow_left (by omega) (by decide)
  let T := B.powersetCard 3
  let f (s : Finset ℕ) := ∑ p ∈ A, chi d shift target p (v s)
  have lower (p : ℕ) (hp : p ∈ A) :
      (T.card : ℤ) ≤ K * ∑ s ∈ T, chi d shift target p (v s) := by
    rw [show T.card = B.card.choose 3 from card_powersetCard 3 B]
    exact htest p hp
  have hs : (A.card:ℤ)*T.card ≤ K * ∑ s ∈ T, f s := by
    have hh := sum_le_sum lower
    rw [sum_const,nsmul_eq_mul,← mul_sum,sum_comm] at hh
    exact hh
  have hh : ∑ s ∈ T, (2*(A.card:ℤ)*K * f s) ≤
      ∑ s ∈ T, ((A.card:ℤ)^2 + (K:ℤ)^2 * (f s)^2) := by
    exact sum_le_sum fun s _ => by nlinarith [sq_nonneg ((A.card:ℤ) - K * f s)]
  rw [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum] at hh
  have hm : (T.card:ℤ)*(A.card:ℤ)^2 ≤ (K:ℤ)^2 * ∑ s ∈ T, (f s)^2 := by
    linarith [mul_le_mul_of_nonneg_left hs (Int.natCast_nonneg A.card)]
  rw [show B.card.choose 3 = T.card from (card_powersetCard 3 B).symm]
  refine hm.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
  have hl := sum_le_sum_of_subset_of_nonneg (f := fun i => (∑ p ∈ A, chi d shift target p i)^2)
    sub (fun _ _ _ => sq_nonneg _)
  rw [sum_image inj] at hl
  exact hl

private theorem translated {A B : Finset ℕ} {X m K : ℕ}
    (ha : ∀ p ∈ A, p.Prime ∧ (0 < d p ∧ d p < p-1) ∧ p < X)
    (hb : ∀ q ∈ B, q.Prime ∧ q < X)
    (htest : ∀ p ∈ A, (B.card.choose 3 : ℤ) ≤
      K * ∑ s ∈ B.powersetCard 3, chi d shift target p (∏ q ∈ s, q))
    (hmb : B.card = m) (hm : 4 ≤ m) :
    A.card * m^3 ≤ 48 * K^2 * X ^ 3 := by
  by_cases hz : A.card = 0
  · simp [hz]
  let a := A.card
  have ha0 : 0 < a := Nat.pos_of_ne_zero hz
  have hu := (triples d shift target hb htest).trans
    (mul_le_mul_of_nonneg_left (moment d shift target ha) (sq_nonneg _))
  rw [hmb] at hu
  have hu' : m.choose 3 * a^2 ≤ K^2 * (a * (X^3 + a * X^2)) := by exact_mod_cast hu
  have hax : a ≤ X := by
    simpa [a] using card_le_card (show A ⊆ range X from
      fun p hp => mem_range.mpr (ha p hp).2.2)
  have hchoose : m^3 ≤ 24 * m.choose 3 := by
    have ht := Nat.descFactorial_eq_factorial_mul_choose m 3
    norm_num [Nat.descFactorial_succ, Nat.factorial] at ht
    calc
      _ = m * m * m := by ring
      _ ≤ (2*(m-2)) * (2*(m-1)) * m := by gcongr <;> omega
      _ = 24 * m.choose 3 := by nlinarith
  apply Nat.le_of_mul_le_mul_left _ ha0
  calc
    _ = m^3 * a^2 := by unfold a; ring
    _ ≤ 24 * m.choose 3 * a^2 := Nat.mul_le_mul_right _ hchoose
    _ ≤ 24 * (K^2 * (a * (X^3 + X * X^2))) := by
      rw [mul_assoc]
      exact Nat.mul_le_mul_left _ (hu'.trans (by gcongr))
    _ = _ := by ring

/-- The selected primes in B can have any common nonzero power value
at p. This value can vary independently with the earlier prime p. -/
theorem cosets {A B : Finset ℕ} {X : ℕ}
    (ha : ∀ p ∈ A, p.Prime ∧ (0 < d p ∧ d p < p-1) ∧ p < X)
    (hb : ∀ q ∈ B, q.Prime ∧ q < X)
    (ht : ∀ p ∈ A, ∃ z : ZMod p, z ≠ 0 ∧ ∀ q ∈ B, (q : ZMod p)^(d p) = z)
    (hm : 4 ≤ B.card) : A.card * B.card^3 ≤ 48 * X^3 := by
  have he (p : ℕ) : ∃ z : ZMod p, p ∈ A → z ≠ 0 ∧ ∀ q ∈ B, (q : ZMod p)^(d p) = z := by
    by_cases h : p ∈ A
    · obtain ⟨z,hz⟩ := ht p h
      exact ⟨z,fun _ => hz⟩
    exact ⟨0,fun hp => (h hp).elim⟩
  choose z hz using he
  let c (p : ℕ) := (z p)^3
  have lower (p : ℕ) (hp : p ∈ A) :
      (B.card.choose 3 : ℤ) ≤ (↑(1:ℕ) : ℤ) *
        ∑ s ∈ B.powersetCard 3, chi d generator c p (∏ q ∈ s, q) := by
    let : Fact p.Prime := ⟨(ha p hp).1⟩
    have hu (s : Finset ℕ) (hs : s ∈ B.powersetCard 3) :
        chi d generator c p (∏ q ∈ s, q) = 1 := by
      obtain ⟨hsub,hcard⟩ := mem_powersetCard.mp hs
      apply on_coset d c (ha p hp).1 (ha p hp).2.1 (pow_ne_zero _ (hz p hp).1)
      rw [Nat.cast_prod,← Finset.prod_pow]
      exact (prod_congr rfl fun q hq => (hz p hp).2 q (hsub hq)).trans
        (by rw [prod_const,hcard])
    rw [sum_congr rfl hu]
    simp
  simpa using translated d generator c ha hb lower rfl hm

/-- A common set of m test primes bounds the number of exceptional
moduli, which need not have the same size as the test set. -/
theorem uneven {A B : Finset ℕ} {X m K : ℕ}
    (ha : ∀ p ∈ A, p.Prime ∧ (0 < d p ∧ d p < p-1) ∧ p < X)
    (hb : ∀ q ∈ B, q.Prime ∧ q < X)
    (htest : ∀ p ∈ A, ∃ G ⊆ B, (K+1)*B.card.choose 3 ≤ 2*K*G.card.choose 3 ∧
      ∀ q ∈ G, (q : ZMod p)^(d p) = 1)
    (hmb : B.card = m) (hm : 4 ≤ m) :
    A.card * m^3 ≤ 48 * K^2 * X ^ 3 := by
  apply translated d generator (fun _ => 1) ha hb _ hmb hm
  let v (s : Finset ℕ) := ∏ q ∈ s, q
  let T := B.powersetCard 3
  have lower (p : ℕ) (hp : p ∈ A) :
      (T.card : ℤ) ≤ K * ∑ s ∈ T, chi d generator (fun _ => 1) p (v s) := by
    obtain ⟨G,hG,hcard,ht⟩ := htest p hp
    have hu : ∑ _s ∈ G.powersetCard 3, (2:ℤ) ≤
        ∑ s ∈ T, (chi d generator (fun _ => 1) p (v s) + 1) := by
      refine le_trans (sum_le_sum (s := G.powersetCard 3) ?_)
        (sum_le_sum_of_subset_of_nonneg (powersetCard_mono hG) (fun s _ _ => ?_))
      · intro s hs
        have h1 : chi d generator (fun _ => 1) p (v s) = 1 := by
          have : Fact p.Prime := ⟨(ha p hp).1⟩
          apply on_coset d (fun _ => 1) (ha p hp).1 (ha p hp).2.1 one_ne_zero
          unfold v
          rw [Nat.cast_prod,← Finset.prod_pow]
          exact prod_eq_one fun q hq => ht q ((mem_powersetCard.mp hs).1 hq)
        simp [h1]
      · have := (abs_le.mp (chi_abs d generator (fun _ => 1) p (v s))).1
        omega
    rw [sum_add_distrib,sum_const,sum_const,card_powersetCard,nsmul_eq_mul,nsmul_eq_mul] at hu
    have hv : ((K:ℤ)+1)*T.card ≤ 2*K*(G.card.choose 3 : ℤ) := by
      simp only [T,card_powersetCard]
      exact_mod_cast hcard
    linarith [mul_le_mul_of_nonneg_left hu (Int.natCast_nonneg K)]
  intro p hp
  simpa only [T,v,card_powersetCard] using lower p hp

/-- If 10d < p-1, the first eleven translates of the kernel are
disjoint. A single translate misses all but 1/11 of any test set. -/
private theorem sparse_shift {p : ℕ} (hp : p.Prime) (hd : 0 < d p) (hsmall : 10*d p < p-1)
    (T : Finset (Finset ℕ)) (v : Finset ℕ → ℕ) :
    ∃ a : ℕ, 11 * (T.filter fun s =>
      (((generator p : ZMod p)^a) * v s)^(d p) = 1).card ≤ T.card := by
  let : Fact p.Prime := ⟨hp⟩
  let f (s : Finset ℕ) (a : ℕ) := ((generator p : ZMod p)^a * v s)^(d p) = 1
  have one (s : Finset ℕ) : ((range 11).filter (f s)).card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    obtain ⟨hi,he⟩ := mem_filter.mp hi
    obtain ⟨hj,hf⟩ := mem_filter.mp hj
    have hl (t : ℕ) (ht : t ∈ range 11) :
        t*d p ∈ Set.Iio (orderOf (generator p : ZMod p)) := by
      rw [Set.mem_Iio,generator_order hp]
      exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_of_lt_succ (mem_range.mp ht))) hsmall
    unfold f at he hf
    rw [mul_pow,← pow_mul] at he hf
    have hn : (v s : ZMod p)^(d p) ≠ 0 := by
      intro hz
      rw [hz,mul_zero] at he
      exact zero_ne_one he
    exact Nat.mul_right_cancel hd (pow_injOn_Iio_orderOf (hl i hi) (hl j hj)
      (mul_right_cancel₀ hn (he.trans hf.symm)))
  let count (a : ℕ) := (T.filter fun s => f s a).card
  obtain ⟨a,_,ha⟩ := exists_min_image (range 11) count ⟨0,by simp⟩
  refine ⟨a,?_⟩
  calc
    _ = ∑ _ ∈ range 11, count a := by simp [count,f]
    _ ≤ ∑ t ∈ range 11, count t := sum_le_sum ha
    _ = ∑ s ∈ T, ((range 11).filter (f s)).card := by
      simp only [count,card_filter]
      rw [sum_comm]
    _ ≤ ∑ _s ∈ T, 1 := sum_le_sum fun s _ => one s
    _ = _ := by simp

private theorem tenth {m n : ℕ} (hm : 200 ≤ m) (hn : 12*m ≤ 25*n) :
    m.choose 3 ≤ 10*n.choose 3 := by
  have hh (t : ℕ) : (t-2)*((t-1)*t) = 6*t.choose 3 := by
    simpa [Nat.descFactorial_succ,Nat.factorial] using
      Nat.descFactorial_eq_factorial_mul_choose t 3
  have he : 47^3*((m-2)*((m-1)*m)) ≤ 100^3*((n-2)*((n-1)*n)) := by
    calc
      _ = (47*(m-2))*((47*(m-1))*(47*m)) := by ring
      _ ≤ (100*(n-2))*((100*(n-1))*(100*n)) :=
        Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (by omega))
      _ = _ := by ring
  rw [hh,hh] at he
  omega

/-- Fewer than half the test primes can be in a power kernel at
most moduli. Each modulus may have its own exponent and good subset. -/
theorem minority {A B : Finset ℕ} {X : ℕ}
    (ha : ∀ p ∈ A, p.Prime ∧ (0 < d p ∧ 10*d p < p-1) ∧ p < X)
    (hb : ∀ q ∈ B, q.Prime ∧ q < X)
    (hm : 200 ≤ B.card)
    (ht : ∀ p ∈ A, ∃ G ⊆ B, 12*B.card ≤ 25*G.card ∧
      ∀ q ∈ G, (q : ZMod p)^(d p) = 1) :
    A.card * B.card^3 ≤ 48 * 110^2 * X^3 := by
  let T := B.powersetCard 3
  let v (s : Finset ℕ) := ∏ q ∈ s, q
  have choose_shift (p : ℕ) : ∃ a : ℕ, p ∈ A → 11 * (T.filter fun s =>
      ((generator p : ZMod p)^a * v s)^(d p) = 1).card ≤ T.card := by
    by_cases h : p ∈ A
    · obtain ⟨a,he⟩ := sparse_shift d (ha p h).1 (ha p h).2.1.1 (ha p h).2.1.2 T v
      exact ⟨a,fun _ => he⟩
    exact ⟨0,fun hp => (h hp).elim⟩
  choose a hs using choose_shift
  apply translated d (fun p => generator p ^ a p) (fun _ => 1) (fun p hp => ?_) hb _ rfl (by omega)
  · intro p hp
    obtain ⟨G,hG,hcard,hpow⟩ := ht p hp
    have sub : G.powersetCard 3 ⊆ T.filter (fun s => (v s : ZMod p)^(d p) = 1) := by
      intro s h
      refine mem_filter.mpr ⟨powersetCard_mono hG h,?_⟩
      unfold v
      rw [Nat.cast_prod,← Finset.prod_pow]
      exact prod_eq_one fun q hq => hpow q ((mem_powersetCard.mp h).1 hq)
    have hpos := card_le_card sub
    rw [card_powersetCard] at hpos
    have hneg := hs p hp
    have he : T.card = B.card.choose 3 := card_powersetCard _ _
    have htenth := tenth hm hcard
    change (B.card.choose 3 : ℤ) ≤ _ * ∑ s ∈ T, chi d _ (fun _ => 1) p (v s)
    simp only [chi,score,Units.val_pow_eq_pow_val,sum_sub_distrib,← sum_filter,
      sum_const,nsmul_eq_mul,mul_one]
    norm_num
    omega
  · obtain ⟨hp,h1,h2⟩ := ha p hp
    exact ⟨hp,⟨h1.1,by omega⟩,h2⟩

/-- Two equally large groups of primes below X with the prescribed power
relations have size O(X^(3/4)). -/
private theorem rectangle {A B : Finset ℕ} {X m K : ℕ}
    (ha : ∀ p ∈ A, p.Prime ∧ (0 < d p ∧ d p < p-1) ∧ p < X)
    (hb : ∀ q ∈ B, q.Prime ∧ q < X)
    (htest : ∀ p ∈ A, ∃ G ⊆ B, (K+1)*B.card.choose 3 ≤ 2*K*G.card.choose 3 ∧
      ∀ q ∈ G, (q : ZMod p)^(d p) = 1)
    (hma : A.card = m) (hmb : B.card = m) (hm : 4 ≤ m) :
    m ^ 4 ≤ 48 * K^2 * X ^ 3 := by
  have hu := uneven d ha hb htest hmb hm
  rw [hma,← pow_succ'] at hu
  exact hu

end

/-- Quantitative version of the chronological count. The power test can
have an exceptional set depending on the modulus. -/
theorem dense_count (side : Side) (d : ℕ → ℕ) (S : Finset ℕ) {X m K : ℕ} (hm : 4 ≤ m)
    (hs : ∀ i ∈ S, (0 < d (seq (i+1)) ∧ d (seq (i+1)) < seq (i+1)-1) ∧ seq (i+1) < X)
    (hsize : 2*m ≤ S.card)
    (ht : ∀ i ∈ S, ∀ T : Finset ℕ, T ⊆ S → T.card = m → (∀ j ∈ T, side.rel i j) →
      ∃ U ⊆ T, (K+1)*m.choose 3 ≤ 2*K*U.card.choose 3 ∧
        ∀ j ∈ U, (seq (j+1) : ZMod (seq (i+1)))^(d (seq (i+1))) = 1) :
    m^4 ≤ 48 * K^2 * X^3 := by
  obtain ⟨e,heInj,hin⟩ : ∃ e : Fin S.card → ℕ, Function.Injective e ∧
      (∀ i, e i ∈ S) ∧ ∀ i j, i < j → side.rel (e i) (e j) := by
    let a := S.orderEmbOfFin rfl
    cases side with
    | later =>
      exact ⟨a,a.injective,S.orderEmbOfFin_mem rfl,fun _ _ h => a.strictMono h⟩
    | earlier =>
      exact ⟨fun i => a i.rev,a.injective.comp Fin.rev_injective,
        fun i => S.orderEmbOfFin_mem rfl i.rev,fun _ _ h => a.strictMono (Fin.rev_lt_rev.mpr h)⟩
  let u : Fin m → Fin S.card := fun i => ⟨i.val, by omega⟩
  let v : Fin m → Fin S.card := fun i => ⟨m + i.val, by omega⟩
  let f (i : Fin S.card) := seq (e i + 1)
  have hinj : Function.Injective f := fun i j he =>
    heInj (Nat.succ.inj (seq_injective _ _ he))
  let A := univ.image (fun i => f (u i))
  let T := univ.image fun i => e (v i)
  let g (j : ℕ) := seq (j+1)
  have hg : Function.Injective g := fun _ _ he => Nat.succ.inj (seq_injective _ _ he)
  let B := T.image g
  have ha : A.card = m := by
    have hu : Function.Injective u := fun _ _ he => Fin.ext (congrArg (Fin.val (n := S.card)) he)
    rw [show A = univ.image (f ∘ u) from rfl, card_image_of_injective _ (hinj.comp hu)]
    simp
  have hT : T.card = m := by
    have hv : Function.Injective v := fun _ _ he =>
      Fin.ext (Nat.add_left_cancel (congrArg Fin.val he))
    rw [show T = univ.image (e ∘ v) from rfl, card_image_of_injective _ (heInj.comp hv)]
    simp
  have hb : B.card = m := (card_image_of_injective T hg).trans hT
  have hsT : T ⊆ S := by
    intro j hj
    obtain ⟨k, _, rfl⟩ := mem_image.mp hj
    exact hin.1 _
  apply rectangle d _ _ _ ha hb hm
  · intro p hp
    obtain ⟨i, _, rfl⟩ := mem_image.mp hp
    exact ⟨seq_nat_prime _,hs _ (hin.1 _)⟩
  · intro p hp
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hp
    exact ⟨seq_nat_prime _,(hs _ (hsT hj)).2⟩
  · intro p hp
    obtain ⟨i, _, rfl⟩ := mem_image.mp hp
    have hrel : ∀ j ∈ T, side.rel (e (u i)) j := by
      intro j hj
      obtain ⟨k,_,rfl⟩ := mem_image.mp hj
      exact hin.2 _ _ (show u i < v k from show i.val < m+k.val by omega)
    obtain ⟨U,hU,hc,hu⟩ := ht _ (hin.1 _) T hsT hT hrel
    refine ⟨U.image g,image_mono g hU,by rw [hb,card_image_of_injective _ hg]; exact hc,?_⟩
    intro q hq
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hq
    exact hu _ hj

section
variable {P : ℕ → Prop} {side : Side}

/-- Count by multiplier size, with no restriction on when these primes occur. -/
theorem count (hP : ∀ i, P i → Restricted side P i) (S : Finset ℕ) {X m : ℕ} (hm : 4 ≤ m)
    (hs : ∀ i ∈ S, P i ∧ seq (i+1) < X) (hsize : 2*m ≤ S.card) :
    m^4 ≤ 48 * X^3 := by
  obtain ⟨d,hd⟩ := assign hP
  rw [show 48 = 48*(1:ℕ)^2 by decide]
  apply dense_count side d S hm _ hsize
  · intro i hi T hT hc hrel
    refine ⟨T,Subset.rfl,by rw [hc],fun j hj => ?_⟩
    exact (hd _ (hs i hi).1).2.2 _ (hrel j hj) (hs j (hT hj)).1
  · intro i hi
    have h := hd i (hs i hi).1
    exact ⟨⟨h.1,h.2.1⟩,(hs i hi).2⟩

private theorem scale_count (hP : ∀ i, P i → Restricted side P i) (S : Finset ℕ) (k : ℕ)
    (hs : ∀ i ∈ S, P i ∧ seq (i+1) < 16^k) :
    S.card ≤ 8 * 8^k := by
  by_contra! h
  have h8 : 0 < 8^k := by positivity
  have hu := count hP S (m := 4 * 8^k) (by omega) hs (by omega)
  rw [mul_pow, ← pow_mul, Nat.mul_comm k 4, pow_mul,
    ← pow_mul 16 k 3, Nat.mul_comm k 3, pow_mul] at hu
  have : 0 < 4096^k := by positivity
  norm_num at hu

private theorem sum_bound
    (hP : ∀ k (S : Finset ℕ), (∀ i ∈ S, P i ∧ 16^k ≤ seq (i+1) ∧ seq (i+1) < 16^(k+1)) →
      S.card ≤ 8 * 8^(k+1)) (k : ℕ) (S : Finset ℕ)
    (hs : ∀ i ∈ S, P i ∧ seq (i+1) < 16^k) :
    ∑ i ∈ S, (1 : ℝ) / seq (i+1) ≤ 128 * (1 - (1/2 : ℝ)^k) := by
  induction k generalizing S with
  | zero =>
    have : S = ∅ := eq_empty_of_forall_notMem fun i hi => by
      have := (hs i hi).2
      have := (seq_nat_prime (i+1)).two_le
      simp_all
    simp [this]
  | succ k ih =>
    let T := S.filter fun i => seq (i+1) < 16^k
    have hT : T ⊆ S := filter_subset _ _
    have hl := ih T (fun i hi => ⟨(hs i (hT hi)).1, (mem_filter.mp hi).2⟩)
    have hu : ∑ i ∈ S \ T, (1 : ℝ) / seq (i+1) ≤ 64 * (1/2 : ℝ)^k := by
      calc
        _ ≤ ∑ _i ∈ S \ T, (1 : ℝ) / 16^k := by
          refine sum_le_sum fun i hi => ?_
          obtain ⟨hi, hno⟩ := mem_sdiff.mp hi
          have hge : 16^k ≤ seq (i+1) :=
            le_of_not_gt fun hlt => hno (mem_filter.mpr ⟨hi, hlt⟩)
          gcongr
          exact_mod_cast hge
        _ = ((S \ T).card : ℝ) * (1 / 16^k) := by simp
        _ ≤ 8 * (8:ℝ)^(k+1) * (1 / 16^k) := by
          have hc := hP k (S \ T) (by
            intro i hi
            obtain ⟨hi,hno⟩ := mem_sdiff.mp hi
            exact ⟨(hs i hi).1,le_of_not_gt fun hlt => hno (mem_filter.mpr ⟨hi,hlt⟩),(hs i hi).2⟩)
          gcongr
          exact_mod_cast hc
        _ = _ := by
          rw [pow_succ, show (1/2 : ℝ) = 8/16 by norm_num, div_pow]
          ring
    rw [← sum_sdiff hT, pow_succ]
    linarith

/-- A bound of order X^(3/4) on each block gives finite reciprocal mass. -/
theorem summable_of_blocks [DecidablePred P]
    (hP : ∀ k (S : Finset ℕ), (∀ i ∈ S, P i ∧ 16^k ≤ seq (i+1) ∧ seq (i+1) < 16^(k+1)) →
      S.card ≤ 8 * 8^(k+1)) :
    Summable (fun n => if P n then (1 : ℝ) / seq (n+1) else 0) := by
  apply summable_of_sum_le (c := 128)
  · intro i
    simp only [Pi.zero_apply]
    split <;> positivity
  intro S
  rw [← sum_filter]
  let k := S.sup fun i => seq (i+1)
  have hv : k < 16^k := Nat.lt_pow_self (by decide)
  refine (sum_bound hP k _ (fun i hi => ⟨(mem_filter.mp hi).2,
    lt_of_le_of_lt (le_sup (f := fun i => seq (i+1)) (mem_filter.mp hi).1) hv⟩)).trans ?_
  nlinarith [show 0 ≤ (1/2 : ℝ)^k by positivity]

/-- A family with a proper exponent at each stage has finite reciprocal mass. -/
theorem summable [DecidablePred P] (hP : ∀ i, P i → Restricted side P i) :
    Summable (fun n => if P n then (1 : ℝ) / seq (n+1) else 0) := by
  apply summable_of_blocks
  intro k S hs
  exact scale_count hP S (k+1) (fun i hi => ⟨(hs i hi).1,(hs i hi).2.2⟩)

end

/-- The chosen side of P must generate the full unit group at stage i.
This asks for generation, without prescribing the order of the factors. -/
def Generates (side : Side) (P : ℕ → Prop) (i : ℕ) : Prop :=
  ∀ G : Subgroup (ZMod (seq (i+1)))ˣ,
    (∀ j, side.rel i j → P j → ∃ u ∈ G, (u : ZMod (seq (i+1))) = seq (j+1)) → G = ⊤

theorem restricted_of_failure {side : Side} {P : ℕ → Prop} {i : ℕ} (h : ¬ Generates side P i) :
    Restricted side P i := by
  unfold Generates at h
  push Not at h
  obtain ⟨G,hG,hproper⟩ := h
  let p := seq (i+1)
  let : Fact p.Prime := ⟨seq_nat_prime _⟩
  have hc : Fintype.card G < p-1 := by
    rw [← ZMod.card_units p]
    apply Fintype.card_lt_of_injective_not_surjective (fun u : G => u.val) Subtype.val_injective
    intro hs
    apply hproper
    apply top_unique
    intro u _
    obtain ⟨v,rfl⟩ := hs u
    exact v.property
  refine ⟨Fintype.card G,Fintype.card_pos,hc,fun j hij hj => ?_⟩
  obtain ⟨u,hu,he⟩ := hG j hij hj
  have hpow : (⟨u,hu⟩ : G)^Fintype.card G = 1 := pow_card_eq_one
  have hu' : u^Fintype.card G = 1 := by
    simpa only [Subgroup.coe_pow,Subgroup.coe_one] using
      congrArg (fun v : G => v.val) hpow
  rw [← he,← Units.val_pow_eq_pow_val,hu',Units.val_one]

/-- Every family loses at most a convergent reciprocal sum if one retains
only stages where the indicated members generate all nonzero residues. -/
theorem failures_summable (side : Side) (P : ℕ → Prop) :
    Summable (fun i => if P i ∧ ¬ Generates side P i then (1:ℝ) / seq (i+1) else 0) := by
  apply summable (side := side)
  intro i hi
  obtain ⟨e,he,he',hh⟩ := restricted_of_failure hi.2
  exact ⟨e,he,he',fun j hj h => hh j hj h.1⟩

/-- Retain only stages admitting generation from each side separately. -/
def both (P : ℕ → Prop) (i : ℕ) : Prop :=
  P i ∧ Generates .earlier P i ∧ Generates .later P i

/-- Reciprocal divergence survives any fixed number of repetitions. -/
theorem iterate_diverges {P : ℕ → Prop}
    (h : ¬ Summable (fun i => if P i then (1:ℝ) / seq (i+1) else 0)) (k : ℕ) :
    ¬ Summable (fun i => if both^[k] P i then (1:ℝ) / seq (i+1) else 0) := by
  induction k with
  | zero =>
    intro hs
    apply h
    exact hs.congr fun i => by by_cases hi : P i <;> simp [hi]
  | succ k ih =>
    let Q := both^[k] P
    rw [Function.iterate_succ_apply']
    intro hs
    apply ih
    refine Summable.of_nonneg_of_le (fun i => ?_) (fun i => ?_)
      ((hs.add (failures_summable .earlier Q)).add (failures_summable .later Q))
    · split <;> positivity
    by_cases hq : Q i
    · by_cases he : Generates .earlier Q i <;> by_cases hl : Generates .later Q i <;>
        simp [both,← show Q = both^[k] P from rfl,hq,he,hl]
    · simp [both,← show Q = both^[k] P from rfl,hq]

end MultiplierPowers
