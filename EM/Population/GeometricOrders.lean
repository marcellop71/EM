import EM.Population.GeometricDivisors

/-!
# Simple prime divisors at successive prime power lengths

At length m q^(k+1), exclude the preceding length m q^k and the Mersenne
number used by the persistent divisor test. For prime q every remaining
simple divisor r has exact order q^(k+1) for the base Eₙ^m modulo r.
If chosen while q is absent it forces a genuine choice modulo q.
The separate PF1 check bounds the product of these primes from below.
-/

open Finset Mullin EuclidClasses PowerPredecessor

namespace GeometricOrders

def simpleOutside (Y B : ℕ) :=
  Y.primeFactors.filter (fun r => ¬ r^2 ∣ Y ∧ ¬ r ∣ B)

def outsideProduct (Y B : ℕ) := ∏ r ∈ simpleOutside Y B, r

def fresh (n q k m : ℕ) :=
  simpleOutside ((prod n + 1)^(m*q^(k+1)) - 1)
    (((prod n + 1)^(m*q^k)-1) * (2^(m*q^(k+1))-1))

variable {r n q k m : ℕ}

theorem spec (hr : r ∈ fresh n q k m) :
    r.Prime ∧ r ∣ (prod n+1)^(m*q^(k+1))-1 ∧ ¬ r^2 ∣ (prod n+1)^(m*q^(k+1))-1 ∧
    ¬ r ∣ (prod n+1)^(m*q^k)-1 ∧ ¬ r ∣ 2^(m*q^(k+1))-1 := by
  obtain ⟨hp,hs,hh⟩ := mem_filter.mp hr
  obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hp
  exact ⟨hp,hd,hs,fun h => hh (dvd_mul_of_dvd_left h _),
    fun h => hh (dvd_mul_of_dvd_right h _)⟩

private theorem residue (n r j : ℕ) :
    r ∣ (prod n+1)^j-1 ↔ ((prod n+1 : ℕ) : ZMod r)^j = 1 := by
  rw [← Nat.modEq_iff_dvd' (show 1 ≤ (prod n+1)^j by exact pow_pos (Nat.succ_pos _) _),
    ← ZMod.natCast_eq_natCast_iff,Nat.cast_one,Nat.cast_pow,eq_comm]

theorem outside_bag (hr : r ∈ fresh n q k m) : ¬ r ∣ prod n := by
  intro hd
  apply (spec hr).2.2.2.1
  rw [residue, Nat.cast_add, Nat.cast_one, (ZMod.natCast_eq_zero_iff _ _).mpr hd,
    zero_add,one_pow]

theorem length_pos (hr : r ∈ fresh n q k m) : 0 < m*q^(k+1) := by
  by_contra! h
  have hh := (spec hr).2.2.2.2
  rw [Nat.eq_zero_of_le_zero h,pow_zero,Nat.sub_self] at hh
  exact hh (dvd_zero _)

/-- Lift the same difference in two ways. A simple occurrence forces
both a simple Fermat difference and a length prime to r. -/
theorem fermat (hr : r ∈ fresh n q k m) :
    padicValNat r ((prod n+1)^(r-1)-1) = 1 ∧ ¬ r ∣ m*q^(k+1) := by
  let d := m*q^(k+1)
  let E := prod n+1
  obtain ⟨hp,hd,hs,_⟩ := spec hr
  let : Fact r.Prime := ⟨hp⟩
  have h2 : r ≠ 2 := fun h => outside_bag hr (h.symm ▸ EuclidClasses.two_dvd_prod n)
  have he : 1 < E := by unfold E; have := prod_ge_two n; omega
  have hD : 0 < d := length_pos hr
  have hE := Nat.one_lt_pow hD.ne' he
  have hR : 0 < r-1 := by have := hp.two_le; omega
  have hu : (E : ZMod r) ≠ 0 := by
    intro hz
    have hh := (residue n _ _).mp hd
    change (E : ZMod r)^d = 1 at hh
    rw [hz,zero_pow hD.ne'] at hh
    exact zero_ne_one hh
  have hunit (j : ℕ) : ¬ r ∣ E^j := fun h =>
    hu ((ZMod.natCast_eq_zero_iff _ _).mpr (hp.dvd_of_dvd_pow h))
  have hf : r ∣ E^(r-1)-1 := (residue n _ _).mpr (ZMod.pow_card_sub_one_eq_one hu)
  have hl := padicValNat.pow_sub_pow (hp.odd_of_ne_two h2) hE hd (hunit d) hR.ne'
  have ht := Nat.one_lt_pow hR.ne' he
  have hh := padicValNat.pow_sub_pow (hp.odd_of_ne_two h2) ht hf (hunit _) hD.ne'
  have hnot : ¬ r ∣ r-1 := fun h => by have := Nat.le_of_dvd hR h; omega
  rw [one_pow,← pow_mul,padicValNat.eq_zero_of_not_dvd hnot,add_zero] at hl
  rw [one_pow,← pow_mul,Nat.mul_comm (r-1) d,hl] at hh
  have hpv := (dvd_iff_padicValNat_ne_zero (Nat.sub_pos_of_lt ht).ne').mp hf
  have hlt : padicValNat r (E^d-1) < 2 := by
    by_contra! h
    exact hs ((Nat.pow_dvd_pow r h).trans pow_padicValNat_dvd)
  change padicValNat r (E^(r-1)-1) = 1 ∧ ¬ r ∣ d
  rw [dvd_iff_padicValNat_ne_zero hD.ne']
  omega

theorem full_order (hq : q.Prime) (hr : r ∈ fresh n q k m) :
    orderOf (((prod n+1 : ℕ) : ZMod r)^m) = q^(k+1) := by
  let : Fact q.Prime := ⟨hq⟩
  have hh := spec hr
  apply orderOf_eq_prime_pow
  · rw [← pow_mul]
    exact mt (residue n r _).mpr hh.2.2.2.1
  rw [← pow_mul]
  exact (residue n r _).mp hh.2.1

theorem progression (hq : q.Prime) (hr : r ∈ fresh n q k m) : q^(k+1) ∣ r-1 := by
  let : Fact r.Prime := ⟨(spec hr).1⟩
  have hu : ((prod n+1 : ℕ) : ZMod r) ≠ 0 := by
    intro hz
    have hh := (residue n r _).mp (spec hr).2.1
    rw [hz,zero_pow (length_pos hr).ne'] at hh
    exact zero_ne_one hh
  rw [← full_order hq hr]
  exact orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one (pow_ne_zero m hu))

theorem disjoint (hq : q.Prime) (n : ℕ) {j k : ℕ} (hne : j ≠ k) :
    Disjoint (fresh n q j m) (fresh n q k m) := by
  apply Finset.disjoint_left.mpr
  intro r hj hk
  have hh := (full_order hq hj).symm.trans (full_order hq hk)
  exact hne (Nat.succ.inj ((pow_right_strictMono₀ hq.one_lt).injective hh))

/-- If selected, this factor fixes the entire accumulator modulo q^(k+1).
The alternative changes its residue even modulo q. -/
theorem selected (hq : q.Prime) (hr : r ∈ fresh n q k m) {i : ℕ}
    (hi : seq (i+1) = r) (ha : ¬ q ∣ prod i) :
    n < i ∧ prod (i+1) ≡ prod i [MOD q^(k+1)] ∧ Choice q i := by
  subst r
  have hd := progression hq hr
  have hm := (Nat.modEq_iff_dvd' (seq_nat_prime (i+1)).one_le).mpr hd
  refine ⟨?_,?_,choice_of_fixed_step hq ha ((dvd_pow_self _ (Nat.succ_ne_zero k)).trans hd)⟩
  · have hnot : ¬ i+1 ≤ n := fun h => outside_bag hr (seq_dvd_prod _ _ h)
    have hne : i ≠ n := by
      intro he
      subst i
      have hh := (residue n _ _).mp (spec hr).2.1
      let : Fact (seq (n+1)).Prime := ⟨seq_nat_prime _⟩
      rw [(ZMod.natCast_eq_zero_iff _ _).mpr (QuadraticStep.seq_succ_dvd_euclid n),
        zero_pow (length_pos hr).ne'] at hh
      exact zero_ne_one hh
    omega
  · rw [prod_succ]
    simpa using hm.symm.mul_left (prod i)

/-- If no later choice fixes the accumulator to this precision while
q remains absent, the entire set of primes is permanently missed. -/
theorem missed (hq : q.Prime) (ha : ∀ i, ¬ q ∣ prod i)
    (h : ∀ i > n, prod (i+1) ≡ prod i [MOD q^(k+1)] → ¬ Choice q i)
    (hr : r ∈ fresh n q k m) : ∀ j, seq j ≠ r := by
  rintro (_|i) hj
  · exact outside_bag hr (hj ▸ seq_dvd_prod 0 n (Nat.zero_le _))
  obtain ⟨hi,hm,hc⟩ := selected hq hr hj (ha i)
  exact h i hi hm hc

/-- For one prime, its size and its number of occurrences compensate.
If its order is c it costs at most c powers of B and occurs at most D/c
times. This also applies to any subset of the primes at each length. -/
private theorem repeated {B D : ℕ} (hB : 1 < B) (F : ℕ → Finset ℕ)
    (hd : ∀ i r, r ∈ F i → 1 < r ∧ r ∣ B^(i+1)-1)
    (hr : r ∈ (range D).biUnion F) :
    (∏ i ∈ range D, if r ∈ F i then r else 1) ≤ B^D := by
  let c := orderOf (B : ZMod r)
  have he (j : ℕ) : r ∣ B^j-1 ↔ (B : ZMod r)^j = 1 := by
    rw [← Nat.modEq_iff_dvd' (show 1 ≤ B^j from pow_pos (by omega : 0 < B) j),
      ← ZMod.natCast_eq_natCast_iff,Nat.cast_one,Nat.cast_pow,eq_comm]
  have hc (i : ℕ) (h : r ∈ F i) : c ∣ i+1 :=
    orderOf_dvd_of_pow_eq_one ((he _).mp (hd i r h).2)
  obtain ⟨j,_,hj⟩ := mem_biUnion.mp hr
  have hc' : 0 < c := Nat.pos_of_dvd_of_pos (hc j hj) (Nat.succ_pos _)
  have hu : r ≤ B^c := (Nat.le_of_dvd
    (Nat.sub_pos_of_lt (Nat.one_lt_pow hc'.ne' hB))
    ((he c).mpr (pow_orderOf_eq_one _))).trans (Nat.sub_le _ _)
  have hs : (range D).filter (fun i => r ∈ F i) ⊆ (range D).filter (fun i => c ∣ i+1) :=
    fun i hi => mem_filter.mpr ⟨(mem_filter.mp hi).1,hc i (mem_filter.mp hi).2⟩
  rw [← prod_filter,prod_const]
  calc
    _ ≤ r^(D/c) := Nat.pow_le_pow_right (hd j r hj).1.le
      ((card_le_card hs).trans_eq (Nat.card_multiples D c))
    _ ≤ (B^c)^(D/c) := Nat.pow_le_pow_left hu _
    _ ≤ B^D := by rw [← pow_mul]; exact Nat.pow_le_pow_right (by omega) (Nat.mul_div_le _ _)

/-- Count distinct factors without any assumption of independence
between lengths. -/
theorem count_distinct {B D : ℕ} (hB : 1 < B) (hD : 0 < D) (F : ℕ → Finset ℕ)
    (hd : ∀ i r, r ∈ F i → 1 < r ∧ r ∣ B^(i+1)-1)
    (hm : ∀ i, B^(i+1) ≤ (∏ r ∈ F i, r)^5) :
    D+1 ≤ 10 * ((range D).biUnion F).card := by
  let S := (range D).biUnion F
  have hs : (∏ i ∈ range D, ∏ r ∈ F i, r) ≤ (B^D)^S.card := by
    calc
      _ = ∏ i ∈ range D, ∏ r ∈ S, if r ∈ F i then r else 1 := by
        apply prod_congr rfl
        intro i hi
        have h : S.filter (fun r => r ∈ F i) = F i := by
          ext r
          exact ⟨fun h => (mem_filter.mp h).2,
            fun h => mem_filter.mpr ⟨mem_biUnion.mpr ⟨i,hi,h⟩,h⟩⟩
        rw [← prod_filter,h]
      _ ≤ ∏ _r ∈ S, B^D := by
        rw [prod_comm]
        exact Finset.prod_le_prod fun _ hr => repeated hB F hd hr
      _ = _ := by rw [prod_const]
  have hb : B^(∑ i ∈ range D, (i+1)) ≤ ((B^D)^S.card)^5 := by
    rw [← prod_pow_eq_pow_sum]
    refine le_trans (Finset.prod_le_prod (fun i _ => hm i)) ?_
    rw [prod_pow]
    exact Nat.pow_le_pow_left hs _
  rw [← pow_mul,← pow_mul] at hb
  have hex := (pow_right_strictMono₀ hB).le_iff_le.mp hb
  have ht : (∑ i ∈ range D, (i+1)) * 2 = D * (D+1) := by
    have ht' := sum_range_id_mul_two (D+1)
    rw [sum_range_succ', Nat.add_zero, Nat.add_sub_cancel, Nat.mul_comm (D+1)] at ht'
    exact ht'
  apply Nat.le_of_mul_le_mul_left _ hD
  rw [← ht]
  exact (Nat.mul_le_mul_right 2 hex).trans_eq (by change D * (S.card * 5) * 2 = D * (10*S.card); ring)

def pool (n q k D : ℕ) := (range D).biUnion (fun i => fresh n q k (i+1))

theorem pool_card (hq : q.Prime) {D : ℕ} (hD : 0 < D)
    (hm : ∀ m : ℕ, 0 < m → (prod n+1)^(m*q^(k+1)) ≤ (∏ r ∈ fresh n q k m, r)^5) :
    D+1 ≤ 10 * (pool n q k D).card := by
  have hB := Nat.one_lt_pow (pow_pos hq.pos (k+1)).ne'
    (show 1 < prod n+1 by have := prod_ge_two n; omega)
  apply count_distinct hB hD (fun i => fresh n q k (i+1))
  · intro i r hr
    rw [← pow_mul,Nat.mul_comm (q^(k+1))]
    exact ⟨(spec hr).1.one_lt,(spec hr).2.1⟩
  intro i
  rw [← pow_mul,Nat.mul_comm (q^(k+1))]
  exact hm (i+1) (Nat.succ_pos _)

/-- A size bound and a restriction on every possible occurrence in the orbit. -/
theorem pool_spec (hq : q.Prime) (ha : ∀ i, ¬ q ∣ prod i)
    {D : ℕ} (hr : r ∈ pool n q k D) :
    r.Prime ∧ q^(k+1) ∣ r-1 ∧ padicValNat r ((prod n+1)^(r-1)-1) = 1 ∧
    r < (prod n+1)^(D*q^(k+1)) ∧
    ((∀ j, seq j ≠ r) ∨ ∃ i > n, seq (i+1) = r ∧
      prod (i+1) ≡ prod i [MOD q^(k+1)] ∧ Choice q i) := by
  obtain ⟨j,hj,h⟩ := mem_biUnion.mp hr
  refine ⟨(spec h).1,progression hq h,(fermat h).1,?_,?_⟩
  · have hl := Nat.one_lt_pow (length_pos h).ne'
      (show 1 < prod n+1 by have := prod_ge_two n; omega)
    have hu := Nat.le_of_dvd (Nat.sub_pos_of_lt hl) (spec h).2.1
    exact lt_of_lt_of_le (Nat.lt_of_le_of_lt hu (Nat.sub_lt (by omega) (by decide)))
      (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.mul_le_mul_right _ (mem_range.mp hj)))
  by_cases hu : ∀ i, seq i ≠ r
  · exact .inl hu
  push Not at hu
  obtain ⟨(_|i),hi⟩ := hu
  · exact False.elim (outside_bag h (hi ▸ seq_dvd_prod 0 n (Nat.zero_le _)))
  obtain ⟨hi',hm,hc⟩ := selected hq h hi (ha i)
  exact .inr ⟨i,hi',hi,hm,hc⟩

open GeometricCore GeometricDivisors GeometricWindows

theorem excluded (hr : r ∈ fresh n q k m) (t : ℕ) :
    r ∉ remaining (m*q^(k+1)) t := by
  intro h
  exact (spec hr).2.2.2.2 (Nat.dvd_of_mem_primeFactors (mem_filter.mp h).1)

/-- Removing the length and powers of two preserves this simple divisor. -/
theorem simple_core (hr : r ∈ fresh n q k m) :
    r ∣ core (m*q^(k+1)) n ∧ ¬ r^2 ∣ core (m*q^(k+1)) n := by
  let d := m*q^(k+1)
  have hd : 0 < d := length_pos hr
  have hh := spec hr
  have hp := hh.1
  let : Fact r.Prime := ⟨hp⟩
  have h2 : r ≠ 2 := fun h => outside_bag hr (h.symm ▸ EuclidClasses.two_dvd_prod n)
  have hlen : ¬ r ∣ d := (fermat hr).2
  have he : (prod n+1)^d - 1 = series d n * prod n := by
    rw [← series_spec, Nat.add_sub_cancel]
  have hs : r ∣ series d n := by
    have h := hh.2.1
    rw [he] at h
    exact (hp.dvd_mul.mp h).resolve_right (outside_bag hr)
  have hn : core d n ≠ 0 := fun h => core_odd hd n (h ▸ dvd_zero 2)
  change r ∣ core d n ∧ ¬ r^2 ∣ core d n
  constructor
  · rw [dvd_iff_padicValNat_ne_zero hn,val_core h2 hd,padicValNat.eq_zero_of_not_dvd hlen,
      Nat.sub_zero]
    exact (dvd_iff_padicValNat_ne_zero (series_pos hd n).ne').mp hs
  · intro h
    apply hh.2.2.1
    rw [he]
    exact dvd_mul_of_dvd_left (h.trans (core_dvd_series d n)) _

end GeometricOrders
