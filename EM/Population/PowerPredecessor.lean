import EM.Population.SquareCofactor
import EM.Population.WeakErgodicity

/-!
# Perfect powers and the earlier prime choices

If P + 1 = b^ℓ with P squarefree and ℓ prime, then ℓ does not divide P.
Any prime r dividing P with r-1 also dividing P must therefore divide b-1.
On the greedy orbit, this applies to every earlier multiplier selected at
a prime-power stage.

See `docs/analysis/power_predecessor_2026-12-18.md` for the argument and scope.
-/

open Finset Mullin EuclidClasses QuadraticStep HeadDynamics AutonomousBranch

namespace PowerPredecessor

/-- A prime exponent cannot occur in the squarefree predecessor. -/
theorem exponent_absent {P b ℓ : ℕ} (hP : Squarefree P) (hl : ℓ.Prime)
    (he : P+1 = b^ℓ) : ¬ ℓ ∣ P := by
  intro hd
  let : Fact ℓ.Prime := ⟨hl⟩
  have hb : (b : ZMod ℓ) = 1 := by
    rw [← ZMod.pow_card (b : ZMod ℓ), ← Nat.cast_pow, ← he, Nat.cast_add, Nat.cast_one,
      (ZMod.natCast_eq_zero_iff _ _).mpr hd, zero_add]
  have h1 : (ℓ : ℤ) ∣ (b : ℤ) - 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [hb, sub_self]
  have h2 : (ℓ : ℤ) ∣ ∑ i ∈ range ℓ, (b : ℤ)^i * 1^(ℓ-1-i) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp [hb]
  have hs := mul_dvd_mul h2 h1
  rw [geom_sum₂_mul, one_pow, ← Nat.cast_pow, ← he, Nat.cast_add, Nat.cast_one,
    add_sub_cancel_right] at hs
  exact Nat.squarefree_iff_prime_squarefree.mp hP ℓ hl (by exact_mod_cast hs)

/-- For r dividing P, either b is one modulo r or its order is ℓ. -/
theorem order_alternative {P b ℓ r : ℕ} (hl : ℓ.Prime) (he : P+1 = b^ℓ)
    (hr : r.Prime) (hd : r ∣ P) : r ∣ b-1 ∨ ℓ ∣ r-1 := by
  let : Fact ℓ.Prime := ⟨hl⟩
  let : Fact r.Prime := ⟨hr⟩
  have hb : (b : ZMod r)^ℓ = 1 := by
    rw [← Nat.cast_pow, ← he, Nat.cast_add, Nat.cast_one,
      (ZMod.natCast_eq_zero_iff _ _).mpr hd, zero_add]
  by_cases h : (b : ZMod r) = 1
  · have hb1 : 1 ≤ b := by
      by_contra! h0
      rw [show b = 0 by omega, zero_pow hl.ne_zero] at he
      omega
    left
    rw [← Nat.modEq_iff_dvd' hb1, ← ZMod.natCast_eq_natCast_iff, Nat.cast_one, h]
  · have hn : (b : ZMod r) ≠ 0 := by
      intro hz
      rw [hz, zero_pow hl.ne_zero] at hb
      exact zero_ne_one hb
    right
    rw [← orderOf_eq_prime hb h]
    exact orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hn)

/-- The case in which r-1 divides the accumulator. -/
theorem forced_divisor {P b ℓ r : ℕ} (hP : Squarefree P) (hl : ℓ.Prime)
    (he : P+1 = b^ℓ) (hr : r.Prime) (hd : r ∣ P) (hr1 : r-1 ∣ P) : r ∣ b-1 :=
  (order_alternative hl he hr hd).resolve_right
    (fun h => exponent_absent hP hl he (h.trans hr1))

/-- The selected prime is the base of a prime-power Euclid number. -/
theorem as_power {n : ℕ} (h : IsPrimePow (prod n + 1)) :
    ∃ k : ℕ, 0 < k ∧ prod n + 1 = seq (n+1)^k := by
  obtain ⟨p,k,hp,hk,he⟩ := (isPrimePow_nat_iff _).mp h
  have hd := seq_succ_dvd_euclid n
  rw [← he] at hd
  have heq : seq (n+1) = p :=
    (hp.eq_one_or_self_of_dvd _ ((seq_nat_prime _).dvd_of_dvd_pow hd)).resolve_left
      (seq_nat_prime _).ne_one
  exact ⟨k,hk,by rw [heq,he]⟩

theorem predecessor_dvd {i : ℕ} (hi : IsPrimePow (prod i + 1)) :
    seq (i+1)-1 ∣ prod i := by
  obtain ⟨k, _, he⟩ := as_power hi
  have h := Nat.sub_dvd_pow_sub_pow (seq (i+1)) 1 k
  rwa [one_pow, ← he, Nat.add_sub_cancel] at h

/-- The exponent is an actual prime missing at this stage. -/
theorem head_le_exponent {n b ℓ : ℕ} (hl : ℓ.Prime) (he : prod n + 1 = b^ℓ) :
    head n ≤ ℓ := by
  refine head_le ⟨hl, ?_⟩
  rintro ⟨i,hi,h⟩
  exact exponent_absent (prod_squarefree n) hl he (h ▸ seq_dvd_prod i n hi)

/-- Every earlier prime-power selection divides the base minus one. -/
theorem earlier_dvd {i n b ℓ : ℕ} (hl : ℓ.Prime) (he : prod n + 1 = b^ℓ)
    (hi : i < n) (hp : IsPrimePow (prod i + 1)) : seq (i+1) ∣ b-1 :=
  forced_divisor (prod_squarefree n) hl he (seq_nat_prime _) (seq_dvd_prod _ _ hi)
    ((predecessor_dvd hp).trans (HeadDynamics.prod_dvd_prod_of_le hi.le))

/-- This works simultaneously for arbitrary sets of earlier prime-power steps. -/
theorem earlier_product_dvd {n b ℓ : ℕ} (hl : ℓ.Prime) (he : prod n + 1 = b^ℓ)
    (S : Finset ℕ) (hs : ∀ i ∈ S, i < n ∧ IsPrimePow (prod i + 1)) :
    (∏ i ∈ S, seq (i+1)) ∣ b-1 := by
  refine prod_dvd_of_isRelPrime ?_ (fun i hi => earlier_dvd hl he (hs i hi).1 (hs i hi).2)
  intro i _ j _ hne
  exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (seq_nat_prime _)
    (seq_nat_prime _)).mpr (fun h => hne (Nat.succ.inj (seq_injective _ _ h))))

private theorem base_gt_one {n b ℓ : ℕ} (_hl : ℓ.Prime) (he : prod n + 1 = b^ℓ) :
    1 < b := by
  by_contra! h
  have hh := Nat.pow_le_pow_left h ℓ
  rw [one_pow, ← he] at hh
  have := prod_ge_two n
  omega

/-- After a prime stage the next Euclid number cannot be a proper power.
Only the prime exponent case is needed, since any exponent >1 has a prime divisor. -/
theorem no_power_after_prime {n b ℓ : ℕ} (hp : (prod n + 1).Prime) (hl : ℓ.Prime)
    (he : prod (n+1) + 1 = b^ℓ) : False := by
  have hr := Nat.le_of_dvd (show 0 < b-1 by have := base_gt_one hl he; omega)
    (earlier_dvd hl he (Nat.lt_succ_self n) hp.isPrimePow)
  have heq : seq (n+1) = prod n+1 := by rw [seq_succ,euclid_minFac_self_of_prime hp]
  rw [prod_succ] at he
  have h2 := Nat.pow_le_pow_right (by omega : 0 < b) hl.two_le
  nlinarith [show prod n + 1 < b by omega]

/-- Selection r with ℓ dividing r-1 while ℓ is absent at n certifies an
earlier stage with at least two distinct prime divisors. -/
theorem branch_of_order {n i b ℓ : ℕ} (hl : ℓ.Prime) (he : prod n + 1 = b^ℓ)
    (hi : i < n) (ho : ℓ ∣ seq (i+1)-1) : (prod i + 1).primeFactors.Nontrivial := by
  apply (Nat.not_isPrimePow_iff_nontrivial_of_two_le
    (by have := prod_ge_two i; omega : 2 ≤ prod i + 1)).mp
  intro hp
  exact exponent_absent (prod_squarefree n) hl he
    ((ho.trans (predecessor_dvd hp)).trans (HeadDynamics.prod_dvd_prod_of_le hi.le))

/-- The selected primes whose predecessor is divisible by ℓ. -/
def witnesses (n ℓ : ℕ) : Finset ℕ :=
  (range n).filter fun i => ℓ ∣ seq (i+1)-1

theorem witness_branch {n i b ℓ : ℕ} (hl : ℓ.Prime) (he : prod n + 1 = b^ℓ)
    (hi : i ∈ witnesses n ℓ) : (prod i + 1).primeFactors.Nontrivial :=
  branch_of_order hl he (mem_range.mp (mem_filter.mp hi).1) (mem_filter.mp hi).2

private theorem product_eq (n : ℕ) : 2 * ∏ i ∈ range n, seq (i+1) = prod n := by
  induction n with
  | zero => simp [prod_zero]
  | succ n ih => rw [prod_range_succ, ← mul_assoc, ih, prod_succ]

/-- The product of all remaining factors, including the seed 2, divides b-1. -/
theorem other_product_dvd {n b ℓ : ℕ} (hl : ℓ.Prime) (he : prod n + 1 = b^ℓ) :
    2 * ∏ i ∈ range n \ witnesses n ℓ, seq (i+1) ∣ b-1 := by
  have h2 : 2 ∣ b-1 := forced_divisor (prod_squarefree n) hl he Nat.prime_two
    (EuclidClasses.two_dvd_prod n) (by simp)
  have hd : (∏ i ∈ range n \ witnesses n ℓ, seq (i+1)) ∣ b-1 := by
    refine prod_dvd_of_isRelPrime ?_ ?_
    · intro i _ j _ hne
      exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (seq_nat_prime _)
        (seq_nat_prime _)).mpr (fun h => hne (Nat.succ.inj (seq_injective _ _ h))))
    · intro i hi
      obtain ⟨hir,hno⟩ := mem_sdiff.mp hi
      exact (order_alternative hl he (seq_nat_prime _) (seq_dvd_prod _ _ (mem_range.mp hir)))
        |>.resolve_right (fun h => hno (mem_filter.mpr ⟨hir,h⟩))
  have hc : Nat.Coprime 2 (∏ i ∈ range n \ witnesses n ℓ, seq (i+1)) := by
    apply Nat.coprime_prod_right_iff.mpr
    intro i _
    apply (Nat.coprime_primes Nat.prime_two (seq_nat_prime _)).mpr
    intro h
    have := seq_injective 0 (i+1) (seq_zero.trans h)
    omega
  exact hc.mul_dvd_of_dvd_of_dvd h2 hd

/-- At a perfect power, the earlier witnesses alone have product exceeding
b^(ℓ-1). In particular they carry more than half of log(P_n+1). -/
theorem witness_product_gt {n b ℓ : ℕ} (hl : ℓ.Prime) (he : prod n + 1 = b^ℓ) :
    b^(ℓ-1) < ∏ i ∈ witnesses n ℓ, seq (i+1) := by
  have hb := base_gt_one hl he
  have hd := Nat.le_of_dvd (by omega : 0 < b-1) (other_product_dvd hl he)
  have hw : witnesses n ℓ ⊆ range n := filter_subset _ _
  have hid := product_eq n
  rw [← prod_sdiff hw, ← mul_assoc] at hid
  by_contra! h
  have hh := Nat.mul_le_mul hd h
  rw [hid] at hh
  have hl2 := hl.two_le
  have heq : b^ℓ = b^(ℓ-1)*b := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  have hbig := Nat.le_self_pow (by omega : ℓ-1 ≠ 0) b
  rw [Nat.sub_mul,one_mul] at hh
  rw [mul_comm b, ← heq, ← he] at hh
  have := prod_ge_two n
  omega

/-- Extract a prime exponent from any nonprime prime power. -/
theorem extract_exponent {n : ℕ} (h : IsPrimePow (prod n + 1))
    (hcomp : ¬ (prod n + 1).Prime) : ∃ b ℓ : ℕ, ℓ.Prime ∧ prod n+1 = b^ℓ := by
  obtain ⟨k, _, he⟩ := as_power h
  have hk : k ≠ 1 := by
    intro hk
    rw [hk,pow_one] at he
    exact hcomp (he.symm ▸ seq_nat_prime (n+1))
  obtain ⟨ℓ,hl,t,ht⟩ := Nat.exists_prime_and_dvd hk
  exact ⟨seq (n+1)^t,ℓ,hl,by rw [he,ht,Nat.mul_comm ℓ t,pow_mul]⟩

/-- A proper power at a large accumulator forces a branching stage in
the recent past, measured by the square of the old accumulator. -/
theorem recent_branch {n b ℓ N : ℕ} (hl : ℓ.Prime) (he : prod n + 1 = b^ℓ)
    (hsize : prod N ^ 2 ≤ prod n + 1) :
    ∃ i, N ≤ i ∧ i < n ∧ ℓ ∣ seq (i+1)-1 ∧ (prod i + 1).primeFactors.Nontrivial := by
  have hh : ¬ witnesses n ℓ ⊆ range N := by
    intro hsub
    have hu : (∏ i ∈ witnesses n ℓ, seq (i+1)) ≤ ∏ i ∈ range N, seq (i+1) :=
      prod_le_prod_of_subset_of_one_le hsub (fun i _ _ => (seq_nat_prime _).one_le)
    have hlt : b^(ℓ-1) < prod N :=
      (witness_product_gt hl he).trans_le (hu.trans (by have := product_eq N; omega))
    have hle : b^ℓ ≤ (b^(ℓ-1))^2 := by
      rw [← pow_mul]
      exact Nat.pow_le_pow_right (base_gt_one hl he).le (by have := hl.two_le; omega)
    rw [he] at hsize
    exact (hsize.trans hle).not_gt (Nat.pow_lt_pow_left hlt (by decide))
  obtain ⟨i,hi,hiN⟩ := not_subset.mp hh
  exact ⟨i, le_of_not_gt (mt mem_range.mpr hiN), mem_range.mp (mem_filter.mp hi).1,
    (mem_filter.mp hi).2, witness_branch hl he hi⟩

/-- Unconditionally, infinitely many composites are equivalent to infinitely
many Euclid numbers with two distinct prime factors. -/
theorem branching_iff :
    InfinitelyManyComposite ↔ ∀ N, ∃ n ≥ N, (prod n + 1).primeFactors.Nontrivial := by
  constructor
  · intro hc N
    obtain ⟨n,hn,hcomp⟩ := hc (max N (prod N ^ 2))
    have hlarge : prod N ^ 2 ≤ prod n + 1 := by
      have := CompositeFloor.two_pow_le_prod n
      have := Nat.lt_two_pow_self (n := n+1)
      omega
    by_cases h : IsPrimePow (prod n + 1)
    · obtain ⟨b,ℓ,hl,he⟩ := extract_exponent h hcomp
      obtain ⟨i,hi,_,_,hb⟩ := recent_branch hl he hlarge
      exact ⟨i,hi,hb⟩
    exact ⟨n,by omega,(Nat.not_isPrimePow_iff_nontrivial_of_two_le
      (by have := prod_ge_two n; omega : 2 ≤ prod n + 1)).mp h⟩
  · intro hb N
    obtain ⟨n,hn,h⟩ := hb N
    exact ⟨n,hn,fun hp => (Nat.not_isPrimePow_iff_nontrivial_of_two_le
      hp.two_le).mpr h hp.isPrimePow⟩


/-- The selected prime is 1 modulo q, and an available larger factor is
neither zero nor one modulo q. -/
def Choice (q i : ℕ) : Prop :=
  (seq (i+1) : ZMod q) = 1 ∧ ∃ t : ℕ, t.Prime ∧ t ∣ prod i+1 ∧
    seq (i+1) < t ∧ (t : ZMod q) ≠ 0 ∧ (t : ZMod q) ≠ 1

private theorem product_one {q : ℕ} (L : List ℕ)
    (h : ∀ t ∈ L, (t : ZMod q) = 1) : (L.prod : ZMod q) = 1 := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.prod_cons, Nat.cast_mul, h a List.mem_cons_self,
      ih (fun t ht => h t (List.mem_cons_of_mem _ ht)), one_mul]

/-- At any prime still outside the bag, choosing a multiplier congruent
to one forces a second, genuinely different residue at the same stage. -/
theorem choice_of_fixed_step {q i : ℕ} (hq : q.Prime) (ha : ¬ q ∣ prod i)
    (hs : q ∣ seq (i+1)-1) : Choice q i := by
  have hp := seq_nat_prime (i+1)
  have he : (seq (i+1) : ZMod q) = 1 := by
    rw [← Nat.modEq_iff_dvd' hp.one_le, ← ZMod.natCast_eq_natCast_iff, Nat.cast_one] at hs
    exact hs.symm
  have hqsmall := Nat.le_of_dvd (show 0 < seq (i+1)-1 by have := hp.two_le; omega) hs
  have hw : ∃ t ∈ (prod i + 1).primeFactorsList, (t : ZMod q) ≠ 1 := by
    by_contra! h
    have hh := product_one _ h
    rw [Nat.prod_primeFactorsList (by omega), Nat.cast_add, Nat.cast_one] at hh
    exact ha ((ZMod.natCast_eq_zero_iff _ _).mp (add_right_cancel
      (hh.trans (zero_add _).symm)))
  obtain ⟨t,ht,ht1⟩ := hw
  have htpr := Nat.prime_of_mem_primeFactorsList ht
  have hd := Nat.dvd_of_mem_primeFactorsList ht
  have htge : seq (i+1) ≤ t := by
    rw [seq_succ]
    exact Euclid.minFac_min' _ _ (by have := prod_ge_two i; omega) htpr.two_le hd
  refine ⟨he,t,htpr,hd,lt_of_le_of_ne htge (fun h => ht1 (h ▸ he)),?_,ht1⟩
  intro hz
  have := (Nat.prime_dvd_prime_iff_eq hq htpr).mp ((ZMod.natCast_eq_zero_iff _ _).mp hz)
  have := hp.two_le
  omega

/-- All the witnesses to a perfect power give distinct choices modulo
one and the same missing prime, the exponent itself. -/
theorem witness_choice {n i b ℓ : ℕ} (hl : ℓ.Prime) (he : prod n + 1 = b^ℓ)
    (hi : i ∈ witnesses n ℓ) : Choice ℓ i := by
  obtain ⟨hit,hd⟩ := mem_filter.mp hi
  exact choice_of_fixed_step hl (fun h => exponent_absent (prod_squarefree n) hl he
    (h.trans (HeadDynamics.prod_dvd_prod_of_le (mem_range.mp hit).le))) hd


/-- The factor left after removing all witness multipliers. -/
private def rest (n ℓ : ℕ) := 2 * ∏ i ∈ (range n).filter
    (fun j => ¬ ℓ ∣ seq (j+1)-1), seq (i+1)

private theorem square_bound {i ℓ : ℕ} (h : Choice ℓ i) :
    seq (i+1)^2 ≤ prod i := by
  obtain ⟨_,t,ht,hd,hlt,_⟩ := h
  have hp := seq_nat_prime (i+1)
  have hc := (Nat.coprime_primes hp ht).mpr hlt.ne
  have hdiv := hc.mul_dvd_of_dvd_of_dvd (seq_succ_dvd_euclid i) hd
  have hle := Nat.le_of_dvd (Nat.succ_pos _) hdiv
  have hh := Nat.mul_lt_mul_of_pos_left hlt hp.pos
  rw [sq]
  omega

/-- Adding an ordinary multiplier increases both products by the same
factor. Adding a witness increases log P by a factor at most 3/2. -/
private theorem growth (n ℓ : ℕ) (hw : ∀ i ∈ witnesses n ℓ, Choice ℓ i) :
    (prod n)^(2^(witnesses n ℓ).card) ≤ (rest n ℓ)^(3^(witnesses n ℓ).card) := by
  induction n with
  | zero => simp [witnesses, rest, prod_zero]
  | succ n ih =>
    have hsub : witnesses n ℓ ⊆ witnesses (n+1) ℓ :=
      filter_subset_filter _ (range_mono (Nat.le_succ n))
    have hb := ih (fun i hi => hw i (hsub hi))
    have hn : n ∉ witnesses n ℓ := by simp [witnesses]
    by_cases h : ℓ ∣ seq (n+1)-1
    · have hstep : witnesses (n+1) ℓ = insert n (witnesses n ℓ) := by
        simp [witnesses, range_add_one, filter_insert, h]
      have hrest : rest (n+1) ℓ = rest n ℓ := by
        simp [rest, range_add_one, filter_insert, h]
      have hsq := square_bound (hw n (by rw [hstep]; exact mem_insert_self _ _))
      have hc : prod (n+1)^2 ≤ prod n^3 := by
        rw [prod_succ,mul_pow,show prod n^3 = prod n^2 * prod n from pow_succ _ _]
        exact Nat.mul_le_mul_left _ hsq
      rw [hstep,card_insert_of_notMem hn,hrest, pow_succ 2, pow_succ 3,
        mul_comm _ 2, pow_mul, pow_mul]
      exact (Nat.pow_le_pow_left hc _).trans (by
        rw [← pow_mul, mul_comm 3, pow_mul]
        exact Nat.pow_le_pow_left hb 3)
    · have hstep : witnesses (n+1) ℓ = witnesses n ℓ := by
        simp [witnesses, range_add_one, filter_insert, h]
      have hrest : rest (n+1) ℓ = rest n ℓ * seq (n+1) := by
        simp [rest, range_add_one, filter_insert, h, prod_insert, mul_left_comm,
          mul_comm]
      rw [hstep, hrest,prod_succ, mul_pow, mul_pow]
      exact Nat.mul_le_mul hb (Nat.pow_le_pow_right (seq_nat_prime _).pos
        (Nat.pow_le_pow_left (by decide : 2 ≤ 3) _))

/-- The number k of stages with distinct choices satisfies ℓ ≤ (3/2)^k. -/
theorem exponent_bound {n b ℓ : ℕ} (hl : ℓ.Prime) (he : prod n + 1 = b^ℓ) :
    ℓ * 2^(witnesses n ℓ).card ≤ 3^(witnesses n ℓ).card := by
  have hh := growth n ℓ (fun _ hi => witness_choice hl he hi)
  have hd : rest n ℓ ∣ b-1 := by
    have hs : range n \ witnesses n ℓ = (range n).filter
        (fun j => ¬ ℓ ∣ seq (j+1)-1) := by
      ext i
      simp [witnesses]; tauto
    have := other_product_dvd hl he
    rwa [hs] at this
  have hb := base_gt_one hl he
  have hb2 : 1 < b-1 := by
    have h2 := forced_divisor (prod_squarefree n) hl he Nat.prime_two
      (EuclidClasses.two_dvd_prod n) (by simp)
    omega
  have hle := Nat.le_of_dvd (by omega : 0 < b-1) hd
  have hpow : (b-1)^ℓ ≤ prod n := by
    have := Nat.pow_lt_pow_left (by omega : b-1 < b) hl.ne_zero
    omega
  by_contra! h
  have hlt := Nat.pow_lt_pow_right hb2 h
  rw [pow_mul (b-1) ℓ] at hlt
  exact hlt.not_ge ((Nat.pow_le_pow_left hpow _).trans
    (hh.trans (Nat.pow_le_pow_left hle _)))

/-- Every proper power needs at least four distinct earlier stages at
which the greedy multiplier fixes the exponent coordinate but a larger
available prime would change it. -/
theorem four_witnesses {n b ℓ : ℕ} (hl : ℓ.Prime) (he : prod n + 1 = b^ℓ) :
    4 ≤ (witnesses n ℓ).card := by
  have h₂ := hl.two_le
  have hlt := exponent_bound hl he
  have hn : 1 ≤ n := by
    by_contra! h
    obtain rfl : n = 0 := by omega
    simp [witnesses] at hlt
    omega
  have hne := exponent_absent (prod_squarefree n) hl he
  have h₃ : ℓ ≠ 3 := fun h => hne (h.symm ▸ three_dvd_prod hn)
  have h₂' : ℓ ≠ 2 := fun h => hne (h.symm ▸ EuclidClasses.two_dvd_prod n)
  have h₄ : ℓ ≠ 4 := fun h => (by decide : ¬ Nat.Prime 4) (h ▸ hl)
  by_contra! h
  interval_cases (witnesses n ℓ).card <;> norm_num at hlt <;> omega


/-- The first two multipliers cannot be witnesses, so the four-witness
bound puts every power far enough along that 2,3,5,7 are already in the bag. -/
theorem exponent_ge_eleven {n b ℓ : ℕ} (hl : ℓ.Prime) (he : prod n + 1 = b^ℓ) :
    11 ≤ ℓ := by
  have hn := four_witnesses hl he
  have hne := exponent_absent (prod_squarefree n) hl he
  have hl2 := hl.two_le
  have h2 : ℓ ≠ 2 := fun h => hne (h.symm ▸ EuclidClasses.two_dvd_prod n)
  have hn4 : 4 ≤ n := hn.trans (by
    simpa using card_le_card (show witnesses n ℓ ⊆ range n from filter_subset _ _))
  have h3 : ℓ ≠ 3 := fun h => hne (h.symm ▸ three_dvd_prod (by omega : 1 ≤ n))
  have hsub : witnesses n ℓ ⊆ Ico 2 n := by
    intro i hi
    obtain ⟨hit,hd⟩ := mem_filter.mp hi
    refine mem_Ico.mpr ⟨?_,mem_range.mp hit⟩
    by_contra! h
    interval_cases i
    · rw [seq_one] at hd
      have := Nat.le_of_dvd (by decide : 0 < 3-1) hd
      omega
    · rw [seq_two] at hd
      change ℓ ∣ 2*3 at hd
      rcases hl.dvd_mul.mp hd with h|h
      · exact h2 ((Nat.prime_dvd_prime_iff_eq hl Nat.prime_two).mp h)
      · exact h3 ((Nat.prime_dvd_prime_iff_eq hl Nat.prime_three).mp h)
  have hcard := hn.trans (card_le_card hsub)
  rw [Nat.card_Ico] at hcard
  have h5 : ℓ ≠ 5 := by
    intro h
    apply hne
    rw [h, ← seq_six]
    exact seq_dvd_prod _ _ (by omega)
  have h7 : ℓ ≠ 7 := by
    intro h
    apply hne
    rw [h, ← seq_two]
    exact seq_dvd_prod _ _ (by omega)
  by_contra! h
  interval_cases ℓ <;> first | omega | exact absurd hl (by decide)

/-- A proper power requires at least six earlier choices of different
residues modulo the same missing prime. -/
theorem six_witnesses {n b ℓ : ℕ} (hl : ℓ.Prime) (he : prod n + 1 = b^ℓ) :
    6 ≤ (witnesses n ℓ).card := by
  have := exponent_ge_eleven hl he
  have hlt := exponent_bound hl he
  have := four_witnesses hl he
  by_contra! h
  interval_cases (witnesses n ℓ).card <;> norm_num at hlt <;> omega

end PowerPredecessor
