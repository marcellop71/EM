import EM.Population.MutualWindows

/-!
# Larger discarded factors at a repeat

A linked earlier prime gives an order-r test. Unless r divides the
multiplicity of the selected factor, a larger factor must fail the
same test with multiplicity nonzero modulo r. If no larger factor
has such multiplicity then the entire candidate is an r-th power.
-/

open Finset Mullin EuclidClasses GapEndpoints MutualWindows PredecessorSieve
open WindowEscape (byPrime segment product)
open scoped Classical

noncomputable section
namespace RepeatFactors

variable {i j r b s : ℕ}

def passed (r j s : ℕ) : Prop :=
  s.Prime ∧ q j < s ∧ s ∣ prod j + 1 ∧ ¬r ∣ (prod j + 1).factorization s

def supplied (r j : ℕ) := ∃ s, passed r j s

def power (r j : ℕ) := ∃ x : ℕ, prod j + 1 = x^r

private theorem member (j : ℕ) : q j ∈ (prod j+1).primeFactors :=
  Nat.mem_primeFactors.mpr ⟨seq_nat_prime _,QuadraticStep.seq_succ_dvd_euclid j,Nat.succ_ne_zero _⟩

private theorem next_prime (hs : s ∈ (prod j+1).primeFactors.erase (q j)) :
    s.Prime ∧ q j < s ∧ s ∣ prod j + 1 := by
  obtain ⟨hne,hs⟩ := mem_erase.mp hs
  obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hs
  have hl : q j ≤ s := by
    rw [q,seq_succ]
    exact Euclid.minFac_min' _ _ (by have := prod_ge_two j; omega) hp.two_le hd
  exact ⟨hp,lt_of_le_of_ne hl hne.symm,hd⟩

private theorem projection_order (hr : r.Prime) (hi : q i ≡ 1 [MOD r]) {x : ℕ}
    (hu : ¬q i ∣ x) (hx : project r i x ≠ 1) : orderOf (project r i x) = r := by
  let : Fact r.Prime := ⟨hr⟩
  let : Fact (q i).Prime := ⟨seq_nat_prime _⟩
  have hd := (Nat.modEq_iff_dvd' (seq_nat_prime (i+1)).one_lt.le).mp hi.symm
  apply orderOf_eq_prime _ hx
  rw [project,← pow_mul,Nat.div_mul_cancel hd]
  exact ZMod.pow_card_sub_one_eq_one ((ZMod.natCast_eq_zero_iff _ _).not.mpr hu)

/-- A different larger factor can serve at each earlier prime. -/
theorem witness (hr : r.Prime) (hi : q i ≡ 1 [MOD r]) (h : i < j)
    (hl : linked r i j) (hv : ¬r ∣ (prod j+1).factorization (q j)) :
    ∃ s, passed r j s ∧ project r i s ≠ 1 := by
  let E := prod j + 1
  let S := E.primeFactors.erase (q j)
  have hunit (x : ℕ) (hx : x ∣ E) : ¬q i ∣ x := by
    intro hd
    exact (seq_nat_prime (i+1)).not_dvd_one
      ((Nat.dvd_add_right (seq_dvd_prod (i+1) j h)).mp (hd.trans hx))
  have ho := projection_order hr hi (hunit (q j) (QuadraticStep.seq_succ_dvd_euclid j)) hl.1
  by_contra hn
  have hrest : ∏ s ∈ S, (project r i s)^(E.factorization s) = 1 := by
    refine prod_eq_one fun s hs => ?_
    obtain ⟨hp,hq,hd⟩ := next_prime hs
    by_cases he : project r i s = 1
    · simp [he]
    rw [← orderOf_dvd_iff_pow_eq_one,projection_order hr hi (hunit s hd) he]
    exact by_contra fun hbad => hn ⟨s,⟨hp,hq,hd,hbad⟩,he⟩
  have he : ∏ s ∈ E.primeFactors, (project r i s)^(E.factorization s) = 1 := by
    unfold project
    simp_rw [← pow_mul,mul_comm ((q i-1)/r),pow_mul]
    rw [Finset.prod_pow]
    simp_rw [← Nat.cast_pow (α := ZMod (q i))]
    rw [← Nat.cast_prod]
    · rw [← Nat.prod_primeFactors_pow_factorization (show E ≠ 0 from Nat.succ_ne_zero _)]
      unfold E
      rw [Nat.cast_add,(ZMod.natCast_eq_zero_iff _ _).mpr (seq_dvd_prod _ _ h),
        zero_add,Nat.cast_one,one_pow]
  rw [← mul_prod_erase _ _ (member j),hrest,mul_one] at he
  exact hv (ho ▸ orderOf_dvd_of_pow_eq_one he)

theorem power_of_no_supply (hr : r.Prime) (hi : q i ≡ 1 [MOD r]) (h : i < j)
    (hl : linked r i j) (hn : ¬supplied r j) : power r j := by
  let E := prod j + 1
  have hall (s : ℕ) (hs : s ∈ E.primeFactors) : r ∣ E.factorization s := by
    by_cases he : s = q j
    · subst s
      by_contra hv
      obtain ⟨t,ht,_⟩ := witness hr hi h hl hv
      exact hn ⟨t,ht⟩
    obtain ⟨hp,hq,hd⟩ := next_prime (mem_erase.mpr ⟨he,hs⟩)
    exact by_contra fun hu => hn ⟨s,hp,hq,hd,hu⟩
  refine ⟨∏ s ∈ E.primeFactors, s^(E.factorization s/r),?_⟩
  rw [← Finset.prod_pow]
  refine (Nat.prod_primeFactors_pow_factorization (show E ≠ 0 from Nat.succ_ne_zero _)).trans ?_
  exact prod_congr rfl fun s hs => by rw [← pow_mul,Nat.div_mul_cancel (hall s hs)]

/-- For all but a family of finite reciprocal sum, a selected prime
in 1 mod r needs a larger factor of multiplicity nonzero mod r, unless
the whole candidate is an r-th power. The shape is unrestricted. -/
theorem exceptional (hr : r.Prime) (hl : 11 ≤ r) :
    Summable (fun j => if q j ≡ 1 [MOD r] ∧ ¬supplied r j ∧ ¬power r j
      then (1:ℝ)/q j else 0) := by
  let P (i : ℕ) := q i ≡ 1 [MOD r]
  have hs := exceptions hl (P := P) (fun _ h => h) (R := fun j i => i < j)
    (fun _ _ h => lt_or_gt_of_ne h.symm)
  refine Summable.of_nonneg_of_le (fun _ => by split <;> positivity) (fun t => ?_) hs
  by_cases h : q t ≡ 1 [MOD r] ∧ ¬supplied r t ∧ ¬power r t
  · have hh : ¬many P (fun j i => i < j) r t := by
      rintro ⟨S,hc,hS⟩
      obtain ⟨i,hi⟩ := card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) hc)
      obtain ⟨hp,_,_,ht,hlink⟩ := hS i hi
      exact h.2.2 (power_of_no_supply hr hp ht (linked_symm hlink) h.2.1)
    rw [ite_eq_left h,ite_eq_left (And.intro (show P t from h.1) hh)]
  rw [ite_eq_right h]
  split <;> positivity

theorem absent (hr : r.Prime) (hp : power r j) : ¬r ∣ prod j := by
  obtain ⟨x,hx⟩ := hp
  exact PowerPredecessor.exponent_absent (prod_squarefree j) hr hx

theorem captured (hr : r.Prime) (hl : 11 ≤ r) (hc : r ∈ Set.range seq) :
    Summable (fun j => if q j ≡ 1 [MOD r] ∧ ¬supplied r j then (1:ℝ)/q j else 0) := by
  obtain ⟨k,hk⟩ := hc
  apply (summable_nat_add_iff (k := k)).mp
  apply ((summable_nat_add_iff (k := k)).mpr (exceptional hr hl)).congr
  intro i
  have hn : ¬power r (i+k) := fun hp =>
    absent hr hp (hk ▸ seq_dvd_prod k (i+k) (Nat.le_add_left k i))
  simp [hn]

/-- Raising congruent bases to the r-th power gains one factor r. -/
theorem lift {x y : ℕ} (h : x ≡ y [MOD r]) : x^r ≡ y^r [MOD r^2] := by
  have hh : (x : ZMod r) = y := (ZMod.natCast_eq_natCast_iff _ _ _).mpr h
  have hd : (r:ℤ) ∣ ∑ t ∈ range r, (y:ℤ)^t * (x:ℤ)^(r-1-t) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [hh]
    have he (t : ℕ) (ht : t ∈ range r) :
        (y : ZMod r)^t * (y : ZMod r)^(r-1-t) = (y : ZMod r)^(r-1) := by
      rw [← pow_add,Nat.add_sub_of_le (by have := mem_range.mp ht; omega)]
    rw [sum_congr rfl he,sum_const,card_range,nsmul_eq_mul,ZMod.natCast_self,zero_mul]
  have he := mul_dvd_mul hd (Nat.modEq_iff_dvd.mp h)
  rw [geom_sum₂_mul] at he
  rw [Nat.modEq_iff_dvd]
  push_cast
  rwa [sq]

/-- A power candidate has a unique lift mod r² of its residue mod r. -/
theorem same_lift (hr : r.Prime) (hi : power r i) (hj : power r j)
    (he : prod i ≡ prod j [MOD r]) : prod i ≡ prod j [MOD r^2] := by
  let : Fact r.Prime := ⟨hr⟩
  obtain ⟨x,hx⟩ := hi
  obtain ⟨y,hy⟩ := hj
  have ha := he.add_right 1
  rw [hx,hy,← ZMod.natCast_eq_natCast_iff,Nat.cast_pow,Nat.cast_pow,
    ZMod.pow_card,ZMod.pow_card] at ha
  apply Nat.ModEq.add_right_cancel' 1
  rw [hx,hy]
  exact lift ((ZMod.natCast_eq_natCast_iff _ _ _).mp ha)

/-- At the next hit of the same state by a power candidate, the
intervening product has to undo the first prime modulo r². -/
theorem correction (hr : r.Prime) (h : i < j) (hi : power r i) (hj : power r j)
    (he : prod i ≡ prod j [MOD r]) :
    q i * segment (i+1) j ≡ 1 [MOD r^2] := by
  have hc := (hr.coprime_iff_not_dvd.mpr (absent hr hi)).pow_left 2
  apply Nat.ModEq.cancel_left_of_coprime hc
  rw [← mul_assoc,show prod i * q i = prod (i+1) from (prod_succ _).symm,product h,mul_one]
  exact (same_lift hr hi hj he).symm

theorem not_adjacent (hr : r.Prime) (hi : power r i)
    (ht : q i ≡ 1 [MOD r]) (hn : ¬q i ≡ 1 [MOD r^2]) :
    ¬power r (i+1) := by
  intro hj
  have he : prod i ≡ prod (i+1) [MOD r] := by
    rw [prod_succ]
    simpa [q] using (ht.mul_left (prod i)).symm
  have hh := correction hr (Nat.lt_succ_self i) hi hj he
  exact hn (by simpa [WindowEscape.segment,QuadraticWindows.window] using hh)

/-- Only the two extended windows return modulo r². -/
def corrected (r i j : ℕ) : Prop :=
  ¬segment (i+1) j ≡ 1 [MOD r^2] ∧ segment i j ≡ 1 [MOD r^2] ∧
  segment (i+1) (j+1) ≡ 1 [MOD r^2]

theorem corrected_pair (hr : r.Prime) (hi : repeatAt b r i) (hj : repeatAt b r j)
    (h : i < j) (hpi : power r i) (hpj : power r j)
    (hn : ¬q i ≡ 1 [MOD r^2]) (he : q i ≡ q j [MOD r^2]) : corrected r i j := by
  have hh : prod j ≡ prod i [MOD r] := by
    simpa only [product h.le,mul_one] using (WindowEscape.fixed h.le hi.1 hj.1).mul_left (prod i)
  have hc := correction hr h hpi hpj hh.symm
  refine ⟨?_,?_,?_⟩
  · intro hm
    have hu := hm.mul_left (q i)
    rw [mul_one] at hu
    exact hn (hu.symm.trans hc)
  · rw [WindowEscape.split h]
    exact hc
  · rw [MutualWindows.append h,mul_comm]
    exact (he.symm.mul_right _).trans hc

/-- Conditions for grouping repeats, including the two neighbor comparisons. -/
def label (r i : ℕ) : ℕ × Bool × Bool × Bool :=
  (q i % (r^2), decide (power r i), shape i)

def pool (b r : ℕ) (t : ℕ × Bool × Bool × Bool) (i : ℕ) : Prop :=
  repeatAt b r i ∧ label r i = t

def typical (b r i : ℕ) := regular (pool b r (label r i)) r i

theorem thin (hr : r.Prime) (hl : 11 ≤ r) :
    Summable (fun p => if byPrime (fun i => repeatAt b r i ∧ ¬typical b r i) p
      then (1:ℝ)/p else 0) := by
  apply WindowEscape.transfer
  let f (t : ℕ × Bool × Bool × Bool) (i : ℕ) :=
    if pool b r t i ∧ ¬regular (pool b r t) r i then (1:ℝ)/q i else 0
  have hh (t) : Summable (f t) :=
    regular_sum hl (P := pool b r t) (fun _ h => (failure_of_repeat hr h.1).1)
  apply (summable_sum (f := f) (s := range (r^2) ×ˢ univ) (fun t _ => hh t)).congr
  intro i
  have hn := hr.pos
  have hm : label r i ∈ range (r^2) ×ˢ (univ : Finset (Bool × Bool × Bool)) :=
    mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by positivity)),mem_univ _⟩
  rw [sum_eq_single_of_mem (label r i) hm]
  · simp [f,pool,typical,q]
  intro t _ h
  simp [f,pool,Ne.symm h]

theorem alternative (hr : r.Prime) (ht : typical b r i) : supplied r i ∨ power r i := by
  by_cases hs : supplied r i
  · exact Or.inl hs
  obtain ⟨S,hc,hS⟩ := ht.2.1
  obtain ⟨j,hj⟩ := card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) hc)
  obtain ⟨hp,_,_,hj',hl⟩ := hS j hj
  exact Or.inr (power_of_no_supply hr (failure_of_repeat hr hp.1).1 hj' (linked_symm hl) hs)

/-- For a power candidate, the earlier and later windows can *all*
be required to have both extended products returning modulo r²,
while their common interior returns only modulo r. -/
theorem both_sides (hr : r.Prime) (hi : repeatAt b r i) (ht : typical b r i)
    (hn : ¬q i ≡ 1 [MOD r^2]) (earlier : Bool) :
    ∃ S : Finset ℕ, 8^(WindowEscape.block i) < 2*S.card ∧
      ∀ j ∈ S, repeatAt b r j ∧ shape j = shape i ∧ (power r j ↔ power r i) ∧
        q j ≡ q i [MOD r^2] ∧ WindowEscape.block j = WindowEscape.block i ∧
        (if earlier then j < i else i < j) ∧ separated r i j ∧
        (power r i → corrected r (min i j) (max i j)) := by
  obtain ⟨S,hc,hS⟩ := windows (P := pool b r (label r i)) (fun _ h => h.1) ⟨hi,rfl⟩ ht earlier
  refine ⟨S,hc,fun j hj => ?_⟩
  obtain ⟨⟨hj,he⟩,hk,hd,hs⟩ := hS j hj
  have hq : q j ≡ q i [MOD r^2] := congrArg Prod.fst he
  have hp : power r j ↔ power r i := by
    have hd := congrArg (fun t => t.2.1) he
    simpa [label] using hd
  refine ⟨hj,congrArg (fun t => t.2.2) he,hp,hq,hk,hd,hs,fun hpi => ?_⟩
  have hne : i ≠ j := by split at hd <;> omega
  rcases lt_or_gt_of_ne hne with h|h
  · rw [min_eq_left h.le,max_eq_right h.le]
    exact corrected_pair hr hi hj h hpi (hp.mpr hpi) hn hq.symm
  rw [min_eq_right h.le,max_eq_left h.le]
  exact corrected_pair hr hj hi h (hp.mpr hpi) hpi (fun hu => hn (hq.symm.trans hu)) hq

open Filter hiding seq
open scoped Topology

/-- Count the exact first layer of the progression *before* choosing b. -/
theorem first_layer (hw : WeakMullin) (hm : r ∈ MissingPrimes)
    (hh : ∀ᶠ i in atTop, HeadDynamics.head i = r) :
    ∀ c : ℝ, c < 1 / (r:ℝ) → ∀ᶠ x in atTop,
      c < ∑ b ∈ Ico 2 r, mass (fun p => repeated b r p ∧ ¬p ≡ 1 [MOD r^2]) x := by
  let T (p : ℕ) := ¬p ≡ 1 [MOD r^2]
  obtain ⟨old,ho,hc⟩ := short_cover hh T
  have hb := GapDispersion.mass_remove (A := mismatch r) (B := fun p => p ≡ 1 [MOD r^2])
    (C := fun p => mismatch r p ∧ T p) (fun _ ha he => ⟨ha,he⟩)
  have he := ((missed_limit hw hm).sub (progression (r^2)
    (one_lt_pow₀ hm.1.one_lt (by decide)))).sub ho
  have hv : (1:ℝ)/r.totient - 1/(↑((r^2).totient):ℝ) - 0 = 1/r := by
    rw [Nat.totient_prime_pow_succ hm.1 1,Nat.totient_prime hm.1,pow_one,Nat.cast_mul,
      Nat.cast_sub hm.1.pos,Nat.cast_one,sub_zero]
    have h1 : 1 < (r:ℝ) := by exact_mod_cast hm.1.one_lt
    have hr : 0 < (r:ℝ)-1 := by linarith
    field_simp
  rw [hv] at he
  intro c hlt
  filter_upwards [hb,hc,he.eventually_const_lt hlt] with x hx hx' hx''
  change c < mass (mismatch r) x - mass (fun p => p ≡ 1 [MOD r^2]) x - mass old x at hx''
  change c < ∑ b ∈ Ico 2 r, mass (fun p => repeated b r p ∧ T p) x
  linarith

def counted (b r i : ℕ) := repeatAt b r i ∧ ¬q i ≡ 1 [MOD r^2] ∧ typical b r i ∧
  (supplied r i ∨ power r i)

/-- The upper mass forced at one fixed b is at least 1/(r(r-2)).
All the counted power candidates satisfy the two-sided correction theorem. -/
theorem concentration (hw : WeakMullin) (hn : ¬MullinConjecture) :
    ∃ r : ℕ, r ∈ MissingPrimes ∧ (∀ᶠ i in atTop, HeadDynamics.head i = r) ∧
      ∃ b ∈ Ico 2 r, ∀ c : ℝ, c < 1 / ((r:ℝ)*(r-2)) →
        ∃ᶠ x in atTop, c < mass (byPrime (counted b r)) x := by
  obtain ⟨r,hm,h3,hh,_⟩ := repeat_lower hw hn
  have hpos : 0 < (r:ℝ)-2 := by
    have : (3:ℝ) ≤ r := by exact_mod_cast h3
    linarith
  let A (b p : ℕ) := repeated b r p ∧ ¬p ≡ 1 [MOD r^2]
  have hne : (Ico 2 r).Nonempty := ⟨2,mem_Ico.mpr ⟨le_rfl,h3⟩⟩
  have hmax : ∃ b ∈ Ico 2 r, ∃ᶠ x in atTop,
      ∀ a ∈ Ico 2 r, mass (A a) x ≤ mass (A b) x := by
    rw [← frequently_exists_finset]
    exact (Eventually.of_forall fun x => exists_max_image _ (fun b => mass (A b) x) hne).frequently
  obtain ⟨b,hb,hb'⟩ := hmax
  have hf := GapDispersion.mass_remove (A := A b)
    (B := byPrime (fun i => repeatAt b r i ∧ ¬typical b r i)) (C := byPrime (counted b r)) (by
      rintro p ⟨⟨i,rfl,hi⟩,hp⟩ he
      have ht : typical b r i := by_contra fun h => he ⟨i,rfl,hi,h⟩
      exact ⟨i,rfl,hi,hp,ht,alternative hm.1 ht⟩)
  refine ⟨r,hm,hh,b,hb,fun c hc => ?_⟩
  obtain ⟨d,hcd,hd⟩ := exists_between hc
  rw [← div_div] at hd
  have hs := first_layer hw hm hh _ ((lt_div_iff₀ hpos).mp hd)
  have hz := (zero_of_summable (thin (b := b) hm.1 (large hm))).eventually_lt_const
    (sub_pos.mpr hcd)
  apply (hb'.and_eventually (hs.and (hf.and hz))).mono
  rintro x ⟨hx,hx',h1,h2⟩
  have hu := sum_le_sum hx
  rw [sum_const,nsmul_eq_mul,Nat.card_Ico,Nat.cast_sub hm.1.two_le,Nat.cast_ofNat] at hu
  have : d < mass (A b) x := lt_of_mul_lt_mul_right (show d*((r:ℝ)-2) < mass (A b) x * (r-2) by
    rw [mul_comm (mass _ _)]
    exact hx'.trans_le hu) hpos.le
  linarith

end RepeatFactors
