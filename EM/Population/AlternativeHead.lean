import EM.Population.SquareChoices

/-!
# An alternative last choice with the same residue modulo p²

If the head stalls at r under Weak Mullin, take any fixed prefix
after the stall. At most repeats a small set of subsequent choices
suffices to prescribe both the residue at r and the residue modulo
the square of the selected prime, whatever subset of other choices
is retained. Only the last least-factor computation is claimed for
the resulting divisor of the actual product.
-/

open Filter hiding seq
open Finset Mullin EuclidClasses GapEndpoints PredecessorSieve SquareChoices
open WindowEscape (byPrime block)
open scoped Classical

noncomputable section
namespace AlternativeHead

variable {N L i r b : ℕ} {P : ℕ → Prop}

/-- At most one multiplier for each nonzero residue, all after N. -/
def represents (r N L : ℕ) (A : Finset ℕ) :=
  A ⊆ Ico N L ∧ A.card ≤ r-1 ∧ ∀ x : ZMod r, x ≠ 0 → ∃ j ∈ A, (q j : ZMod r) = x

theorem representatives (hw : WeakMullin) (hr : r.Prime) (N : ℕ) :
    ∃ L ≥ N, ∃ A, represents r N L A := by
  let : Fact r.Prime := ⟨hr⟩
  have he (x : ZMod r) (hx : x ≠ 0) : ∃ j ≥ N, (q j : ZMod r) = x := by
    have hc : x.val.Coprime r := (ZMod.isUnit_iff_coprime _ _).mp
      (by rw [ZMod.natCast_zmod_val]; exact isUnit_iff_ne_zero.mpr hx)
    by_contra! hn
    apply SilentChoices.selected_ap hw hr.one_lt hc
    apply summable_of_ne_finset_zero (s := range N)
    intro j hj
    apply ite_eq_right
    intro ht
    exact hn j (le_of_not_gt (fun h => hj (mem_range.mpr h)))
      (((ZMod.natCast_eq_natCast_iff _ _ _).mpr ht).trans (ZMod.natCast_zmod_val x))
  choose! f hf he using he
  let X := (univ : Finset (ZMod r)).erase 0
  let A := X.image f
  refine ⟨N + A.sup id + 1,by omega,A,?_,?_,?_⟩
  · intro j hj
    have hl : j ≤ A.sup id := le_sup (f := id) hj
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hj
    exact mem_Ico.mpr ⟨hf x (mem_erase.mp hx).1,by omega⟩
  · apply card_image_le.trans
    unfold X
    rw [card_erase_of_mem (mem_univ _),card_univ,ZMod.card]
  exact fun x hx => ⟨f x,mem_image_of_mem _ (mem_erase.mpr ⟨hx,mem_univ _⟩),he x hx⟩

/-- B is fixed before U, x and y. U specifies *all* decisions outside B.
At most one representative and a subset of the local basis are needed. -/
def flexible (r N i : ℕ) : Prop :=
  N ≤ i ∧ ∃ B ⊆ Ico N i, B.card ≤ r-1 + budget (block i) ∧
    ∀ U ⊆ Ico N i \ B, ∀ x : ZMod r, x ≠ 0 → ∀ y : ℕ, y.Coprime (q i^2) →
      ∃ V ⊆ B, V.card ≤ 1 + budget (block i) ∧
        (partialProd N (U ∪ V) : ZMod r) = x ∧ partialProd N (U ∪ V) ≡ y [MOD q i^2]

theorem joint (hm : r ∈ MissingPrimes) (hN : N ≤ L) {A : Finset ℕ} (ha : represents r N L A)
    (hp : ∀ j, P j → q j ≡ 1 [MOD r]) (hg : good P L i) : flexible r N i := by
  let : Fact r.Prime := ⟨hm.1⟩
  obtain ⟨T,ht,he,hc,hf⟩ := basis hg
  have hi := hN.trans hg.1
  have hA : A ⊆ Ico N i := ha.1.trans (Ico_subset_Ico le_rfl hg.1)
  have hT : T ⊆ Ico N i := ht.trans (Ico_subset_Ico hN le_rfl)
  have hdis : Disjoint A T := by
    apply disjoint_left.mpr
    intro j hj hj'
    exact (mem_Ico.mp (ha.1 hj)).2.not_ge (mem_Ico.mp (ht hj')).1
  refine ⟨hi,A ∪ T,union_subset hA hT,(card_union_le _ _).trans (Nat.add_le_add ha.2.1 hc),?_⟩
  intro U hu x hx y hy
  have hu' := hu.trans sdiff_subset
  have hu0 : (partialProd N U : ZMod r) ≠ 0 := (ZMod.natCast_eq_zero_iff _ _).not.mpr
    (fun h => missing_not_dvd_prod hm i (h.trans (divides hi hu')))
  obtain ⟨j,hj,hj'⟩ := ha.2.2 _ (div_ne_zero hx hu0)
  have hd : Disjoint U (A ∪ T) := disjoint_left.mpr fun _ h => (mem_sdiff.mp (hu h)).2
  have hjU : j ∉ U := fun h => disjoint_left.mp hd h (mem_union_left _ hj)
  have hdt : Disjoint (insert j U) T := by
    rw [disjoint_insert_left]
    exact ⟨disjoint_left.mp hdis hj,hd.mono_right subset_union_right⟩
  obtain ⟨V,hV,hv⟩ := prescribe hi hf (insert_subset (hA hj) hu') hdt y hy
  refine ⟨insert j V,insert_subset (mem_union_left _ hj) (hV.trans subset_union_right),
    (card_insert_le _ _).trans (by have := (card_le_card hV).trans hc; omega),?_⟩
  have hh : U ∪ insert j V = insert j U ∪ V := by ext; simp
  rw [hh]
  refine ⟨?_,hv⟩
  have h1 : (∏ t ∈ V, q t) ≡ 1 [MOD r] := by
    simpa using Nat.ModEq.prod (s := V) (f := q) (g := fun _ => 1)
      (fun t ht => hp t (mem_earlier (he (hV ht))).2.1)
  rw [combine _ (hdt.mono_right hV),Nat.cast_mul,
    (ZMod.natCast_eq_natCast_iff _ _ _).mpr h1,Nat.cast_one,mul_one,
    partialProd,prod_insert hjU,mul_left_comm,Nat.cast_mul,hj']
  exact div_mul_cancel₀ _ hu0

/-- The alternative product divides the original, contains every prime
of the protected prefix and has the same value modulo the selected
prime squared. Its next least prime factor is the stalled head. -/
def alternative (r N i : ℕ) : Prop :=
  ∃ D ⊆ Ico N i, D.Nonempty ∧ D.card ≤ r-1 + budget (block i) ∧
    let R := partialProd N (Ico N i \ D)
    prod N ∣ R ∧ R ∣ prod i ∧ R ≡ prod i [MOD q i ^ 2] ∧ (R+1).minFac = r

theorem change_head (hm : r ∈ MissingPrimes) (hn : HeadDynamics.head N = r)
    (hf : flexible r N i) : alternative r N i := by
  let : Fact r.Prime := ⟨hm.1⟩
  obtain ⟨hi,B,hB,hc,h⟩ := hf
  let U := Ico N i \ B
  have hp : (prod i).Coprime (q i ^ 2) := by
    have hu : ¬ q i ∣ prod i := fun hd => (seq_nat_prime (i+1)).not_dvd_one
      ((Nat.dvd_add_right hd).mp (QuadraticStep.seq_succ_dvd_euclid i))
    exact ((seq_nat_prime _).coprime_iff_not_dvd.mpr hu).symm.pow_right 2
  obtain ⟨V,hV,_,hr,he⟩ := h U Subset.rfl (-1) (neg_ne_zero.mpr one_ne_zero) (prod i) hp
  let R := partialProd N (U ∪ V)
  have heq : (R+1).minFac = r := by
    apply PredecessorSieve.least hm.1
    · rw [← ZMod.natCast_eq_zero_iff,Nat.cast_add,Nat.cast_one]
      exact (congrArg (fun z : ZMod r => z + 1) hr).trans (neg_add_cancel _)
    intro s hs hl
    obtain ⟨j,hj,hj'⟩ := HeadDynamics.inBag_of_prime_lt_head hs (hl.trans_eq hn.symm)
    exact dvd_mul_of_dvd_left (hj' ▸ seq_dvd_prod j N hj) _
  have hh : Ico N i \ (B \ V) = U ∪ V := sdiff_sdiff_eq_sdiff_union (hV.trans hB)
  have hd : (B \ V).Nonempty := by
    by_contra hn
    rw [not_nonempty_iff_eq_empty.mp hn,sdiff_empty] at hh
    unfold R at heq
    rw [← hh,whole hi] at heq
    apply hm.2 (i+1)
    rw [← heq]
    apply le_antisymm
    · rw [seq_succ]
      exact Euclid.minFac_min' _ _ (by have := prod_ge_two i; omega)
        (heq.symm ▸ hm.1.two_le) (Nat.minFac_dvd _)
    exact Nat.minFac_le_of_dvd (seq_nat_prime _).two_le (QuadraticStep.seq_succ_dvd_euclid i)
  refine ⟨B \ V,sdiff_subset.trans hB,hd,(card_le_card sdiff_subset).trans hc,?_⟩
  rw [hh]
  exact ⟨dvd_mul_right _ _,divides hi (union_subset sdiff_subset (hV.trans hB)),he,heq⟩

/-- Only finite reciprocal weight can resist the simultaneous prescription
in any fixed family of choices congruent to 1 modulo r. -/
theorem thin (hw : WeakMullin) (hm : r ∈ MissingPrimes)
    (hp : ∀ j, P j → q j ≡ 1 [MOD r]) (N : ℕ) :
    Summable (fun i => if P i ∧ ¬flexible r N i then (1:ℝ)/q i else 0) := by
  obtain ⟨L,hN,A,hA⟩ := representatives hw hm.1 N
  refine Summable.of_nonneg_of_le (fun _ => by split <;> positivity) (fun i => ?_)
    (SquareChoices.thin P L)
  split
  · next h =>
      have hn : ¬good P L i := fun hg => h.2 (joint hm hN hA hp hg)
      rw [ite_eq_left (And.intro h.1 hn)]
  split <;> positivity

open RepeatFactors (counted)
open CofactorLists (listed)

/-- The same repeat class works for every fixed sufficiently late
protected prefix and every admissible list of residual factors. -/
theorem concentration (hw : WeakMullin) (hn : ¬MullinConjecture) :
    ∃ r : ℕ, r ∈ MissingPrimes ∧ ∃ b ∈ Ico 2 r, ∀ᶠ N in atTop,
      HeadDynamics.head N = r ∧ ∀ D : ℕ → Finset ℕ, (∀ k, (D k).card ≤ 2^k) →
        ∀ c : ℝ, c < 1 / ((r:ℝ)*(r-2)) →
          ∃ᶠ x in atTop, c < mass (byPrime (fun i =>
            counted b r i ∧ ¬listed r D i ∧ flexible r N i ∧ alternative r N i)) x := by
  obtain ⟨r,hr,hh,b,hb,hc⟩ := CofactorLists.concentration hw hn
  refine ⟨r,hr,b,hb,?_⟩
  filter_upwards [hh] with N hN
  refine ⟨hN,fun D hd c hlt => ?_⟩
  let P (i : ℕ) := counted b r i ∧ ¬listed r D i
  have hs := thin hw hr (P := P) (fun i h => (failure_of_repeat hr.1 h.1.1).1) N
  have ht := WindowEscape.transfer (fun i => P i ∧ ¬flexible r N i)
    (hs.congr (by intro i; simp [q]))
  have he := GapDispersion.mass_remove (A := byPrime P)
    (B := byPrime (fun i => P i ∧ ¬flexible r N i))
    (C := byPrime (fun i =>
      counted b r i ∧ ¬listed r D i ∧ flexible r N i ∧ alternative r N i)) (by
      rintro p ⟨i,rfl,hi⟩ he
      have hf : flexible r N i := by_contra fun h => he ⟨i,rfl,hi,h⟩
      exact ⟨i,rfl,hi.1,hi.2,hf,change_head hr hN hf⟩)
  obtain ⟨d,hcd,hd'⟩ := exists_between hlt
  have hz := (zero_of_summable ht).eventually_lt_const (sub_pos.mpr hcd)
  refine ((hc D hd d hd').and_eventually (he.and hz)).mono ?_
  rintro x ⟨hx,h1,h2⟩
  change d < mass (byPrime P) x at hx
  linarith

end AlternativeHead
