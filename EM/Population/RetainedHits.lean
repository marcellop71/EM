import EM.Population.AlternativeHead

/-!
# How many retained choices can still divide their candidates?

After the last deletion, a retained choice q passes its original
divisibility test precisely when q divides the removed product minus
one. The product of all such choices has the same divisibility.
Compare their sizes with those of the deleted choices.

We first arrange to prescribe a chosen final digit while reserving
many test stages between the deletions and the endpoint. We then
track the least factor at a stalled head. Further deletions of
choices congruent to one cannot restore the original least factors
on the affected repeat class.
-/

open Finset Mullin EuclidClasses GapEndpoints SquareChoices
open WindowEscape (block)
open scoped Classical

noncomputable section
namespace RetainedHits

variable {N i j k : ℕ} {D S T : Finset ℕ}

def removed (D : Finset ℕ) := ∏ j ∈ D, q j

def survives (N : ℕ) (D : Finset ℕ) (j : ℕ) :=
  q j ∣ partialProd N (Ico N j \ D) + 1

theorem factor (hn : N ≤ j) (hd : D ⊆ Ico N j) :
    partialProd N (Ico N j \ D) * removed D = prod j := by
  rw [partialProd,removed,mul_assoc,prod_sdiff hd]
  exact whole hn

/-- This tests divisibility even if the remaining earlier choices have
already stopped being valid least factors. -/
theorem survives_iff (hn : N ≤ j) (hd : D ⊆ Ico N j) :
    survives N D j ↔ q j ∣ removed D - 1 := by
  have hp := seq_nat_prime (j+1)
  have he : q j ∣ partialProd N (Ico N j \ D) * removed D + 1 := by
    rw [factor hn hd]
    exact QuadraticStep.seq_succ_dvd_euclid _
  have hx : 0 < removed D := prod_pos fun l _ => (seq_nat_prime (l+1)).pos
  have hw : q j ∣ (partialProd N (Ico N j \ D) + 1)*removed D ↔ q j ∣ removed D-1 := by
    rw [add_mul,one_mul,show partialProd N (Ico N j \ D)*removed D + removed D =
        partialProd N (Ico N j \ D)*removed D + 1 + (removed D-1) by omega,
      Nat.dvd_add_right he]
  exact ⟨fun h => hw.mp (dvd_mul_of_dvd_left h _),fun h =>
    (hp.dvd_mul.mp (hw.mpr h)).resolve_right fun hu => hp.not_dvd_one
      ((Nat.dvd_add_right (dvd_mul_of_dvd_right hu _)).mp he)⟩

theorem product_dvd (hs : ∀ j ∈ S, N ≤ j ∧ D ⊆ Ico N j ∧ survives N D j) :
    (∏ j ∈ S, q j) ∣ removed D - 1 := by
  apply prod_dvd_of_isRelPrime
  · intro j _ l _ hne
    exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (seq_nat_prime _)
      (seq_nat_prime _)).mpr (fun he => hne (Nat.succ.inj (seq_injective _ _ he))))
  intro j hj
  obtain ⟨hn,hd,hq⟩ := hs j hj
  exact (survives_iff hn hd).mp hq

private theorem scale (jk : block j = k) : 16^k ≤ q j ∧ q j < 16^(k+1) := by
  rw [← jk]
  exact ⟨Nat.pow_log_le_self _ (seq_nat_prime _).ne_zero,
    Nat.lt_pow_succ_log_self (by decide : 1 < 16) _⟩

private theorem removed_gt_one (hd : D.Nonempty) : 1 < removed D := by
  obtain ⟨j,hj⟩ := hd
  exact (seq_nat_prime (j+1)).one_lt.trans_le (Nat.le_of_dvd
    (prod_pos (s := D) fun i _ => (seq_nat_prime (i+1)).pos) (dvd_prod_of_mem q hj))

/-- The selected primes can occur arbitrarily far apart in time.
A single bound applies to all later retained hits in the block. -/
theorem bound (hd : D.Nonempty) (hk : ∀ i ∈ D, q i < 16^(k+1))
    (hs : ∀ j ∈ S, block j = k ∧ N ≤ j ∧ D ⊆ Ico N j ∧ survives N D j) :
    k*S.card < (k+1)*D.card := by
  have hh := removed_gt_one hd
  apply (Nat.pow_lt_pow_iff_right (by decide : 1 < 16)).mp
  rw [pow_mul,pow_mul]
  calc
    _ = ∏ _j ∈ S, 16^k := by rw [prod_const]
    _ ≤ ∏ j ∈ S, q j := prod_le_prod fun j hj => (scale (hs j hj).1).1
    _ ≤ removed D - 1 := Nat.le_of_dvd (by omega) (product_dvd fun j hj => (hs j hj).2)
    _ < removed D := by omega
    _ ≤ _ := prod_le_pow_card _ _ _ (fun j hj => (hk j hj).le)

private theorem last_part (S : Finset ℕ) {n : ℕ} (h : n ≤ S.card) :
    ∃ T ⊆ S, T.card = n ∧ ∀ i ∈ S \ T, ∀ j ∈ T, i < j := by
  obtain ⟨A,hA,B,hB,ha,hb,hab⟩ := CofactorLists.divide S (Nat.sub_le S.card n)
  have hd : Disjoint A B := disjoint_left.mpr fun i hi hi' => lt_irrefl i (hab i hi i hi')
  have he : A ∪ B = S := eq_of_subset_of_card_le (union_subset hA hB)
    (by rw [card_union_of_disjoint hd]; omega)
  refine ⟨B,hB,by omega,fun i hi => ?_⟩
  have hu : i ∈ A ∪ B := by rw [he]; exact (mem_sdiff.mp hi).1
  exact hab i ((mem_union.mp hu).resolve_right (mem_sdiff.mp hi).2)

variable {P : ℕ → Prop} {B : Finset ℕ}

private theorem many_earlier (hg : good P (2*N) i) : 8^(block i) < (earlier P i).card := by
  have hk := hg.2.1
  have h2 : 2 < q i := lt_of_lt_of_le (by decide : 2 < 16^1)
    ((Nat.pow_le_pow_right (by decide : 0 < 16) (by omega)).trans (scale (j := i) rfl).1)
  obtain ⟨W,hw,hW⟩ := hg.2.2.2 1 (by decide) (by change 1 < q i-1; omega)
  refine hw.trans_le (card_le_card ?_)
  intro j hj
  obtain ⟨ht,⟨hp,hg⟩,hk,_⟩ := hW j hj
  exact mem_filter.mpr ⟨mem_range.mpr ht,hp,hk,hg⟩

/-- B supplies the changes. All the test stages T follow all of B and
precede i. Both sets use actual earlier stages in the same family. -/
structure Arrangement (P : ℕ → Prop) (N i : ℕ) (B T : Finset ℕ) : Prop where
  start : N ≤ i
  large : 40 ≤ block i
  choices : B ⊆ earlier P i
  interval : B ⊆ Ico N i
  size : B.card ≤ budget (block i)
  cover : full (q i) B
  tests : T ⊆ earlier P i
  testInterval : T ⊆ Ico N i
  length : T.card = 8^(block i)/8
  before : ∀ l ∈ B, ∀ j ∈ T, l < j

theorem arrange (hg : good P (2*N) i) : ∃ B T, Arrangement P N i B T := by
  have hn := hg.2.2.1
  have hm := many_earlier hg
  obtain ⟨T,ht,hc,hlt⟩ := last_part (earlier P i \ range N) (n := 8^(block i)/8) (by
    have := card_sdiff_add_card_inter (earlier P i) (range N)
    have hh : (earlier P i ∩ range N).card ≤ N :=
      (card_le_card inter_subset_right).trans_eq (card_range _)
    omega)
  obtain ⟨B,hB,hb,hf⟩ := realize hg.2.1 hg.2.2.2 (S := range N ∪ T) (by
    have := card_union_le (range N) T
    rw [card_range] at this
    omega)
  refine ⟨B,T,by have := hg.1; omega,hg.2.1,hB.trans sdiff_subset,?_,hb,hf,
    ht.trans sdiff_subset,?_,hc,?_⟩
  · intro j hj
    obtain ⟨he,hu⟩ := mem_sdiff.mp (hB hj)
    exact mem_Ico.mpr ⟨le_of_not_gt (fun h => hu (mem_union_left _ (mem_range.mpr h))),
      (mem_earlier he).1⟩
  · intro j hj
    obtain ⟨he,hu⟩ := mem_sdiff.mp (ht hj)
    exact mem_Ico.mpr ⟨le_of_not_gt (fun h => hu (mem_range.mpr h)),(mem_earlier he).1⟩
  intro l hl
  obtain ⟨he,hu⟩ := mem_sdiff.mp (hB hl)
  exact hlt l (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨he,fun h => hu (mem_union_left _ h)⟩,
    fun h => hu (mem_union_right _ h)⟩)

theorem Arrangement.edit (h : Arrangement P N i B T) (a : ℕ) :
    ∃ D ⊆ B, partialProd N (Ico N i \ D) + 1 ≡ q i * a [MOD q i ^ 2] := by
  have hd : Disjoint (Ico N i \ B) B := disjoint_left.mpr fun _ hj => (mem_sdiff.mp hj).2
  obtain ⟨V,hV,hv⟩ := digit h.start h.cover sdiff_subset hd a
  refine ⟨B \ V,sdiff_subset,?_⟩
  rw [sdiff_sdiff_eq_sdiff_union (hV.trans h.interval)]
  exact hv

def hits (N : ℕ) (D T : Finset ℕ) := T.filter (survives N D)

private theorem loss (hk : 40 ≤ k) (hc : T.card = 8^k/8)
    (hd : D.Nonempty) (hu : ∀ l ∈ D, q l < 16^(k+1))
    (ht : ∀ j ∈ T, block j = k ∧ N ≤ j ∧ D ⊆ Ico N j)
    (hb : D.card ≤ budget k + 1) :
    k * (hits N D T).card < (k + 1)*D.card ∧ 8 * (hits N D T).card < T.card := by
  have he : k * (hits N D T).card < (k + 1)*D.card := by
    refine bound (N := N) hd hu ?_
    intro j hj
    obtain ⟨hj,hs⟩ := mem_filter.mp hj
    obtain ⟨hj,hn,ht⟩ := ht j hj
    exact ⟨hj,hn,ht,hs⟩
  have hh : 2 * (hits N D T).card < 3*D.card := by
    by_contra! hle
    have hu := Nat.mul_le_mul_left k hle
    have hl := Nat.mul_le_mul_right D.card (show 2*(k + 1) ≤ 3*k by omega)
    rw [mul_assoc,mul_assoc] at hl
    rw [mul_left_comm k 3,mul_left_comm k 2] at hu
    omega
  have := budget_bound hk
  have : 8^3 ≤ (8:ℕ)^k := Nat.pow_le_pow_right (by decide) (by omega)
  rw [hc]
  exact ⟨he,by omega⟩

/-- The same test set works for every nonempty deletion from B,
including deletions that preserve the final divisibility. -/
theorem Arrangement.scarce (h : Arrangement P N i B T) (hb : D ⊆ B) (hd : D.Nonempty) :
    block i * (hits N D T).card < (block i + 1)*D.card ∧
    8 * (hits N D T).card < T.card := by
  refine loss h.large h.length hd (fun l hl =>
    (scale (mem_earlier (h.choices (hb hl))).2.2.1).2) ?_ ?_
  · intro j hj
    exact ⟨(mem_earlier (h.tests hj)).2.2.1,(mem_Ico.mp (h.testInterval hj)).1,
      fun l hl => mem_Ico.mpr ⟨(mem_Ico.mp (h.interval (hb hl))).1,h.before l (hb hl) j hj⟩⟩
  · have := (card_le_card hb).trans h.size
    omega

theorem thin (P : ℕ → Prop) (N : ℕ) :
    Summable (fun i => if P i ∧ ¬∃ B T, Arrangement P N i B T then (1:ℝ)/q i else 0) := by
  refine Summable.of_nonneg_of_le (fun _ => by split <;> positivity) (fun i => ?_)
    (SquareChoices.thin P (2*N))
  split
  · next h =>
      have hn : ¬good P (2*N) i := fun hg => h.2 (arrange hg)
      rw [ite_eq_left (And.intro h.1 hn)]
  split <;> positivity

/-- Simplify the square while keeping all of T in the product.
Fewer than one eighth of their original divisibilities survive. -/
theorem Arrangement.simplify (h : Arrangement squared N i B T) (hi : squared i) :
    ∃ D ⊆ B, D.Nonempty ∧ 8 * (hits N D T).card < T.card ∧
      q i ∣ partialProd N (Ico N i \ D) + 1 ∧ ¬q i ^ 2 ∣ partialProd N (Ico N i \ D) + 1 := by
  obtain ⟨D,hd,he⟩ := h.edit 1
  obtain ⟨hh,hv⟩ := simple_of_digit he
  have hn : D.Nonempty := by
    by_contra hn
    rw [not_nonempty_iff_eq_empty.mp hn,sdiff_empty,whole h.start] at hv
    exact hv hi
  exact ⟨D,hd,hn,(h.scarce hd hn).2,hh,hv⟩

open Filter hiding seq
open PredecessorSieve AlternativeHead
open WindowEscape (byPrime)
variable {b r : ℕ}

/-- For any fixed nonempty deletion, only finitely many original
divisibilities survive, over the whole future of the sequence. -/
theorem eventually_fails (hd : D ⊆ Ico N i) (hne : D.Nonempty) :
    ∀ᶠ j in atTop, ¬survives N D j := by
  have hx := removed_gt_one hne
  have hin : Function.Injective q := fun _ _ he => Nat.succ.inj (seq_injective _ _ he)
  have ht : Tendsto q atTop atTop := by simpa [Nat.cofinite_eq_atTop] using hin.tendsto_cofinite
  filter_upwards [eventually_ge_atTop i,eventually_ge_atTop N,
    ht.eventually (eventually_ge_atTop (removed D))] with j hj hn hp
  intro hs
  have := Nat.le_of_dvd (show 0 < removed D - 1 by omega)
    ((survives_iff hn (hd.trans (Ico_subset_Ico le_rfl hj))).mp hs)
  omega

def state (N : ℕ) (D : Finset ℕ) (j : ℕ) := partialProd N (Ico N j \ D)

/-- The deleted product has inverse b at r. -/
theorem inverse (hn : N ≤ i) (hd : D ⊆ Ico N i)
    (hi : (b * prod i + 1).minFac = r) (ha : (state N D i + 1).minFac = r) :
    b * removed D ≡ 1 [MOD r] := by
  have h1 : b * prod i + 1 ≡ 0 [MOD r] := Nat.modEq_zero_iff_dvd.mpr (hi ▸ Nat.minFac_dvd _)
  have h2 : r ∣ state N D i + 1 := ha ▸ Nat.minFac_dvd _
  have h3 : b * prod i + b * removed D ≡ 0 [MOD r] := by
    apply Nat.modEq_zero_iff_dvd.mpr
    rw [← factor hn hd,← mul_add]
    exact dvd_mul_of_dvd_right (by simpa [add_mul,state] using dvd_mul_of_dvd_left h2 (removed D)) b
  exact Nat.ModEq.add_left_cancel' _ (h3.trans h1.symm)

/-- Once b is the inverse of the removed product, every later test
at r is exactly the original test with dilation b, in both directions. -/
theorem switch_iff (hr : r.Prime) (hN : HeadDynamics.head N = r)
    (hn : N ≤ j) (hd : D ⊆ Ico N j) (hb : b * removed D ≡ 1 [MOD r]) :
    (state N D j + 1).minFac = r ↔ (b * prod j + 1).minFac = r := by
  have he := hb.mul_right (state N D j)
  rw [mul_assoc,mul_comm (removed D),state,factor hn hd,one_mul] at he
  have hx := (he.add_right 1).dvd_iff (dvd_refl r)
  have hl (s : ℕ) (hs : s.Prime) (hlt : s < r) : s ∣ state N D j := by
    obtain ⟨l,hl,hl'⟩ := HeadDynamics.inBag_of_prime_lt_head hs (hlt.trans_eq hN.symm)
    exact dvd_mul_of_dvd_left (hl' ▸ seq_dvd_prod l N hl) _
  constructor
  · intro hm
    refine least hr (hx.mpr (hm ▸ Nat.minFac_dvd _)) ?_
    intro s hs hlt
    rw [← factor hn hd]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (hl s hs hlt) _) _
  intro hm
  exact least hr (hx.mp (hm ▸ Nat.minFac_dvd _)) hl

def twice (r N : ℕ) (D : Finset ℕ) (j : ℕ) : Prop :=
  (state N D j + 1).minFac = r ∧ (state N D (j+1) + 1).minFac = r

theorem twice_iff (hr : r.Prime) (hN : HeadDynamics.head N = r)
    (hn : N ≤ j) (hd : D ⊆ Ico N j) (hb : b * removed D ≡ 1 [MOD r]) :
    twice r N D j ↔ repeatAt b r j :=
  and_congr (switch_iff hr hN hn hd hb)
    (switch_iff hr hN (Nat.le_succ_of_le hn) (hd.trans (Ico_subset_Ico le_rfl (Nat.le_succ _))) hb)

/-- Retain all original multipliers after i. A single deletion works
for every later repeat of the same class. At i even the square residue
is preserved. Eventually even plain divisibility fails at all stages. -/
theorem persistent (hr : r.Prime) (hN : HeadDynamics.head N = r)
    (hn : N ≤ i) (hi : repeatAt b r i) (ha : alternative r N i) :
    ∃ D ⊆ Ico N i, D.Nonempty ∧ D.card ≤ r-1 + budget (block i) ∧
      state N D i ≡ prod i [MOD q i ^ 2] ∧ b * removed D ≡ 1 [MOD r] ∧
      (∀ j ≥ i, twice r N D j ↔ repeatAt b r j) ∧ (∀ᶠ j in atTop, ¬survives N D j) := by
  obtain ⟨D,hd,hne,hc,_,_,he,ha⟩ := ha
  have hb := inverse hn hd hi.1 ha
  exact ⟨D,hd,hne,hc,he,hb,fun _ hj =>
    twice_iff hr hN (hn.trans hj) (hd.trans (Ico_subset_Ico le_rfl hj)) hb,
    eventually_fails hd hne⟩

variable {t L : ℕ}

/-- An old choice t compensates for b at r. A subset of B compensates
for that one choice at the new prime square. -/
private theorem compensate (hr : r.Prime) (ht : t < L) (hb : b*q t ≡ 1 [MOD r])
    (h : Arrangement (repeatAt b r) L i B T) :
    ∃ V ⊆ B, b * removed (insert t V) ≡ 1 [MOD r] ∧
      removed (insert t V) ≡ 1 [MOD q i ^ 2] := by
  have hc : (q t).Coprime (q i^2) := ((Nat.coprime_primes (seq_nat_prime _) (seq_nat_prime _)).mpr
    (fun he => (ht.trans_le h.start).ne (Nat.succ.inj (seq_injective _ _ he)))).pow_right 2
  let a := ZMod.unitOfCoprime _ hc
  obtain ⟨V,hV,he⟩ := h.cover a⁻¹
  have hnt : t ∉ V := fun hx => ht.not_ge (mem_Ico.mp (h.interval (hV hx))).1
  have hv : (∏ j ∈ V, q j) ≡ 1 [MOD r] := by
    simpa using Nat.ModEq.prod (s := V) (f := q) (g := fun _ => 1)
      (fun j hj => (failure_of_repeat hr (mem_earlier (h.choices (hV hj))).2.1).1)
  refine ⟨V,hV,?_,?_⟩
  · rw [removed,prod_insert hnt,← mul_assoc]
    simpa using hb.mul hv
  rw [removed,prod_insert hnt,← ZMod.natCast_eq_natCast_iff,Nat.cast_mul,he,Nat.cast_one]
  change (a : ZMod (q i ^ 2)) * (↑a⁻¹ : ZMod (q i ^ 2)) = 1
  rw [← Units.val_mul,mul_inv_cancel,Units.val_one]

/-- t is fixed before i. The other deletions are earlier repeats.
The residual tests T concern the actual primes in their original order. -/
def switched (b r N t i : ℕ) : Prop :=
  ∃ V ⊆ earlier (repeatAt b r) i, V.card ≤ budget (block i) ∧
    let D := insert t V
    D ⊆ Ico N i ∧ state N D i ≡ prod i [MOD q i ^ 2] ∧
    (∀ j ≥ i, twice r N D j ↔ repeatAt b r j) ∧ (∀ᶠ j in atTop, ¬survives N D j) ∧
    ∃ T ⊆ earlier (repeatAt b r) i, T.card = 8^(block i)/8 ∧
      (∀ j ∈ T, D ⊆ Ico N j ∧ twice r N D j) ∧
      block i * (hits N D T).card < (block i+1)*D.card ∧ 8*(hits N D T).card < T.card

theorem switch (hr : r.Prime) (hN : HeadDynamics.head N = r)
    (hn : N ≤ t) (ht : t < L) (hb : b*q t ≡ 1 [MOD r]) (hq : q t ≤ 16^(block i))
    (h : Arrangement (repeatAt b r) L i B T) : switched b r N t i := by
  obtain ⟨V,hV,hm,he⟩ := compensate hr ht hb h
  let D := insert t V
  have hd : D ⊆ Ico N i := insert_subset (mem_Ico.mpr ⟨hn,ht.trans_le h.start⟩)
    ((hV.trans h.interval).trans (Ico_subset_Ico (hn.trans ht.le) le_rfl))
  have hi := hn.trans (ht.trans_le h.start).le
  have hc := (card_le_card hV).trans h.size
  have hx (j) (hj : j ∈ T) : block j = block i ∧ N ≤ j ∧ D ⊆ Ico N j := by
    have hl := ht.trans_le (mem_Ico.mp (h.testInterval hj)).1
    refine ⟨(mem_earlier (h.tests hj)).2.2.1,hn.trans hl.le,insert_subset (mem_Ico.mpr ⟨hn,hl⟩) ?_⟩
    exact fun l hh => mem_Ico.mpr ⟨(mem_Ico.mp (hd (mem_insert_of_mem hh))).1,h.before l (hV hh) j hj⟩
  refine ⟨V,hV.trans h.choices,hc,hd,?_,fun _ hj =>
    twice_iff hr hN (hi.trans hj) (hd.trans (Ico_subset_Ico le_rfl hj)) hm,
    eventually_fails hd (insert_nonempty _ _),T,h.tests,h.length,?_,?_⟩
  · have hh := he.mul_left (state N D i)
    rw [mul_one,state,show insert t V = D from rfl, factor hi hd] at hh
    exact hh.symm
  · intro j hj
    obtain ⟨_,hl,hdj⟩ := hx j hj
    exact ⟨hdj,(twice_iff hr hN hl hdj hm).mpr (mem_earlier (h.tests hj)).2.1⟩
  refine loss h.large h.length (insert_nonempty _ _) ?_ hx ((card_insert_le t V).trans
    (Nat.succ_le_succ hc))
  intro l hl
  rcases mem_insert.mp hl with rfl | hl
  · exact hq.trans_lt (Nat.pow_lt_pow_right (by decide : 1 < 16) (Nat.lt_succ_self _))
  exact (scale (mem_earlier (h.choices (hV hl))).2.2.1).2

/-- Once t has been fixed, only a summable family of repeats can
resist all the simultaneous requirements. -/
theorem switch_sum (hr : r.Prime) (hN : HeadDynamics.head N = r)
    (hn : N ≤ t) (hb : b*q t ≡ 1 [MOD r]) :
    Summable (fun i => if repeatAt b r i ∧ ¬switched b r N t i then (1:ℝ)/q i else 0) := by
  let L := t + 1 + q t
  refine Summable.of_nonneg_of_le (fun _ => by split <;> positivity) (fun i => ?_)
    (SquareChoices.thin (repeatAt b r) (2*L))
  split
  · next h =>
      have hh : ¬good (repeatAt b r) (2*L) i := by
        intro hg
        obtain ⟨B,T,ha⟩ := arrange hg
        have hq : q t ≤ 16^(block i) := by
          refine le_trans ?_ (Nat.pow_le_pow_left (by decide : 8 ≤ 16) (block i))
          have := hg.2.2.1
          unfold L at this
          omega
        exact h.2 (switch hr hN hn (by unfold L; omega) hb hq ha)
      rw [ite_eq_left (And.intro h.1 hh)]
  split <;> positivity

private theorem fixed_choice (hw : WeakMullin) (hr : r.Prime) (hb : b ∈ Ico 2 r) (N : ℕ) :
    ∃ t ≥ N, b*q t ≡ 1 [MOD r] := by
  let : Fact r.Prime := ⟨hr⟩
  have hn : (b : ZMod r) ≠ 0 := by
    rw [Ne,ZMod.natCast_eq_zero_iff]
    obtain ⟨hl,hu⟩ := mem_Ico.mp hb
    exact fun hd => hu.not_ge (Nat.le_of_dvd (by omega) hd)
  obtain ⟨L,_,A,ha⟩ := representatives hw hr N
  obtain ⟨t,ht,he⟩ := ha.2.2 _ (inv_ne_zero hn)
  refine ⟨t,(mem_Ico.mp (ha.1 ht)).1,?_⟩
  rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_mul,he,Nat.cast_one,mul_inv_cancel₀ hn]

open RepeatFactors (counted)
open CofactorLists (listed)

/-- One choice t after the protected prefix works before the lists
and the cutoff are chosen. The further deletions depend on i. -/
theorem concentration (hw : WeakMullin) (hn : ¬MullinConjecture) :
    ∃ r : ℕ, r ∈ MissingPrimes ∧ ∃ b ∈ Ico 2 r, ∀ᶠ N in atTop,
      HeadDynamics.head N = r ∧ ∃ t ≥ N, b*q t ≡ 1 [MOD r] ∧
        ∀ F : ℕ → Finset ℕ, (∀ k, (F k).card ≤ 2^k) →
          ∀ c : ℝ, c < 1 / ((r:ℝ)*(r-2)) →
            ∃ᶠ x in atTop, c < mass (byPrime (fun i =>
              counted b r i ∧ ¬listed r F i ∧ switched b r N t i)) x := by
  obtain ⟨r,hr,hh,b,hb,hc⟩ := CofactorLists.concentration hw hn
  refine ⟨r,hr,b,hb,?_⟩
  filter_upwards [hh] with N hN
  obtain ⟨t,ht,he⟩ := fixed_choice hw hr.1 hb N
  refine ⟨hN,t,ht,he,fun F hf c hlt => ?_⟩
  let P (i : ℕ) := repeatAt b r i ∧ ¬switched b r N t i
  have hs := WindowEscape.transfer P ((switch_sum hr.1 hN ht he).congr (by intro i; simp [P,q]))
  have hu := GapDispersion.mass_remove
    (A := byPrime (fun i => counted b r i ∧ ¬listed r F i)) (B := byPrime P)
    (C := byPrime (fun i => counted b r i ∧ ¬listed r F i ∧ switched b r N t i)) (by
      rintro p ⟨i,rfl,hi,hl⟩ hn
      exact ⟨i,rfl,hi,hl,by_contra fun h => hn ⟨i,rfl,hi.1,h⟩⟩)
  obtain ⟨d,hcd,hd⟩ := exists_between hlt
  have hz := (zero_of_summable hs).eventually_lt_const (sub_pos.mpr hcd)
  refine ((hc F hf d hd).and_eventually (hu.and hz)).mono ?_
  rintro x ⟨hx,h1,h2⟩
  linarith

/-- The extra deletions may be interspersed with the tests, even
chosen separately for each test. Removing other choices congruent to
one at r cannot restore the original least factor at a repeat. -/
theorem no_repair (hr : r ∈ MissingPrimes) (hN : HeadDynamics.head N = r)
    (hn : N ≤ t) (hb : b*q t ≡ 1 [MOD r]) (ht : t < j) (hj : repeatAt b r j)
    (V : Finset ℕ) (hv : ∀ l ∈ V, q l ≡ 1 [MOD r]) :
    (state N (insert t V) j + 1).minFac = r ∧ r ≠ q j := by
  let W := (V ∩ Ico N j).erase t
  have he : state N (insert t V) j = state N (insert t W) j := by
    have hh : Ico N j \ insert t V = Ico N j \ insert t W := by
      ext l
      simp only [W,Finset.mem_sdiff,Finset.mem_insert,Finset.mem_erase,Finset.mem_inter]
      tauto
    rw [state,state,hh]
  have hw : (∏ l ∈ W, q l) ≡ 1 [MOD r] := by
    simpa using Nat.ModEq.prod (s := W) (f := q) (g := fun _ => 1)
      (fun l hl => hv l (mem_inter.mp (mem_erase.mp hl).2).1)
  have hc : b * removed (insert t W) ≡ 1 [MOD r] := by
    rw [removed,prod_insert (notMem_erase _ _),← mul_assoc]
    simpa using hb.mul hw
  have hd : insert t W ⊆ Ico N j := insert_subset (mem_Ico.mpr ⟨hn,ht⟩)
    ((erase_subset _ _).trans inter_subset_right)
  rw [he]
  exact ⟨(switch_iff hr.1 hN (hn.trans ht.le) hd hc).mpr hj.1,fun h => hr.2 _ h.symm⟩

/-- Even if validity is required only on the chosen test stages,
every one of them must be omitted. -/
theorem forced_deletions (hr : r ∈ MissingPrimes) (hN : HeadDynamics.head N = r)
    (hn : N ≤ t) (hb : b*q t ≡ 1 [MOD r]) (hT : ∀ j ∈ T, t < j ∧ repeatAt b r j)
    (V : Finset ℕ) (hv : ∀ l ∈ V, q l ≡ 1 [MOD r])
    (h : ∀ j ∈ T \ V, (state N (insert t V) j + 1).minFac = q j) : T ⊆ V := by
  intro j hj
  by_contra he
  obtain ⟨hm,hne⟩ := no_repair hr hN hn hb (hT j hj).1 (hT j hj).2 V hv
  exact hne (hm.symm.trans (h j (mem_sdiff.mpr ⟨hj,he⟩)))

end RetainedHits
