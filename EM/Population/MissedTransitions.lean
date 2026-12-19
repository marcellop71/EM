import EM.Population.CubicMass
import EM.Population.SilentChoices
import EM.Population.QuadraticWindows

/-!
# Transitions at a hypothetical missed prime under Weak Mullin

Even after fixing a reduced progression away from q and applying the
two-sided generation tests, the ratios of recurrent transitions cover
every unit modulo q. At some recurrent state two different choices
each have divergent reciprocal sum. All stages refer to the seed 2.
-/

open Finset Mullin MullinGroup MultiplierPowers CubicMass CofactorReset
open scoped Classical

namespace MissedTransitions

/-- Reciprocal mass is measured using the multiplier at the transition. -/
noncomputable def weight (P : ℕ → Prop) (i : ℕ) : ℝ :=
  if P i then 1 / (seq (i+1) : ℝ) else 0

def Large (P : ℕ → Prop) : Prop := ¬ Summable (weight P)

private theorem nonneg (P : ℕ → Prop) (i : ℕ) : 0 ≤ weight P i := by
  unfold weight
  split <;> positivity

theorem Large.mono {P Q : ℕ → Prop} (h : Large P) (hPQ : ∀ i, P i → Q i) : Large Q := by
  intro hs
  apply h
  refine Summable.of_nonneg_of_le (nonneg _) (fun i => ?_) hs
  by_cases hi : P i
  · simp [weight,hi,hPQ i hi]
  simpa only [weight,ite_eq_right hi] using nonneg Q i

theorem Large.late {P : ℕ → Prop} (h : Large P) (N : ℕ) : ∃ i ≥ N, P i := by
  by_contra! hno
  apply h
  apply summable_of_ne_finset_zero (s := range N)
  intro i hi
  simp [weight,hno i (le_of_not_gt (mt mem_range.mpr hi))]

private theorem Large.fiber {P : ℕ → Prop} (h : Large P)
    {α : Type} [Fintype α] (f : ℕ → α) : ∃ x, Large (fun i => P i ∧ f i = x) := by
  classical
  by_contra! hn
  apply h
  have hh (x : α) : Summable (weight (fun i => P i ∧ f i = x)) := by
    exact of_not_not (hn x)
  refine (summable_sum (f := fun x => weight (fun i => P i ∧ f i = x))
    (s := univ) (fun x _ => hh x)).congr ?_
  intro i
  rw [sum_eq_single (f i)]
  · simp [weight]
  · intro y _ hne
    simp [weight,Ne.symm hne]
  · simp

/-- Removing the stages that fail the two factor tests costs finite mass. -/
theorem Large.branch {P : ℕ → Prop} (h : Large P) : Large (fun i => P i ∧ Branch i) := by
  intro hs
  apply h
  refine Summable.of_nonneg_of_le (nonneg _) (fun i => ?_)
    ((hs.add SquareCofactor.reciprocal_summable).add CubicMass.reciprocal_summable)
  by_cases hp : P i
  · by_cases hb : Branch i
    · simp only [weight,ite_eq_left hp,ite_eq_left (And.intro hp hb)]
      exact (le_add_of_nonneg_right (by split <;> positivity)).trans
        (le_add_of_nonneg_right (by split <;> positivity))
    have hh : IsSquare (QuadraticStep.cofactor i) ∨ Exceptional i := by
      by_cases hsq : IsSquare (QuadraticStep.cofactor i)
      · exact Or.inl hsq
      right
      have h2 := SquareCofactor.exists_passed hsq
      have h3 : seq (i+1) % 3 = 1 := by
        by_contra h3
        exact hb ⟨h2,fun e => False.elim (h3 e)⟩
      exact ⟨h3,of_not_not fun hthin => hb ⟨h2,fun _ => CubeCofactor.exists_passed hthin⟩⟩
    rcases hh with hh|hh <;> simp [weight,hp,hb,hh] <;> split_ifs <;> positivity
  simp [weight,hp]
  split_ifs <;> positivity

/-- At every finite depth we retain only stages of P meeting the factor
conditions, with generation tested inside that very family. -/
def retain (P : ℕ → Prop) (k : ℕ) : ℕ → Prop := both^[k] (fun i => P i ∧ Branch i)

theorem retain_sub {P : ℕ → Prop} {k i : ℕ} (h : retain P k i) : P i ∧ Branch i := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [retain,Function.iterate_succ_apply'] at h
    exact ih h.1

theorem Large.retain {P : ℕ → Prop} (h : Large P) (k : ℕ) :
    Large (MissedTransitions.retain P k) :=
  iterate_diverges (P := fun i => P i ∧ Branch i) h.branch k

variable {q : ℕ} [Fact q.Prime]

/-- Every nonzero multiplier class modulo q carries divergent mass in
any fixed reduced progression modulo M coprime to q. -/
theorem progression (hw : WeakMullin) {M b : ℕ} (hm : 0 < M)
    (hc : Nat.Coprime q M) (hb : Nat.Coprime b M) {a : ZMod q} (ha : a ≠ 0) :
    Large (fun i => seq (i+1) ≡ b [MOD M] ∧ multZ q i = a) := by
  have hq : q.Prime := Fact.out
  obtain ⟨u,hu,hv⟩ := Nat.chineseRemainder hc a.val b
  have h1 : Nat.Coprime u q := by
    rw [Nat.Coprime,hu.gcd_eq]
    exact (ZMod.isUnit_iff_coprime _ _).mp
      (by rw [ZMod.natCast_zmod_val]; exact isUnit_iff_ne_zero.mpr ha)
  have h2 : Nat.Coprime u M := by rw [Nat.Coprime,hv.gcd_eq]; exact hb
  have h3 : 1 < q*M := hq.one_lt.trans_le (Nat.le_mul_of_pos_right _ hm)
  have hh : Large (fun i => seq (i+1) ≡ u [MOD q*M]) := by
    intro hs
    apply SilentChoices.selected_ap hw h3 (h1.mul_right h2)
    exact hs.congr fun i => by by_cases h : seq (i+1) ≡ u [MOD q*M] <;> simp [weight,h]
  apply hh.mono
  intro i hi
  refine ⟨(hi.of_dvd (dvd_mul_left _ _)).trans hv,?_⟩
  have hu' := (hi.of_dvd (dvd_mul_right _ _)).trans hu
  exact ((ZMod.natCast_eq_natCast_iff _ _ _).mpr hu').trans (ZMod.natCast_zmod_val _)

/-- Stages with the indicated departure and multiplier. The arrival
is x*a by the walk recurrence. -/
def edge (M b : ℕ) (x a : ZMod q) (i : ℕ) : Prop :=
  (seq (i+1) ≡ b [MOD M] ∧ multZ q i = a) ∧ walkZ q i = x

theorem edge.arrival {M b i : ℕ} {x a : ZMod q} (h : edge M b x a i) :
    walkZ q (i+1) = x*a := by rw [walkZ_succ,h.2,h.1.2]

private theorem eventually_safe (hq : q ∈ MissingPrimes) :
    ∃ N, ∀ i ≥ N, walkZ q i ∈ safe q := by
  obtain ⟨N,hN⟩ := SecondChances.exists_stage_no_hit (Set.finite_singleton q)
  refine ⟨N,fun i hi => mem_erase.mpr ⟨?_,mem_erase.mpr
    ⟨missing_walkZ_ne_zero hq i,mem_univ _⟩⟩⟩
  exact mt (FeedbackSelection.dvd_euclid_iff_walkZ_eq_neg_one q i).mpr
    (hN i hi q (Set.mem_singleton _) hq.1)

/-- The same departure works at every fixed depth of the generation tests. -/
theorem transition (hw : WeakMullin) (hq : q ∈ MissingPrimes)
    {M b : ℕ} (hm : 0 < M) (hc : Nat.Coprime q M) (hb : Nat.Coprime b M)
    (a : ZMod q) (ha : a ≠ 0) :
    ∃ x ∈ safe q, x*a ∈ safe q ∧ ∀ k, Large (retain (edge M b x a) k) := by
  obtain ⟨x,hx⟩ := (progression hw hm hc hb ha).fiber (walkZ q)
  have he : Large (edge M b x a) := hx
  obtain ⟨N,hN⟩ := eventually_safe hq
  obtain ⟨i,hi,hi'⟩ := he.late N
  exact ⟨x,hi'.2 ▸ hN i hi,hi'.arrival ▸ hN (i+1) (by omega),he.retain⟩

private theorem two_choices {P : ZMod q → ZMod q → Prop}
    (h : ∀ a : ZMod q, a ≠ 0 → ∃ x ∈ safe q, x*a ∈ safe q ∧ P x a) :
    ∃ x ∈ safe q, ∃ a d : ZMod q, x*a ≠ x*d ∧ x*a ∈ safe q ∧ x*d ∈ safe q ∧
      P x a ∧ P x d := by
  classical
  choose! f hf using h
  let U := (univ : Finset (ZMod q)).erase 0
  have hn : ∀ a ∈ U, a ≠ 0 := fun _ h => (mem_erase.mp h).1
  have hcard : (safe q).card < U.card := by
    rw [card_safe]
    unfold U
    rw [card_erase_of_mem (mem_univ _),card_univ,ZMod.card]
    have := (Fact.out : q.Prime).two_le
    omega
  obtain ⟨a,ha,d,hd,had,hfd⟩ := exists_ne_map_eq_of_card_lt_of_maps_to hcard
    (f := f) (fun u hu => (hf u (hn u hu)).1)
  obtain ⟨hx,hxa,hA⟩ := hf a (hn a ha)
  obtain ⟨_,hxd,hD⟩ := hf d (hn d hd)
  rw [← hfd] at hxd hD
  have hx0 := (mem_erase.mp (mem_erase.mp hx).2).1
  exact ⟨f a,hx,a,d,fun h => had (mul_left_cancel₀ hx0 h),hxa,hxd,hA,hD⟩

/-- Some state has two genuinely different successors. Both transitions
have divergent reciprocal mass after any fixed number of tests. -/
theorem fork (hw : WeakMullin) (hq : q ∈ MissingPrimes)
    {M b : ℕ} (hm : 0 < M) (hc : Nat.Coprime q M) (hb : Nat.Coprime b M) :
    ∃ x ∈ safe q, ∃ a d : ZMod q, x*a ≠ x*d ∧ x*a ∈ safe q ∧ x*d ∈ safe q ∧
      ∀ k, Large (retain (edge M b x a) k) ∧ Large (retain (edge M b x d) k) := by
  obtain ⟨x,hx,a,d,hne,ha,hd,hA,hD⟩ := two_choices
    (P := fun x a => ∀ k, Large (retain (edge M b x a) k)) (transition hw hq hm hc hb)
  exact ⟨x,hx,a,d,hne,ha,hd,fun k => ⟨hA k,hD k⟩⟩

/-- The endpoints of transitions which survive every fixed depth.
Membership at one end does not require divergence at the other time
with the weight of the following multiplier. -/
noncomputable def vertices (q M b : ℕ) [Fact q.Prime] : Finset (ZMod q) :=
  (safe q).filter fun z => ∃ x a : ZMod q, (z = x ∨ z = x*a) ∧
    ∀ k, Large (retain (edge M b x a) k)

/-- The off-diagonal ratios cover every unit except possibly 1. -/
theorem spread (hw : WeakMullin) (hq : q ∈ MissingPrimes)
    {M b : ℕ} (hm : 0 < M) (hc : Nat.Coprime q M) (hb : Nat.Coprime b M) :
    let s := (vertices q M b).card
    q-2 ≤ s*(s-1) ∧ s ≤ q-2 := by
  let V := vertices q M b
  let U := ((univ : Finset (ZMod q)).erase 0).erase 1
  have he : U.card = q-2 := by
    unfold U
    rw [card_erase_of_mem (by simp),card_erase_of_mem (mem_univ _),card_univ,ZMod.card]
    omega
  have hu : U ⊆ V.offDiag.image (fun z => z.2 / z.1) := by
    intro a ha
    obtain ⟨ha1,ha'⟩ := mem_erase.mp ha
    obtain ⟨x,hx,hy,hg⟩ := transition hw hq hm hc hb a (mem_erase.mp ha').1
    have hx0 := (mem_erase.mp (mem_erase.mp hx).2).1
    have hne : x ≠ x*a := fun h => ha1 (mul_left_cancel₀ hx0 (h.symm.trans (mul_one x).symm))
    have hx' : x ∈ V := mem_filter.mpr ⟨hx,x,a,Or.inl rfl,hg⟩
    have hy' : x*a ∈ V := mem_filter.mpr ⟨hy,x,a,Or.inr rfl,hg⟩
    exact mem_image.mpr ⟨(x,x*a),mem_offDiag.mpr ⟨hx',hy',hne⟩,
      (div_eq_iff hx0).mpr (mul_comm _ _)⟩
  have h := (card_le_card hu).trans card_image_le
  rw [he,offDiag_card] at h
  refine ⟨?_,(card_le_card (filter_subset _ (safe q))).trans (card_safe q).le⟩
  change q-2 ≤ V.card*(V.card-1)
  rwa [Nat.mul_sub,Nat.mul_one]

/-- Every proposed deterministic update from the current product residue
is wrong on a set of divergent reciprocal mass in the given progression. -/
theorem errors (hw : WeakMullin) (hq : q ∈ MissingPrimes)
    {M b : ℕ} (hm : 0 < M) (hc : Nat.Coprime q M) (hb : Nat.Coprime b M)
    (F : ZMod q → ZMod q) :
    Large (fun i => seq (i+1) ≡ b [MOD M] ∧ Branch i ∧ walkZ q (i+1) ≠ F (walkZ q i)) := by
  obtain ⟨x,_,a,d,hne,_,_,hh⟩ := fork hw hq hm hc hb
  obtain ⟨h1,h2⟩ := hh 0
  have aux (u : ZMod q) (hu : x*u ≠ F x) (h : Large (retain (edge M b x u) 0)) :
      Large (fun i => seq (i+1) ≡ b [MOD M] ∧ Branch i ∧ walkZ q (i+1) ≠ F (walkZ q i)) := by
    apply h.mono
    intro i hi
    obtain ⟨he,hb'⟩ := retain_sub hi
    exact ⟨he.1.1,hb',by rw [he.arrival,he.2]; exact hu⟩
  by_cases ha : x*a = F x
  · exact aux d (fun hd => hne (ha.trans hd.symm)) h2
  exact aux a ha h1

/-- A fixed transition recurs when the multiplier is required to act
as the identity modulo any prescribed positive M coprime to q. -/
def Persistent (x a : ZMod q) : Prop :=
  ∀ M : ℕ, 0 < M → Nat.Coprime q M → Large (edge M 1 x a)

/-- Choose the departure before the auxiliary modulus. If each possible
departure failed at one modulus, their product would exclude them all. -/
theorem persistent (hw : WeakMullin) (hq : q ∈ MissingPrimes)
    (a : ZMod q) (ha : a ≠ 0) :
    ∃ x ∈ safe q, x*a ∈ safe q ∧ Persistent x a := by
  classical
  by_contra hn
  have bad (x : ZMod q) : ∃ M : ℕ, 0 < M ∧ Nat.Coprime q M ∧
      (x ∈ safe q → x*a ∈ safe q → ¬ Large (edge M 1 x a)) := by
    by_cases h : x ∈ safe q ∧ x*a ∈ safe q
    · have hp : ¬ Persistent x a := fun e => hn ⟨x,h.1,h.2,e⟩
      unfold Persistent at hp
      push Not at hp
      obtain ⟨M,hm,hc,hbad⟩ := hp
      exact ⟨M,hm,hc,fun _ _ => hbad⟩
    exact ⟨1,by decide,Nat.coprime_one_right _,fun hx hy => False.elim (h ⟨hx,hy⟩)⟩
  choose m hm using bad
  let M := ∏ x, m x
  have hM : 0 < M := prod_pos fun x _ => (hm x).1
  have hcop : Nat.Coprime q M := Nat.coprime_prod_right_iff.mpr fun x _ => (hm x).2.1
  obtain ⟨x,hx,hy,hg⟩ := transition hw hq hM hcop (Nat.coprime_one_left M) a ha
  apply (hm x).2.2 hx hy
  apply (hg 0).mono
  intro i hi
  have he := (retain_sub hi).1
  exact ⟨⟨he.1.1.of_dvd (dvd_prod_of_mem m (mem_univ x)),he.1.2⟩,he.2⟩

theorem persistent_fork (hw : WeakMullin) (hq : q ∈ MissingPrimes) :
    ∃ x ∈ safe q, ∃ a d : ZMod q, x*a ≠ x*d ∧ x*a ∈ safe q ∧ x*d ∈ safe q ∧
      Persistent x a ∧ Persistent x d :=
  two_choices (persistent hw hq)

open QuadraticStep

/-- At these stages both the multiplier and the discarded cofactor
are 1 modulo the entire prescribed earlier running product. -/
theorem Persistent.at_prefix {x a : ZMod q} (h : Persistent x a) (hq : q ∈ MissingPrimes)
    (N B k : ℕ) :
    ∃ i ≥ max N B, retain (edge (prod N) 1 x a) k i ∧
      cofactor i ≡ 1 [MOD prod N] ∧ walkZ q (i+1) = x*a := by
  have hcop := hq.1.coprime_iff_not_dvd.mpr (missing_not_dvd_prod hq N)
  have hpos : 0 < prod N := by have := prod_ge_two N; omega
  obtain ⟨i,hi,he⟩ := ((h _ hpos hcop).retain k).late (max N B)
  have he' := (retain_sub he).1
  refine ⟨i,hi,he,?_,he'.arrival⟩
  have hd := HeadDynamics.prod_dvd_prod_of_le ((le_max_left N B).trans hi)
  have hm := he'.1.1.symm.mul_right (cofactor i)
  rw [one_mul,seq_mul_cofactor] at hm
  exact hm.trans (by
    rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_add,(ZMod.natCast_eq_zero_iff _ _).mpr hd,zero_add])

open QuadraticWindows

private theorem walk_window (q i L : ℕ) :
    walkZ q i * (window i L : ZMod q) = walkZ q (i+L) := by
  rw [walkZ,walkZ,← Nat.cast_mul,window_spec]

/-- At a prescribed prefix the multiplier and the cofactor both reduce
to one, and the factor restrictions hold. -/
def agrees (N i : ℕ) : Prop :=
  N ≤ i ∧ Branch i ∧ seq (i+1) ≡ 1 [MOD prod N] ∧ cofactor i ≡ 1 [MOD prod N]

/-- The nontrivial ratio is fixed before the prefix and length bounds.
The two windows of actual consecutive multipliers differ by a one-step shift. -/
theorem shifted_return (hw : WeakMullin) (hq : q ∈ MissingPrimes) :
    ∃ x ∈ safe q, ∃ u : ZMod q, u ≠ 0 ∧ u ≠ 1 ∧ ∀ N B : ℕ, ∃ i L : ℕ,
      B ≤ i ∧ B < L ∧ agrees N i ∧ agrees N (i+L) ∧
      walkZ q i = x ∧ walkZ q (i+L) = x ∧
      (window i L : ZMod q) = 1 ∧ (window (i+1) L : ZMod q) = u := by
  obtain ⟨x,hx,a,d,hne,hy,hz,hA,hD⟩ := persistent_fork hw hq
  have hx0 := (mem_erase.mp (mem_erase.mp hx).2).1
  have hy0 := (mem_erase.mp (mem_erase.mp hy).2).1
  have hz0 := (mem_erase.mp (mem_erase.mp hz).2).1
  refine ⟨x,hx,(x*d)/(x*a),div_ne_zero hz0 hy0,
    fun h => hne ((div_eq_one_iff_eq hy0).mp h).symm,fun N B => ?_⟩
  obtain ⟨i,hi,hi',hci,hyi⟩ := hA.at_prefix hq N B 0
  obtain ⟨j,hj,hj',hcj,hzj⟩ := hD.at_prefix hq N (i+B+1) 0
  obtain ⟨ei,bi⟩ := retain_sub hi'
  obtain ⟨ej,bj⟩ := retain_sub hj'
  obtain ⟨L,rfl⟩ := Nat.exists_eq_add_of_le (show i ≤ j by omega)
  refine ⟨i,L,by omega,by omega,⟨by omega,bi,ei.1.1,hci⟩,⟨by omega,bj,ej.1.1,hcj⟩,
    ei.2,ej.2,?_,?_⟩
  · have he := walk_window q i L
    rw [ei.2,ej.2] at he
    exact mul_left_cancel₀ hx0 (he.trans (mul_one x).symm)
  · apply (eq_div_iff hy0).mpr
    rw [mul_comm,← hyi,walk_window,show i+1+L = i+L+1 by omega,hzj]

/-- For some fixed prefix, restrict to multipliers that are 1 modulo
its running product. On this set of later stages the next residue
is determined by the current one. -/
def StableAt (q : ℕ) : Prop :=
  ∃ N, ∀ i ≥ N, ∀ j ≥ N, seq (i+1) ≡ 1 [MOD prod N] → seq (j+1) ≡ 1 [MOD prod N] →
    walkZ q i = walkZ q j → walkZ q (i+1) = walkZ q (j+1)

theorem stable_of_capture (h : q ∈ Set.range seq) : StableAt q := by
  obtain ⟨N,hN⟩ := h
  have hz (i : ℕ) (hi : N ≤ i) : walkZ q i = 0 :=
    inBag_iff_zero.mp ⟨N,hi,hN⟩
  exact ⟨N,fun i hi j hj _ _ _ => (hz (i+1) (by omega)).trans (hz (j+1) (by omega)).symm⟩

/-- This condition alone does not exclude the perpetual-primality scenario. -/
theorem stable_of_prime_tail {N : ℕ} (h : AutonomousBranch.PerpetualPrimality N) (r : ℕ) :
    StableAt r := by
  refine ⟨N,fun i hi j hj _ _ he => ?_⟩
  rw [AutonomousBranch.perpetual_walkZ_succ r h hi,
    AutonomousBranch.perpetual_walkZ_succ r h hj,he]

/-- Under Weak Mullin, stability on one such progression detects capture. -/
theorem capture_iff (hw : WeakMullin) : q ∈ Set.range seq ↔ StableAt q := by
  refine ⟨stable_of_capture,fun hs => ?_⟩
  by_contra hn
  have hq : q ∈ MissingPrimes := ⟨Fact.out,fun n he => hn ⟨n,he⟩⟩
  obtain ⟨N,hN⟩ := hs
  obtain ⟨x,_,a,d,hne,_,_,ha,hd⟩ := persistent_fork hw hq
  obtain ⟨i,hi,hi',_,hei⟩ := ha.at_prefix hq N 0 0
  obtain ⟨j,hj,hj',_,hej⟩ := hd.at_prefix hq N 0 0
  have ei := (retain_sub hi').1
  have ej := (retain_sub hj').1
  exact hne (hei.symm.trans ((hN i (by omega) j (by omega) ei.1.1 ej.1.1
    (ei.2.trans ej.2.symm)).trans hej))

theorem mullin_iff :
    MullinConjecture ↔ WeakMullin ∧ ∀ r : ℕ, r.Prime → StableAt r := by
  constructor
  · intro h
    refine ⟨mc_implies_wm h,fun r hr => ?_⟩
    let : Fact r.Prime := ⟨hr⟩
    exact stable_of_capture (h r ((isPrime_iff_natPrime _).mpr hr))
  rintro ⟨hw,hs⟩ r hr
  have hp := (isPrime_iff_natPrime _).mp hr
  let : Fact r.Prime := ⟨hp⟩
  exact (capture_iff hw).mpr (hs r hp)

end MissedTransitions
