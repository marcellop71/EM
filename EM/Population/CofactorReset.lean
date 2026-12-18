import EM.Population.FeedbackSelection
import EM.Population.SecondChance

/-!
# Cofactor blocks that force a prime into the Euclid–Mullin sequence

For a fixed prime q put z = P(P+1) mod q. A nonzero cofactor c sends z to
(z/c)² + z/c. Any two distinct states a,b merge at c = -(a+b), unless a+b = 0.
Averaging these collisions gives a word of length O(√q) taking every state to zero.

See `docs/analysis/cofactor_reset_2026-12-17.md` for the two results and their limits.
-/

open Finset Mullin MullinGroup QuadraticStep BackwardLevels FeedbackSelection

namespace CofactorReset

variable {q : ℕ} [Fact q.Prime]

/-- The state records the numerator of the next accumulator. -/
def state (q n : ℕ) : ZMod q := sylvWalk (walkZ q n)

/-- Transition on the numerator for a nonzero cofactor. -/
def step (c z : ZMod q) : ZMod q := sylvWalk (z / c)

@[simp] theorem step_zero (c : ZMod q) : step c 0 = 0 := by
  simp [step, sylvWalk]

theorem state_succ {n : ℕ} {c : ZMod q} (hc : c ≠ 0) (h : (cofactor n : ZMod q) = c) :
    state q (n+1) = step c (state q n) := by
  have hw := walkZ_succ_mul_cofactor q n
  rw [h] at hw
  unfold state step
  rw [(eq_div_iff hc).mpr hw]

private def label (u : ZMod q × ZMod q) : ZMod q := -(u.1 + u.2)

private theorem merge {u : ZMod q × ZMod q} {c : ZMod q} (hc : c ≠ 0)
    (hu : label u = c) : step c u.1 = step c u.2 := by
  have hs : u.1/c + u.2/c = -1 := by
    rw [← add_div, div_eq_iff hc]
    unfold label at hu
    linear_combination -hu
  unfold step sylvWalk
  linear_combination (u.1/c - u.2/c) * hs

private def pairs (S : Finset (ZMod q)) (c : ZMod q) :=
  S.offDiag.filter (fun u => label u = c)

private theorem pair_info {S : Finset (ZMod q)} {u : ZMod q × ZMod q} {c : ZMod q}
    (hu : u ∈ pairs S c) : (u.1 ∈ S ∧ u.2 ∈ S ∧ u.1 ≠ u.2) ∧ label u = c :=
  ⟨mem_offDiag.mp (mem_filter.mp hu).1, (mem_filter.mp hu).2⟩

private theorem eq_of_first {u v : ZMod q × ZMod q}
    (hl : label u = label v) (he : u.1 = v.1) : u = v := by
  unfold label at hl
  rw [he, neg_inj, add_right_inj] at hl
  exact Prod.ext he hl

/-- Each ordered collision has at least one endpoint outside any set of representatives. -/
private theorem pair_bound (S : Finset (ZMod q)) {c : ZMod q} (hc : c ≠ 0) :
    (pairs S c).card ≤ 2 * (S.card - (S.image (step c)).card) := by
  obtain ⟨T, ht, hi, he⟩ := exists_subset_injOn_image_eq_of_surjOn
    (f := step c) (↑S) (S.image (step c)) (by rw [coe_image]; exact Set.surjOn_image _ _)
  have ht' : T ⊆ S := ht
  rw [← he, card_image_of_injOn hi, ← card_sdiff_of_subset ht',
    show 2 * (S \ T).card = ((univ : Finset Bool) ×ˢ (S \ T)).card by simp]
  let f (u : ZMod q × ZMod q) : Bool × ZMod q :=
    if u.1 ∈ T then (true,u.2) else (false,u.1)
  apply card_le_card_of_injOn f
  · intro u hu
    obtain ⟨⟨ha,hb,hne⟩,hl⟩ := pair_info hu
    refine mem_product.mpr ⟨mem_univ _, ?_⟩
    unfold f
    split_ifs with h
    · exact mem_sdiff.mpr ⟨hb, fun hh => hne (hi h hh (merge hc hl))⟩
    · exact mem_sdiff.mpr ⟨ha,h⟩
  · intro u hu v hv huv
    have hl := (pair_info hu).2.trans (pair_info hv).2.symm
    apply eq_of_first hl
    unfold f at huv
    split_ifs at huv <;> simp only [Prod.mk.injEq, Bool.true_eq_false,
      Bool.false_eq_true, false_and, true_and] at huv
    · unfold label at hl
      rwa [huv, neg_inj, add_left_inj] at hl
    · exact huv

/-- With s nonzero states and zero present, one letter removes at least
s²/(2(q-1)) states. -/
theorem one_step (S : Finset (ZMod q)) (hz : 0 ∈ S) :
    ∃ c : ZMod q, c ≠ 0 ∧ (S.card-1)^2 ≤
      2*(q-1)*(S.card - (S.image (step c)).card) := by
  let U := (univ : Finset (ZMod q)).erase 0
  have hu : U.Nonempty := ⟨1, mem_erase.mpr ⟨one_ne_zero,mem_univ _⟩⟩
  obtain ⟨c,hc,hmax⟩ := exists_max_image U (fun x => (pairs S x).card) hu
  have hc0 := (mem_erase.mp hc).1
  refine ⟨c, hc0, ?_⟩
  have huq : U.card = q-1 := by simp [U, ZMod.card]
  have hsum : S.offDiag.card = (∑ x ∈ U, (pairs S x).card) + (pairs S 0).card := by
    rw [show U = univ.erase 0 from rfl, sum_erase_add _ _ (mem_univ _)]
    exact card_eq_sum_card_fiberwise (f := label) (fun _ _ => mem_univ _)
  have hlo : (S.card-1)^2 + S.card ≤ S.offDiag.card + 1 := by
    have := card_pos.mpr (show S.Nonempty from ⟨0,hz⟩)
    rw [offDiag_card]
    obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le this
    rw [ht, Nat.add_sub_cancel_left]
    have he : (1+t)*(1+t) = (1+t) + (t^2+t) := by ring
    rw [he, Nat.add_sub_cancel_left]
    omega
  have hzero : (pairs S 0).card + 1 ≤ S.card := by
    have hb : (pairs S 0).card ≤ (S.erase 0).card := by
      apply card_le_card_of_injOn Prod.fst
      · intro u hu
        obtain ⟨⟨ha,_,hne⟩,hl⟩ := pair_info hu
        refine mem_erase.mpr ⟨fun h => hne ?_,ha⟩
        unfold label at hl
        rw [h,zero_add,neg_eq_zero] at hl
        exact h.trans hl.symm
      exact fun _ ha _ hb => eq_of_first ((pair_info ha).2.trans (pair_info hb).2.symm)
    have := card_erase_add_one hz
    omega
  calc
    _ ≤ ∑ x ∈ U, (pairs S x).card := by omega
    _ ≤ ∑ _x ∈ U, (pairs S c).card := sum_le_sum hmax
    _ = (q-1)*(pairs S c).card := by rw [sum_const, huq, smul_eq_mul]
    _ ≤ (q-1) * (2*(S.card - (S.image (step c)).card)) :=
      Nat.mul_le_mul_left _ (pair_bound S hc0)
    _ = _ := by ring

/-- Apply a block of cofactor residues in chronological order. -/
def run (w : List (ZMod q)) (z : ZMod q) : ZMod q :=
  w.foldl (fun x c => step c x) z

@[simp] theorem run_nil (z : ZMod q) : run [] z = z := rfl
@[simp] theorem run_cons (c : ZMod q) (w : List (ZMod q)) (z : ZMod q) :
    run (c::w) z = run w (step c z) := rfl
theorem run_append (u v : List (ZMod q)) (z : ZMod q) :
    run (u ++ v) z = run v (run u z) := List.foldl_append

@[simp] theorem run_zero (w : List (ZMod q)) : run w 0 = 0 := by
  induction w <;> simp_all

private theorem next_bound {s t Q n : ℕ} (ht : t ≤ s)
    (hs : n*s ≤ Q) (hd : s^2 ≤ Q*(s-t)) : (n+1)*t ≤ Q := by
  by_cases h : (n+1)*s ≤ Q
  · exact (Nat.mul_le_mul_left _ ht).trans h
  have hm := Nat.mul_le_mul_right (s-t) (Nat.le_of_not_ge h)
  have hp : 0 < s := Nat.pos_of_ne_zero (by intro he; simp [he] at h)
  have hh : s ≤ (n+1)*(s-t) := by
    apply Nat.le_of_mul_le_mul_left _ hp
    exact (by nlinarith [hd.trans hm])
  rw [Nat.mul_sub] at hh
  rw [add_mul n 1 s, one_mul] at hh
  omega

/-- After n suitably chosen letters there are at most 2(q-1)/n nonzero states. -/
theorem compress (q : ℕ) [Fact q.Prime] (n : ℕ) :
    ∃ w : List (ZMod q), w.length = n ∧ 0 ∉ w ∧
      n * ((univ.image (run w)).card - 1) ≤ 2*(q-1) := by
  induction n with
  | zero => exact ⟨[], rfl, by simp, by simp⟩
  | succ n ih =>
    obtain ⟨w, hw, hn, hb⟩ := ih
    let S := univ.image (run w)
    have hz : 0 ∈ S := mem_image.mpr ⟨0,mem_univ _,run_zero w⟩
    obtain ⟨c,hc,hd⟩ := one_step S hz
    refine ⟨w ++ [c], by simp [hw], by simp [hn,hc.symm], ?_⟩
    have he : univ.image (run (w ++ [c])) = S.image (step c) := by
      rw [show S = univ.image (run w) from rfl, image_image]
      exact congrArg (fun f => univ.image f) (funext fun z => run_append w [c] z)
    rw [he]
    have hpos : 0 < (S.image (step c)).card := card_pos.mpr
      ⟨0, mem_image.mpr ⟨0,hz,step_zero _⟩⟩
    have hle : (S.image (step c)).card ≤ S.card := card_image_le
    exact next_bound (s := S.card - 1) (by omega) hb (by
      rwa [show S.card - 1 - ((S.image (step c)).card - 1) =
        S.card - (S.image (step c)).card by omega])

/-- Once only k nonzero states remain, k more letters suffice. -/
private theorem finish (S : Finset (ZMod q)) (hz : 0 ∈ S) :
    ∃ w : List (ZMod q), w.length ≤ S.card-1 ∧ 0 ∉ w ∧ ∀ x ∈ S, run w x = 0 := by
  induction S using (measure (fun T : Finset (ZMod q) => T.card)).wf.induction with
  | h S ih =>
    by_cases h : S.card ≤ 1
    · refine ⟨[], Nat.zero_le _, by simp, fun x hx => ?_⟩
      exact card_le_one.mp h x hx 0 hz
    obtain ⟨c,hc,hd⟩ := one_step S hz
    let T := S.image (step c)
    have ht : T.card < S.card := by
      by_contra! hh
      have hzero : S.card - T.card = 0 := Nat.sub_eq_zero_of_le hh
      change (S.card-1)^2 ≤ 2*(q-1)*(S.card-T.card) at hd
      rw [hzero, mul_zero] at hd
      have : 0 < (S.card-1)^2 := by have : 0 < S.card-1 := by omega
                                    positivity
      omega
    have hzt : 0 ∈ T := mem_image.mpr ⟨0,hz,step_zero _⟩
    obtain ⟨w,hw,hn,hr⟩ := ih T ht hzt
    refine ⟨c::w, ?_, by simp [hn,hc.symm], fun x hx => hr _ (mem_image_of_mem _ hx)⟩
    rw [List.length_cons]
    have : 0 < T.card := card_pos.mpr ⟨0,hzt⟩
    omega

/-- A reset sends all possible numerators to zero, using only nonzero letters. -/
def Reset (w : List (ZMod q)) : Prop := 0 ∉ w ∧ ∀ z, run w z = 0

/-- A single short word works for all initial residues. -/
theorem short_reset (q : ℕ) [Fact q.Prime] :
    ∃ w : List (ZMod q), Reset w ∧ w.length ≤ 2*Nat.sqrt (2*(q-1))+1 := by
  let k := Nat.sqrt (2*(q-1))
  obtain ⟨w,hw,hn,hb⟩ := compress q (k+1)
  let S := univ.image (run w)
  have hz : 0 ∈ S := mem_image.mpr ⟨0,mem_univ _,run_zero w⟩
  have ht : S.card-1 < k+1 := Nat.lt_of_mul_lt_mul_left
    (hb.trans_lt (Nat.lt_succ_sqrt _))
  obtain ⟨v,hv,hnv,hr⟩ := finish S hz
  refine ⟨w ++ v, ⟨by simp [hn,hnv], fun z => ?_⟩, ?_⟩
  · rw [run_append]; exact hr _ (mem_image_of_mem _ (mem_univ _))
  · rw [List.length_append, hw]
    change k+1+v.length ≤ 2*k+1
    omega

/-- Exact occurrence in the discarded cofactors of the original orbit. -/
def Occurs (n : ℕ) (w : List (ZMod q)) : Prop :=
  ∀ i : ℕ, ∀ h : i < w.length, (cofactor (n+i) : ZMod q) = w[i]

theorem state_after {n : ℕ} {w : List (ZMod q)} (hn : 0 ∉ w) (ho : Occurs n w) :
    state q (n+w.length) = run w (state q n) := by
  induction w generalizing n with
  | nil => rfl
  | cons c w ih =>
    simp only [List.mem_cons, not_or] at hn
    have hh : Occurs (n+1) w := by
      intro i hi
      rw [show n+1+i = n+(i+1) by omega]
      exact ho (i+1) (by simp [hi])
    rw [List.length_cons, show n+(w.length+1) = n+1+w.length by omega,
      ih hn.2 hh, state_succ (Ne.symm hn.1) (ho 0 (by simp)), run_cons, Nat.add_zero]

private theorem in_bag {n : ℕ} (h : walkZ q n = 0) : HeadDynamics.InBag n q := by
  have hd := (ZMod.natCast_eq_zero_iff (prod n) q).mp h
  have hp : q.Prime := Fact.out
  clear h
  induction n with
  | zero =>
    have h2 : q = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd
    exact ⟨0, le_rfl, seq_zero.trans h2.symm⟩
  | succ n ih =>
    rw [prod_succ] at hd
    rcases hp.dvd_mul.mp hd with h|h
    · exact HeadDynamics.inBag_mono (ih h)
    · exact ⟨n+1, le_rfl, ((Nat.prime_dvd_prime_iff_eq hp (EuclidClasses.seq_nat_prime _)).mp h).symm⟩

/-- After a reset block the target is either in the bag or currently hit. -/
theorem bag_or_hit {n : ℕ} {w : List (ZMod q)} (hr : Reset w) (ho : Occurs n w) :
    HeadDynamics.InBag (n+w.length) q ∨ q ∣ prod (n+w.length) + 1 := by
  have hz := (state_after hr.1 ho).trans (hr.2 _)
  unfold state sylvWalk at hz
  rw [← mul_add_one, mul_eq_zero] at hz
  exact hz.imp in_bag (fun h => (dvd_euclid_iff_walkZ_eq_neg_one _ _).mpr
    (eq_neg_iff_add_eq_zero.mpr h))

/-- The extra nonzero letter prevents the terminal hit from being shielded. -/
theorem capture {n : ℕ} {w : List (ZMod q)} (hr : Reset w) (ho : Occurs n w)
    (ht : (cofactor (n+w.length) : ZMod q) ≠ 0) :
    HeadDynamics.InBag (n+w.length+1) q := by
  apply in_bag
  have hz := walkZ_succ_mul_cofactor q (n+w.length)
  rw [show sylvWalk (walkZ q (n+w.length)) = 0 from
    (state_after hr.1 ho).trans (hr.2 _)] at hz
  exact (mul_eq_zero.mp hz).resolve_right ht

/-- At the head, even a shielded hit is impossible. -/
theorem capture_head {n : ℕ} {w : List (ZMod q)} (hh : q = HeadDynamics.head n)
    (hr : Reset w) (ho : Occurs n w) : HeadDynamics.InBag (n+w.length+1) q := by
  rcases bag_or_hit hr ho with h|h
  · exact HeadDynamics.inBag_mono h
  by_cases hb : HeadDynamics.InBag (n+w.length) q
  · exact HeadDynamics.inBag_mono hb
  have he : HeadDynamics.head (n+w.length) = q := by
    refine le_antisymm (HeadDynamics.head_le ⟨Fact.out, hb⟩) ?_
    exact hh.le.trans (HeadDynamics.head_monotone (by omega))
  exact ⟨n+w.length+1, le_rfl,
    (HeadDynamics.seq_succ_eq_head_of_dvd (he.symm ▸ h)).trans he⟩

/-- The arithmetic condition left over by the construction. -/
def ResetAtHeads : Prop :=
  ∀ N, ∃ n ≥ N, ∃ w : List (ZMod (HeadDynamics.head n)),
    (let : Fact (HeadDynamics.head n).Prime := ⟨HeadDynamics.head_prime n⟩
     Reset w ∧ Occurs n w)

/-- Enough reset blocks at the current head would prove MC. -/
theorem mullin_of_resetAtHeads (h : ResetAtHeads) : MullinConjecture := by
  apply HeadDynamics.mullin_iff_head_captured_io.mpr
  intro N
  obtain ⟨n,hn,w,hw⟩ := h N
  let : Fact (HeadDynamics.head n).Prime := ⟨HeadDynamics.head_prime n⟩
  have hb := capture_head (q := HeadDynamics.head n) rfl hw.1 hw.2
  by_contra! hno
  have he := HeadDynamics.head_eq_of_no_capture (N := n)
    (show n ≤ n+w.length+1 by omega) (fun i hi => hno i (by omega))
  apply (HeadDynamics.head_missing (n+w.length+1)).2
  rw [he]
  exact hb


/-! ## A fixed-prime test using only distinct nonzero blocks -/

/-- The L cofactor residues starting at n. -/
def block (q L n : ℕ) (i : Fin L) : ZMod q := cofactor (n+i.val)

/-- A state that neither contains q nor hits q. -/
def safe (q : ℕ) [NeZero q] : Finset (ZMod q) :=
  ((univ : Finset (ZMod q)).erase 0).erase (-1)

theorem card_safe (q : ℕ) [Fact q.Prime] : (safe q).card = q-2 := by
  unfold safe
  rw [card_erase_of_mem (by simp), card_erase_of_mem (mem_univ _), card_univ, ZMod.card]
  omega

/-- At a missing prime the cofactor vanishes exactly at the exceptional hits. -/
theorem safe_of_nonzero (hmiss : q ∈ MissingPrimes) {n : ℕ}
    (hc : (cofactor n : ZMod q) ≠ 0) : walkZ q n ∈ safe q := by
  refine mem_erase.mpr ⟨?_,mem_erase.mpr ⟨missing_walkZ_ne_zero hmiss n,mem_univ _⟩⟩
  intro hh
  have hd := (dvd_euclid_iff_walkZ_eq_neg_one q n).mpr hh
  rw [← seq_mul_cofactor] at hd
  have hp : q.Prime := hmiss.1
  rcases hp.dvd_mul.mp hd with h|h
  · exact hmiss.2 _ ((Nat.prime_dvd_prime_iff_eq hp (EuclidClasses.seq_nat_prime _)).mp h).symm
  · exact hc ((ZMod.natCast_eq_zero_iff _ _).mpr h)

/-- The labels of a path are determined by its consecutive states. -/
def labels {L : ℕ} (x : Fin (L+1) → ↥(safe q)) (i : Fin L) : ZMod q :=
  sylvWalk (x i.castSucc).val / (x i.succ).val

/-- If q is missing then every nonzero cofactor block followed by another
nonzero letter comes from one of at most (q-2)^(L+1) paths. -/
theorem block_bound (hmiss : q ∈ MissingPrimes) (L : ℕ) (S : Finset ℕ)
    (hs : ∀ n ∈ S, ∀ i ≤ L, (cofactor (n+i) : ZMod q) ≠ 0) :
    (S.image (block q L)).card ≤ (q-2)^(L+1) := by
  let T := (univ : Finset (Fin (L+1) → ↥(safe q))).image labels
  have hsub : S.image (block q L) ⊆ T := by
    intro w hw
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hw
    let x (i : Fin (L+1)) : ↥(safe q) :=
      ⟨walkZ q (n+i.val), safe_of_nonzero hmiss (hs n hn i.val (by omega))⟩
    refine mem_image.mpr ⟨x,mem_univ _,?_⟩
    funext i
    change sylvWalk (walkZ q (n+i.val)) / walkZ q (n+i.val+1) =
      (cofactor (n+i.val) : ZMod q)
    rw [div_eq_iff (missing_walkZ_ne_zero hmiss _), mul_comm, walkZ_succ_mul_cofactor]
  refine (card_le_card hsub).trans (card_image_le.trans ?_)
  rw [card_univ, Fintype.card_fun, Fintype.card_coe, card_safe, Fintype.card_fin]

/-- Seeing more distinct blocks even once forces capture. -/
theorem capture_of_many_blocks (L : ℕ) (S : Finset ℕ)
    (hs : ∀ n ∈ S, ∀ i ≤ L, (cofactor (n+i) : ZMod q) ≠ 0)
    (hm : (q-2)^(L+1) < (S.image (block q L)).card) : q ∈ Set.range Mullin.seq := by
  by_contra h
  exact hm.not_ge (block_bound ⟨Fact.out,fun n he => h ⟨n,he⟩⟩ L S hs)

end CofactorReset
