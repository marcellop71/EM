import EM.Population.CompanionPrimes

/-!
# Simultaneous conditions on a family of missed primes

At every hit require a minimum reciprocal mass in the same interval.
At hits with a sufficiently small winner also require many witnesses
outside every power kernel. Repeatedly discard primes failing either
condition, recomputing the tests on the remaining family. The reciprocal
sum lost in all rounds combined is bounded independently of the family.
-/

open Finset Mullin EuclidClasses CompanionPrimes
open GapCharges (choice)
open scoped Classical

noncomputable section
namespace SharedHits

variable {i p k n : ℕ} (R : ℕ → ℕ → Prop) (w : ℕ → ℤ) (D : ℝ)

/-- Give the j-th interval above the winner a fraction 1/((j+1)(j+2)). -/
def share (j : ℕ) : ℝ := 1 / ((j:ℝ)+1) - 1 / ((j:ℝ)+2)

private theorem share_pos (j : ℕ) : 0 < share j :=
  sub_pos.mpr (one_div_lt_one_div_of_lt (by positivity) (by linarith))

theorem shares (J : Finset ℕ) : ∑ j ∈ J, share j ≤ 1 := by
  obtain ⟨n,hs⟩ := J.exists_nat_subset_range
  refine (sum_le_sum_of_subset_of_nonneg hs (fun j _ _ => (share_pos j).le)).trans ?_
  have he (m : ℕ) : ∑ j ∈ range m, share j = 1 - 1/((m:ℝ)+1) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ,ih,share,Nat.cast_succ,add_assoc (m:ℝ)]
      ring_nf
  rw [he]
  exact sub_le_self _ (by positivity)

def offset (i p : ℕ) := Nat.log 16 p - Nat.log 16 (choice i)

/-- The target counts p itself. It is a condition even when the small
winner hypothesis of the power test is unavailable. -/
def rich (i p : ℕ) :=
  D / cost i * share (offset i p) ≤ ∑ r ∈ insert p (peers R w i p), (1:ℝ)/r

private theorem offset_eq {p r : ℕ} (hp : hit R i p) (hr : hit R i r)
    (he : offset i r = offset i p) : Nat.log 16 r = Nat.log 16 p := by
  have hl (t : ℕ) (ht : hit R i t) : Nat.log 16 (choice i) ≤ Nat.log 16 t := by
    apply Nat.log_mono_right
    exact guardian_min_candidate_factor (Nat.mem_primeFactors.mpr ⟨ht.1,ht.2.1,by omega⟩)
  have := hl p hp
  have := hl r hr
  unfold offset at he
  omega

theorem sparse_stage (hd : 0 ≤ D) (i : ℕ) (F : Finset ℕ)
    (hf : ∀ p ∈ F, hit R i p ∧ ¬rich R w D i p) :
    ∑ p ∈ F, (1:ℝ)/p ≤ D / cost i := by
  have hm (p : ℕ) (hp : p ∈ F) : offset i p ∈ F.image (offset i) := mem_image_of_mem _ hp
  rw [← sum_fiberwise_of_maps_to hm]
  calc
    _ ≤ ∑ j ∈ F.image (offset i), D / cost i * share j := by
      apply sum_le_sum
      intro j hj
      let U := F.filter fun p => offset i p = j
      have hne : U.Nonempty := by
        obtain ⟨p,hp,rfl⟩ := mem_image.mp hj
        exact ⟨p,mem_filter.mpr ⟨hp,rfl⟩⟩
      obtain ⟨p,hp,hw⟩ := exists_max_image U w hne
      obtain ⟨hpF,hj'⟩ := mem_filter.mp hp
      have hs : U ⊆ insert p (peers R w i p) := by
        intro r hr
        by_cases he : r = p
        · exact mem_insert.mpr (.inl he)
        obtain ⟨hrF,hrj⟩ := mem_filter.mp hr
        have hlog := offset_eq R (hf p hpF).1 (hf r hrF).1 (hrj.trans hj'.symm)
        refine mem_insert_of_mem (mem_filter.mpr ⟨mem_range.mpr ?_,(hf r hrF).1,hlog,he,hw r hr⟩)
        rw [← hlog]
        exact Nat.lt_pow_succ_log_self (by decide) _
      change ∑ r ∈ U, (1:ℝ)/r ≤ _
      rw [← hj']
      exact (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)).trans
        (le_of_not_ge (hf p hpF).2)
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_of_le_one_right (div_nonneg hd (cost_pos _).le) (shares _)

def sparse (p : ℕ) := ∃ i, hit R i p ∧ ¬rich R w D i p

theorem sparse_bound (hd : 0 ≤ D) (F : Finset ℕ) (hf : ∀ p ∈ F, sparse R w D p) :
    ∑ p ∈ F, (1:ℝ)/p ≤ D :=
  union_bound (B := fun i p => hit R i p ∧ ¬rich R w D i p) hd (sparse_stage R w D hd) F hf


/-- Both requirements are monotone in the available companions. -/
def passes (A : ℕ → Prop) (p : ℕ) :=
  ∀ i, p ∣ prod i+1 → rich (fun _ => A) 0 D i p ∧
    (far i p → escapes (fun _ => A) 0 i p)

private theorem inherit_tests {A : ℕ → Prop} (_hp : hit R i p)
    (hs : ∀ r ∈ peers R w i p, A r)
    (ht : rich R w D i p ∧ (far i p → escapes R w i p)) :
    rich (fun _ => A) 0 D i p ∧ (far i p → escapes (fun _ => A) 0 i p) := by
  have sub : peers R w i p ⊆ peers (fun _ => A) 0 i p := by
    intro r hr
    obtain ⟨hb,⟨h1,h2,_⟩,hl,hn,_⟩ := mem_filter.mp hr
    exact mem_filter.mpr ⟨hb,⟨h1,h2,hs r hr⟩,hl,hn,le_rfl⟩
  refine ⟨le_trans ht.1 (sum_le_sum_of_subset_of_nonneg (insert_subset_insert p sub)
    (fun _ _ _ => by positivity)),?_⟩
  intro hf d hd hd'
  obtain ⟨B,hB,hc,h⟩ := ht.2 hf d hd hd'
  exact ⟨B,hB.trans sub,hc,h⟩

variable (P : ℕ → Prop)

/-- Discard failures simultaneously, starting from any family of primes. -/
def live : ℕ → ℕ → Prop
  | 0, p => p.Prime ∧ P p
  | n+1, p => live n p ∧ passes D (live n) p

def core (p : ℕ) := ∀ n, live D P n p
def removed (p : ℕ) := p.Prime ∧ P p ∧ ¬core D P p

theorem core_sub (h : core D P p) : p.Prime ∧ P p := h 0

private theorem earlier {m : ℕ} (hm : m ≤ n) (h : live D P n p) : live D P m p := by
  induction n, hm using Nat.le_induction with
  | base => exact h
  | succ n _ ih =>
    rw [live] at h
    exact ih h.1

private def death (p : ℕ) :=
  if h : ∃ n, ¬live D P n p then Nat.find h else 0

private theorem dies (hp : ¬core D P p) : ¬live D P (death D P p) p := by
  have ha : ∃ n, ¬live D P n p := not_forall.mp hp
  rw [death,dite_eq_left ha]
  exact Nat.find_spec ha

private theorem before (hp : removed D P p) (hn : n < death D P p) : live D P n p := by
  have ha : ∃ n, ¬live D P n p := not_forall.mp hp.2.2
  rw [death,dite_eq_left ha] at hn
  exact not_not.mp (Nat.find_min ha hn)

/-- A finite interval eventually stops changing. -/
theorem stable (hp : core D P p) : passes D (core D P) p := by
  let F := range (16^(Nat.log 16 p+1))
  let m := ∑ r ∈ F, death D P r
  have hh := hp (m+1)
  rw [live] at hh
  intro i hi
  refine inherit_tests (fun _ => live D P m) 0 D
    ⟨(core_sub D P hp).1,hi,hp m⟩ ?_ (hh.2 i hi)
  intro r hr
  obtain ⟨hr,⟨_,_,hl⟩,_⟩ := mem_filter.mp hr
  by_contra hn
  have hle : death D P r ≤ m :=
    single_le_sum (f := death D P) (fun _ _ => Nat.zero_le _) hr
  exact dies D P hn (earlier D P hle hl)

private def priority (p : ℕ) : ℤ := -(death D P p : ℤ)

/-- At the first failure of p all primes removed simultaneously or later
are still available as witnesses. Earlier removals do not count. -/
private theorem charge (hp : removed D P p) :
    sparse (fun _ => removed D P) (priority D P) D p ∨
    exceptional (fun _ => removed D P) (priority D P) p := by
  have hh := dies D P hp.2.2
  cases he : death D P p with
  | zero =>
    rw [he,live] at hh
    exact (hh ⟨hp.1,hp.2.1⟩).elim
  | succ n =>
    rw [he,live] at hh
    have hl := before D P hp (show n < death D P p by omega)
    by_contra! h
    apply hh
    refine ⟨hl,fun i hi => ?_⟩
    have hitp : hit (fun _ => removed D P) i p := ⟨hp.1,hi,hp⟩
    apply inherit_tests _ (priority D P) D hitp
    · intro r hr
      obtain ⟨_,⟨_,_,hr⟩,_,_,hw⟩ := mem_filter.mp hr
      exact before D P hr (by unfold priority at hw; omega)
    exact ⟨Classical.byContradiction fun hn => h.1 ⟨i,hitp,hn⟩,
      fun hf => Classical.byContradiction fun hn => h.2 ⟨i,hitp,hf,hn⟩⟩


/-- All removals together cost a bounded reciprocal sum. -/
theorem removed_bound (hd : 0 ≤ D) (F : Finset ℕ) (hf : ∀ p ∈ F, removed D P p) :
    ∑ p ∈ F, (1:ℝ)/p ≤ D + 128 := by
  let R : ℕ → ℕ → Prop := fun _ => removed D P
  let A := F.filter (sparse R (priority D P) D)
  have h1 := sparse_bound R (priority D P) D hd A fun _ h => (mem_filter.mp h).2
  have h2 := CompanionPrimes.bound R (priority D P) (F \ A) fun p hp => by
    obtain ⟨hpF,hn⟩ := mem_sdiff.mp hp
    exact (charge D P (hf p hpF)).resolve_left fun hs => hn (mem_filter.mpr ⟨hpF,hs⟩)
  have h3 := sum_sdiff (f := fun p : ℕ => (1:ℝ)/p) (filter_subset (sparse R (priority D P) D) F)
  linarith

theorem removed_summable (hd : 0 ≤ D) :
    Summable (fun p => if removed D P p then (1:ℝ)/p else 0) := by
  apply summable_of_sum_le (c := D+128)
  · intro p; simp only [Pi.zero_apply]; split <;> positivity
  intro F
  rw [← sum_filter]
  exact removed_bound D P hd _ fun _ h => (mem_filter.mp h).2

/-- Convergence on a family of primes is decided by its core. -/
theorem summable_iff (hd : 0 ≤ D) :
    Summable (fun p => if p.Prime ∧ P p then (1:ℝ)/p else 0) ↔
    Summable (fun p => if core D P p then (1:ℝ)/p else 0) := by
  constructor
  · intro h
    apply Summable.of_nonneg_of_le _ _ h
    · intro p; split <;> positivity
    intro p
    by_cases hc : core D P p
    · rw [ite_eq_left hc,ite_eq_left (core_sub D P hc)]
    rw [ite_eq_right hc]
    split <;> positivity
  intro h
  apply Summable.of_nonneg_of_le _ _ (h.add (removed_summable D P hd))
  · intro p; split <;> positivity
  intro p
  by_cases hp : p.Prime ∧ P p
  · rw [ite_eq_left hp]
    by_cases hc : core D P p
    · rw [ite_eq_left hc]
      exact le_add_of_nonneg_right (by split <;> positivity)
    have hr : removed D P p := ⟨hp.1,hp.2,hc⟩
    rw [ite_eq_left hr]
    exact le_add_of_nonneg_left (by split <;> positivity)
  rw [ite_eq_right hp]
  exact add_nonneg (by split <;> positivity) (by split <;> positivity)

/-- At a hit with a small winner, few core companions of p realize every
unit modulo p² by products without repetition, after any allowed deletion. -/
theorem core_complete (hk : 40 ≤ Nat.log 16 p) (hp : core D P p)
    (hi : p ∣ prod i+1) (hf : far i p) : complete (fun _ => core D P) 0 i p :=
  realize_of_escapes _ _ hk ⟨(core_sub D P hp).1,hi,hp⟩ ((stable D P hp i hi).2 hf)

/-- **Weak Mullin on the core.** For every D ≥ 0 it suffices to sum over
crowded primes all of whose hits pass both tests within the same family. -/
theorem weak_iff_core (hd : 0 ≤ D) : WeakMullin ↔
    Summable (fun p => if core D GapCharges.crowded p then (1:ℝ)/p else 0) := by
  rw [GapCharges.weak_iff_crowded,← summable_iff D GapCharges.crowded hd]
  refine iff_of_eq (congrArg Summable (funext fun p => ?_))
  by_cases hc : GapCharges.crowded p
  · rw [ite_eq_left hc,ite_eq_left ⟨hc.1,hc⟩]
  rw [ite_eq_right hc,ite_eq_right fun h => hc h.2]

/-- **Two hits of a core prime.** At hits with small winners each hit has more
than 8^k core companions of the same size, and the companions common to both
are limited by the bit length of the product of the choices in between. -/
theorem fresh {u v m : ℕ} (hp : core D P p) (hk : 1 ≤ Nat.log 16 p) (huv : u < v)
    (hu : p ∣ prod u+1) (hv : p ∣ prod v+1) (fu : far u p) (fv : far v p)
    (hm : WindowEscape.segment u v ≤ 2^m) :
    ∃ Bu Bv : Finset ℕ, 8^(Nat.log 16 p) < Bu.card ∧ 8^(Nat.log 16 p) < Bv.card ∧
      (∀ r ∈ Bu, core D P r ∧ r ∣ prod u+1 ∧ Nat.log 16 r = Nat.log 16 p) ∧
      (∀ r ∈ Bv, core D P r ∧ r ∣ prod v+1 ∧ Nat.log 16 r = Nat.log 16 p) ∧
      (Nat.log 16 p+1) * (Bu ∩ Bv).card ≤ m := by
  have h16 : 16 ≤ p := by
    calc
      16 = 16^1 := by norm_num
      _ ≤ 16^(Nat.log 16 p) := Nat.pow_le_pow_right (by decide) hk
      _ ≤ p := Nat.pow_log_le_self _ (core_sub D P hp).1.ne_zero
  obtain ⟨Bu,hBu,cu,-⟩ := (stable D P hp u hu).2 fu 1 (by decide) (by omega)
  obtain ⟨Bv,hBv,cv,-⟩ := (stable D P hp v hv).2 fv 1 (by decide) (by omega)
  have mem {i : ℕ} {r : ℕ} (hr : r ∈ peers (fun _ => core D P) 0 i p) :
      core D P r ∧ r ∣ prod i+1 ∧ Nat.log 16 r = Nat.log 16 p := by
    obtain ⟨_,⟨_,hd,hc⟩,hl,_⟩ := mem_filter.mp hr
    exact ⟨hc,hd,hl⟩
  refine ⟨Bu,Bv,cu,cv,fun r hr => mem (hBu hr),fun r hr => mem (hBv hr),?_⟩
  apply ShortReturns.shared_count (z := (u,v))
  intro r hr
  obtain ⟨hru,hrv⟩ := mem_inter.mp hr
  obtain ⟨hc,hdu,hl⟩ := mem (hBu hru)
  have hr' := (core_sub D P hc).1
  refine ⟨hr',?_,huv,hdu,(mem (hBv hrv)).2.1,hm⟩
  rw [← hl]
  exact Nat.pow_log_le_self _ hr'.ne_zero

end SharedHits
