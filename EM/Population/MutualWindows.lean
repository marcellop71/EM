import EM.Population.GapRepeats
import EM.Population.WindowEnergy

/-!
# Power tests in both directions between two repeat primes

For any family of choices congruent to 1 modulo r ≥ 11, most members
in reciprocal weight have many earlier and later members in the same
size and time range such that neither is an r-th power at the other.
The restrictions also hold within fixed families of local extrema.
-/

open Finset Mullin EuclidClasses WindowEscape GapEndpoints PredecessorSieve
open scoped Classical

noncomputable section
namespace MutualWindows

variable {i j k r m : ℕ}

private def degree (S : Finset ℕ) (R : ℕ → ℕ → Prop) (i : ℕ) := (S.filter (R i)).card

private def total (S : Finset ℕ) (R : ℕ → ℕ → Prop) := ∑ i ∈ S, degree S R i

/-- Each pair is seen in at least one of the two relations in some
direction. If the second relation has low out-degree everywhere,
many points must have large out-degree in the first. -/
private theorem graph (S : Finset ℕ) (K T : ℕ → ℕ → Prop)
    (hs : 1024*m < S.card) (hm : 0 < m)
    (hp : ∀ i j : ℕ, i = j ∨ K i j ∨ K j i ∨ T i j ∨ T j i)
    (ht : ∀ i ∈ S, degree S T i ≤ m) :
    S.card ≤ 100 * (S.filter fun i => 12*S.card ≤ 25*degree S K i).card := by
  let f (R : ℕ → ℕ → Prop) (i j : ℕ) := if R i j then 1 else 0
  have he (R : ℕ → ℕ → Prop) : (∑ i ∈ S, ∑ j ∈ S, f R i j) = total S R := by
    simp only [f,total,degree,card_filter]
  have hr (R : ℕ → ℕ → Prop) : (∑ i ∈ S, ∑ j ∈ S, f R j i) = total S R := by
    rw [sum_comm]
    exact he R
  have h : (∑ _i ∈ S, ∑ _j ∈ S, 1) ≤ ∑ i ∈ S, ∑ j ∈ S,
      ((if j = i then 1 else 0) + f K i j + f K j i + f T i j + f T j i) := by
    apply sum_le_sum
    intro i _
    apply sum_le_sum
    intro j _
    have := hp i j
    unfold f
    split_ifs <;> first | omega | tauto
  simp only [sum_add_distrib,he,hr,sum_ite_eq',sum_const,smul_eq_mul,mul_one] at h
  have hd : (∑ i ∈ S, if i ∈ S then 1 else 0) = S.card := by simp
  rw [hd] at h
  have hT : total S T ≤ S.card*m := (sum_le_sum ht).trans (by simp)
  have hk : 25*total S K ≤ 12*S.card*S.card +
      25*(S.filter fun i => 12*S.card ≤ 25*degree S K i).card*S.card := by
    calc
      _ = ∑ i ∈ S, 25 * degree S K i := by rw [total,mul_sum]
      _ ≤ ∑ i ∈ S, (12*S.card +
          if 12*S.card ≤ 25*degree S K i then 25*S.card else 0) := by
        apply sum_le_sum
        intro i _
        have hh : degree S K i ≤ S.card := card_filter_le _ _
        split <;> omega
      _ = _ := by rw [sum_add_distrib,← sum_filter,sum_const,sum_const,smul_eq_mul,smul_eq_mul]; ring
  by_contra! hl
  nlinarith only [h,hT,hk,Nat.mul_le_mul_right S.card hs.le,
    Nat.mul_le_mul_right S.card hl.le,Nat.mul_le_mul_right S.card (show 1 ≤ m from hm),Nat.mul_pos (show S.card > 0 by omega) hm]

/-- At p the kernel is tested on q. -/
def kernel (r i j : ℕ) : Prop := (q j : ZMod (q i)) ^ ((q i - 1)/r) = 1

def linked (r i j : ℕ) : Prop := ¬kernel r i j ∧ ¬kernel r j i

private theorem inj : Function.Injective q :=
  fun _ _ he => Nat.succ.inj (seq_injective _ _ he)

private theorem row {X : ℕ} (hr : 11 ≤ r) (S : Finset ℕ) (hm : 200 ≤ S.card)
    (hs : ∀ i ∈ S, q i ≡ 1 [MOD r] ∧ q i < X) :
    (S.filter fun i => 12*S.card ≤ 25*degree S (kernel r) i).card * S.card^3 ≤
      48 * 110^2 * X^3 := by
  let A := S.filter fun i => 12*S.card ≤ 25*degree S (kernel r) i
  rw [← card_image_of_injective A inj,← card_image_of_injective S inj]
  apply MultiplierPowers.minority (fun p => (p-1)/r) _ _ (by rwa [card_image_of_injective _ inj])
  · rintro p hp
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
    obtain ⟨hi,hc⟩ := mem_filter.mp hi
    refine ⟨(S.filter (kernel r i)).image q,image_mono q (filter_subset _ _),?_,?_⟩
    · rw [card_image_of_injective _ inj,card_image_of_injective _ inj]
      exact hc
    · rintro t ht
      obtain ⟨j,hj,rfl⟩ := mem_image.mp ht
      exact (mem_filter.mp hj).2
  · intro p hp
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
    obtain ⟨ha,hb⟩ := hs i (mem_filter.mp hi).1
    have hu := (seq_nat_prime (i+1)).one_lt
    have hd := (Nat.modEq_iff_dvd' hu.le).mp ha.symm
    have hn : 0 < q i - 1 := Nat.sub_pos_of_lt hu
    have he := Nat.div_pos (Nat.le_of_dvd hn hd) (show 0 < r by omega)
    refine ⟨seq_nat_prime _,⟨he,?_⟩,hb⟩
    exact (Nat.mul_lt_mul_of_pos_right (show 10 < r from hr) he).trans_eq (Nat.mul_div_cancel' hd)
  · intro t ht
    obtain ⟨j,hj,rfl⟩ := mem_image.mp ht
    exact ⟨seq_nat_prime _,(hs j hj).2⟩

/-- The order can compare either time or prime size. -/
theorem count (hr : 11 ≤ r) (S : Finset ℕ) (R : ℕ → ℕ → Prop)
    (ht : ∀ i j, i ≠ j → R i j ∨ R j i)
    (hs : ∀ i ∈ S, q i ≡ 1 [MOD r] ∧ block i = k)
    (hd : ∀ i ∈ S, (S.filter fun j => R i j ∧ linked r i j).card ≤ 8^k) :
    S.card ≤ 1024 * 8^k := by
  by_contra! h
  have hm : 0 < 8^k := by positivity
  have hu := graph S (kernel r) (fun i j => R i j ∧ linked r i j) h hm (by
    intro i j
    by_cases he : i = j
    · exact Or.inl he
    rcases ht i j he with hij|hji <;> unfold linked <;> tauto) (by simpa [degree] using hd)
  have ha := row (X := 16^(k+1)) hr S (by omega) (by
    intro i hi
    refine ⟨(hs i hi).1,?_⟩
    rw [← (hs i hi).2]
    exact Nat.lt_pow_succ_log_self (by decide : 1 < 16) _)
  have he : (1024*8^k)^4 < 100*(48*110^2*(16^(k+1))^3) := by
    refine (Nat.pow_lt_pow_left h (by decide : 4 ≠ 0)).trans_le ?_
    rw [pow_succ' S.card 3]
    exact (Nat.mul_le_mul_right _ hu).trans (by rw [mul_assoc]; exact Nat.mul_le_mul_left _ ha)
  rw [mul_pow,← pow_mul,Nat.mul_comm k 4,pow_mul,pow_succ 16 k,mul_pow,
    ← pow_mul 16 k 3,Nat.mul_comm k 3,pow_mul] at he
  norm_num at he
  omega

/-- Only use peers from the same size block and the same slot group. -/
def many (P : ℕ → Prop) (R : ℕ → ℕ → Prop) (r i : ℕ) : Prop :=
  ∃ S : Finset ℕ, 8^(block i) < S.card ∧
    ∀ j ∈ S, P j ∧ block j = block i ∧ group (block i) j = group (block i) i ∧
      R i j ∧ linked r i j

theorem exceptions (hr : 11 ≤ r) {P : ℕ → Prop} (hp : ∀ i, P i → q i ≡ 1 [MOD r])
    {R : ℕ → ℕ → Prop} (ht : ∀ i j, i ≠ j → R i j ∨ R j i) :
    Summable (fun i => if P i ∧ ¬many P R r i then (1:ℝ)/q i else 0) := by
  apply summable_of_groups _ 1024
  intro k g S hs
  apply count hr S R ht (fun i hi => ⟨hp i (hs i hi).1.1,(hs i hi).2.1⟩)
  intro i hi
  by_contra! hl
  obtain ⟨⟨_,hn⟩,hk,hg⟩ := hs i hi
  apply hn
  refine ⟨_,hk.symm ▸ hl,?_⟩
  intro j hj
  obtain ⟨hj,hR,hL⟩ := mem_filter.mp hj
  obtain ⟨⟨hp,_⟩,hk',hg'⟩ := hs j hj
  exact ⟨hp,hk'.trans hk.symm,by rw [hk,hg,hg'],hR,hL⟩

/-- No additional numerical assumption is needed in the missing case. -/
theorem large (hr : r ∈ MissingPrimes) : 11 ≤ r := by
  by_contra! h
  have hp := hr.1
  have h2 := hr.2 0
  have h3 := hr.2 1
  have h5 := hr.2 6
  have h7 := hr.2 2
  rw [seq_zero] at h2
  rw [seq_one] at h3
  rw [seq_six] at h5
  rw [seq_two] at h7
  interval_cases r <;> first | omega | exact (by decide : ¬ Nat.Prime _) hp

/-- Classify a stage by the presence of larger immediate neighbors.
Unlike the components of a finite observation, this class never
depends on the end of the observation. -/
def shape (i : ℕ) : Bool × Bool :=
  (decide (0 < i ∧ q i < q (i-1)), decide (q i < q (i+1)))

theorem shape_split {u v a b : ℕ} (h : Split u v i a b) (hu : u < i) (hv : i+1 < v) :
    shape i = (decide (a < i),decide (i+1 < b)) := by
  have hl : (0 < i ∧ q i < q (i-1)) ↔ a < i := by
    constructor
    · intro he
      refine lt_of_le_of_ne h.loc (fun eq => ?_)
      have hh := h.before
      rw [eq,left,ite_eq_left hu] at hh
      exact he.2.not_ge hh.le
    · intro ha
      exact ⟨by omega,h.earlier _ (mem_Ico.mpr ⟨by omega,by omega⟩)⟩
  have hr : q i < q (i+1) ↔ i+1 < b := by
    constructor
    · intro he
      refine lt_of_le_of_ne (show i+1 ≤ b from h.stop) (fun eq => ?_)
      have hh := h.after
      rw [← eq,right,ite_eq_left hv] at hh
      exact he.not_ge hh.le
    · intro hb
      exact h.later _ (mem_Ico.mpr ⟨le_rfl,hb⟩)
  simp [shape,hl,hr]

def rank (k i : ℕ) := (slots k i).card

theorem mono (k : ℕ) {i j : ℕ} (h : i ≤ j) : rank k i ≤ rank k j :=
  card_le_card (slots_mono h k)

private theorem step {i j k : ℕ} (hi : block i = k) (h : i < j) : rank k i < rank k j := by
  apply card_lt_card
  refine ⟨slots_mono h.le k,fun he => ?_⟩
  have ht : i ∈ slots k j := mem_filter.mpr ⟨mem_range.mpr h,by
    rw [← hi]
    exact Nat.lt_pow_succ_log_self (by decide : 1 < 16) _⟩
  exact Nat.lt_irrefl _ (mem_range.mp (mem_filter.mp (he ht)).1)

def smallGroup (k i : ℕ) := rank k i / (k+1)^2

private theorem groups (k i : ℕ) :
    smallGroup k i / 8^k = group k i := by
  rw [smallGroup,Nat.div_div_eq_div_mul,mul_comm]
  rfl

/-- A smaller selection in the same family within a much shorter
slot interval. Its position can be on either side. -/
def close (P : ℕ → Prop) (i : ℕ) : Prop :=
  ∃ j, P j ∧ block j = block i ∧ smallGroup (block i) j = smallGroup (block i) i ∧ q j < q i

theorem isolated (P : ℕ → Prop) :
    Summable (fun i => if P i ∧ ¬close P i then (1:ℝ)/q i else 0) := by
  apply summable_of_groups _ 1
  intro k g S hs
  rw [one_mul,← card_range (8^k)]
  apply card_le_card_of_injOn (fun i => smallGroup k i % 8^k)
  · exact fun _ _ => mem_range.mpr (Nat.mod_lt _ (by positivity))
  · intro i hi j hj he
    obtain ⟨⟨pi,ni⟩,ki,gi⟩ := hs i hi
    obtain ⟨⟨pj,nj⟩,kj,gj⟩ := hs j hj
    dsimp only at he
    have hg : smallGroup k i = smallGroup k j := by
      conv_lhs => rw [← Nat.mod_add_div (smallGroup k i) (8^k)]
      conv_rhs => rw [← Nat.mod_add_div (smallGroup k j) (8^k)]
      rw [he,groups,groups,gi,gj]
    rcases lt_trichotomy (q i) (q j) with hl|hl|hl
    · exact (nj ⟨i,pi,ki.trans kj.symm,by rw [kj,hg],hl⟩).elim
    · exact inj hl
    · exact (ni ⟨j,pj,kj.trans ki.symm,by rw [ki,hg],hl⟩).elim

private theorem nearby {a b k : ℕ} (h : smallGroup k a = smallGroup k b) :
    rank k a < rank k b + (k+1)^2 := by
  have hh := Nat.lt_mul_div_succ (rank k a) (by positivity : 0 < (k+1)^2)
  unfold smallGroup at h
  rw [Nat.mul_add,Nat.mul_one,h,mul_comm] at hh
  exact hh.trans_le (Nat.add_le_add_right (Nat.div_mul_le_self _ _) _)

/-- Uniform in *every* finite observation containing i. A long string
of choices over the upper cutoff contributes no slots. -/
def narrow (i : ℕ) : Prop :=
  ∀ u v a b, Split u v i a b →
    rank (block i) i < rank (block i) a + (block i+1)^2 ∨
    rank (block i) b < rank (block i) (i+1) + (block i+1)^2

theorem smaller_outside {u v a b : ℕ} (h : Split u v i a b) (hl : q j < q i) :
    j < a ∨ b ≤ j := by
  by_contra! hh
  have hm := (limits h.parent.1).2 j (mem_Ico.mpr hh)
  rw [h.parent.2] at hm
  exact hl.not_ge hm

theorem narrow_of_close {P : ℕ → Prop} (hc : close P i) : narrow i := by
  obtain ⟨j,_,_,hg,hl⟩ := hc
  intro u v a b h
  rcases smaller_outside h hl with hL|hR
  · exact Or.inl ((nearby hg.symm).trans_le (Nat.add_le_add_right (mono _ hL.le) _))
  · exact Or.inr ((mono _ hR).trans_lt ((nearby hg).trans_le
      (Nat.add_le_add_right (mono _ (Nat.le_succ i)) _)))

theorem wide_summable :
    Summable (fun i => if ¬narrow i then (1:ℝ)/q i else 0) := by
  refine Summable.of_nonneg_of_le (fun _ => by split <;> positivity) (fun i => ?_)
    (isolated fun _ => True)
  by_cases hn : narrow i
  · rw [ite_eq_right (not_not.mpr hn)]
    split <;> positivity
  rw [ite_eq_left hn,ite_eq_left (show True ∧ ¬ close (fun _ => True) i from
    ⟨trivial,fun h => hn (narrow_of_close h)⟩)]

/-- Number of choices below the block cutoff *strictly between*
the two selected primes. No large choices are dropped from products. -/
def distance (k i j : ℕ) :=
  rank k (max i j) - rank k (min i j + 1)

private theorem next (hi : block i = k) : rank k (i+1) = rank k i + 1 := by
  have hh : q i < 16^(k+1) := by
    rw [← hi]
    exact Nat.lt_pow_succ_log_self (by decide : 1 < 16) _
  unfold q at hh
  simp [rank,slots,range_add_one,filter_insert,hh]

theorem distance_spec (h : i < j) (k : ℕ) :
    distance k i j = ((Ico (i+1) j).filter fun t => q t < 16^(k+1)).card := by
  rw [distance,max_eq_right h.le,min_eq_left h.le]
  simp only [rank,slots,card_filter,q]
  rw [← sum_range_add_sum_Ico _ (show i+1 ≤ j from h),Nat.add_sub_cancel_left]

private theorem far {S : Finset ℕ}
    (hsize : 8^(block i) < S.card) (hb : ∀ j ∈ S, block j = block i)
    (ht : (∀ j ∈ S, j < i) ∨ ∀ j ∈ S, i < j) :
    8^(block i) < 2*(S.filter fun j => 8^(block i)/2 ≤ distance (block i) i j).card := by
  let k := block i
  let F := S.filter fun j => 8^k/2 ≤ distance k i j
  have hc : (S \ F).card ≤ 8^k/2 := by
    rw [← card_range (8^k/2)]
    apply card_le_card_of_injOn (distance k i)
    · intro j hj
      obtain ⟨hj,hn⟩ := mem_sdiff.mp hj
      exact mem_range.mpr (lt_of_not_ge fun hh => hn (mem_filter.mpr ⟨hj,hh⟩))
    · have hlt {j l : ℕ} (hj : j ∈ S) (hl : l ∈ S) (he : j < l) :
          distance k i j ≠ distance k i l := by
        have hjl := step (hb j hj) he
        change rank k j < rank k l at hjl
        rcases ht with h|h
        · have hs : rank k (l+1) ≤ rank k i := mono k (h l hl)
          rw [distance,distance,max_eq_left (h l hl).le,max_eq_left (h j hj).le,
            min_eq_right (h l hl).le,min_eq_right (h j hj).le]
          have h1 : rank k (j+1) = rank k j + 1 := next (hb j hj)
          have h2 : rank k (l+1) = rank k l + 1 := next (hb l hl)
          omega
        · have hs : rank k (i+1) ≤ rank k j := mono k (h j hj)
          rw [distance,distance,max_eq_right (h l hl).le,max_eq_right (h j hj).le,
            min_eq_left (h l hl).le,min_eq_left (h j hj).le]
          omega
      intro j hj l hl he
      have ha := (mem_sdiff.mp hj).1
      have hb := (mem_sdiff.mp hl).1
      exact le_antisymm (le_of_not_gt fun h => hlt hb ha h he.symm)
        (le_of_not_gt fun h => hlt ha hb h he)
  rw [card_sdiff_of_subset (show F ⊆ S from filter_subset _ _)] at hc
  change 8^k < S.card at hsize
  change 8^k < 2*F.card
  omega

/-- Two-sided in time, as well as many *smaller* linked primes.
All three lists use the same subfamily. -/
def regular (P : ℕ → Prop) (r i : ℕ) : Prop :=
  close P i ∧ many P (fun i j => j < i) r i ∧ many P (fun i j => i < j) r i ∧
  many P (fun i j => q j < q i) r i

theorem regular_sum (hr : 11 ≤ r) {P : ℕ → Prop} (hp : ∀ i, P i → q i ≡ 1 [MOD r]) :
    Summable (fun i => if P i ∧ ¬regular P r i then (1:ℝ)/q i else 0) := by
  have hL := exceptions hr hp (R := fun i j => j < i) (fun _ _ h => lt_or_gt_of_ne h.symm)
  have hR := exceptions hr hp (R := fun i j => i < j) (fun _ _ h => lt_or_gt_of_ne h)
  have hS := exceptions hr hp (R := fun i j => q j < q i)
    (fun _ _ h => lt_or_gt_of_ne (inj.ne h.symm))
  refine Summable.of_nonneg_of_le (fun _ => by split <;> positivity) (fun i => ?_)
    ((((isolated P).add hL).add hR).add hS)
  by_cases hp : P i
  · have hn : 0 ≤ (q i:ℝ)⁻¹ := by positivity
    by_cases h1 : close P i <;>
      by_cases h2 : many P (fun i j => j < i) r i <;>
      by_cases h3 : many P (fun i j => i < j) r i <;>
      by_cases h4 : many P (fun i j => q j < q i) r i <;>
      simp [regular,hp,h1,h2,h3,h4]; linarith
  simp [hp]

theorem exterior {P : ℕ → Prop} {u v a b : ℕ} (hr : regular P r i) (h : Split u v i a b) :
    ∃ S : Finset ℕ, 8^(block i) < S.card ∧ ∀ j ∈ S,
      P j ∧ block j = block i ∧ group (block i) j = group (block i) i ∧
      q j < q i ∧ linked r i j ∧ (j < a ∨ b ≤ j) := by
  obtain ⟨S,hs,hS⟩ := hr.2.2.2
  refine ⟨S,hs,fun j hj => ?_⟩
  obtain ⟨hp,hk,hg,hl,he⟩ := hS j hj
  exact ⟨hp,hk,hg,hl,he,smaller_outside h hl⟩

/-- Test the integer x at the selected prime at i. -/
def project (r i x : ℕ) : ZMod (q i) := (x : ZMod (q i)) ^ ((q i - 1)/r)

theorem nonpower {x : ℕ} (hr : r.Prime) (hd : q i ≡ 1 [MOD r])
    (hu : ¬ q i ∣ x) (he : project r i x ≠ 1) :
    ∀ z : ZMod (q i), (x : ZMod (q i)) ≠ z^r := by
  let : Fact (q i).Prime := ⟨seq_nat_prime _⟩
  have hh := (Nat.modEq_iff_dvd' (seq_nat_prime (i+1)).one_lt.le).mp hd.symm
  intro z hz
  have hn : z ≠ 0 := by
    intro ht
    rw [ht,zero_pow hr.ne_zero] at hz
    exact hu ((ZMod.natCast_eq_zero_iff _ _).mp hz)
  apply he
  rw [project,hz,← pow_mul,Nat.mul_div_cancel' hh,ZMod.pow_card_sub_one_eq_one hn]

private theorem append (h : i < j) : segment (i+1) (j+1) = segment (i+1) j * q j := by
  apply Nat.mul_left_cancel (show 0 < prod (i+1) by have := prod_ge_two (i+1); omega)
  rw [product (Nat.succ_le_succ h.le),← mul_assoc,product h,prod_succ j]

private theorem right_unit (i j : ℕ) : (segment (i+1) j : ZMod (q i)) ≠ 0 := by
  let : Fact (q i).Prime := ⟨seq_nat_prime _⟩
  exact WindowEnergy.window_unit (p := q i) (n := i+1) ⟨i+1,le_rfl,rfl⟩ _

/-- All three windows return modulo r. Adding the first multiplier
changes the projection at the last prime, and adding the last
multiplier changes the projection at the first prime. -/
def returns (r i j : ℕ) : Prop :=
  segment (i+1) j ≡ 1 [MOD r] ∧ segment i j ≡ 1 [MOD r] ∧
  segment (i+1) (j+1) ≡ 1 [MOD r] ∧
  project r j (segment (i+1) j) ≠ project r j (segment i j) ∧
  project r i (segment (i+1) j) ≠ project r i (segment (i+1) (j+1))

theorem pair {b : ℕ} (hi : repeatAt b r i) (hj : repeatAt b r j)
    (h : i < j) (hl : linked r i j) : returns r i j := by
  refine ⟨fixed h hi.2 hj.1,fixed h.le hi.1 hj.1,fixed (Nat.succ_le_succ h.le) hi.2 hj.2,?_,?_⟩
  · let : Fact (q j).Prime := ⟨seq_nat_prime _⟩
    intro e
    unfold project at e
    rw [WindowEscape.split h,Nat.cast_mul,mul_pow] at e
    exact hl.2 (mul_right_cancel₀ (pow_ne_zero _ (WindowEscape.unit h)) (e.symm.trans (one_mul _).symm))
  · let : Fact (q i).Prime := ⟨seq_nat_prime _⟩
    intro e
    unfold project at e
    rw [append h,Nat.cast_mul,mul_pow] at e
    exact hl.1 (mul_left_cancel₀ (pow_ne_zero _ (right_unit i j)) (e.symm.trans (mul_one _).symm))

/-- The later discarded cofactor is forced outside the r-th powers at
each of the linked earlier primes. -/
theorem cofactor {b : ℕ} (hr : r.Prime) (hi : repeatAt b r i)
    (h : i < j) (hl : linked r i j) :
    ∀ z : ZMod (q i), (QuadraticStep.cofactor j : ZMod (q i)) ≠ z^r := by
  have he : (q j : ZMod (q i)) * (QuadraticStep.cofactor j : ZMod (q i)) = 1 := by
    rw [← Nat.cast_mul,show q j * QuadraticStep.cofactor j = prod j + 1 from
      QuadraticStep.seq_mul_cofactor j,Nat.cast_add,
      (ZMod.natCast_eq_zero_iff _ _).mpr (seq_dvd_prod _ _ h),zero_add,Nat.cast_one]
  let : Fact (q i).Prime := ⟨seq_nat_prime _⟩
  apply nonpower hr (failure_of_repeat hr hi).1
  · intro hd
    rw [(ZMod.natCast_eq_zero_iff _ _).mpr hd,mul_zero] at he
    exact zero_ne_one he
  · intro ht
    have hh := congrArg (fun z : ZMod (q i) => z ^ ((q i - 1)/r)) he
    unfold project at ht
    simp only [mul_pow,ht,mul_one,one_pow] at hh
    exact hl.1 hh

private theorem lower (hk : 0 < k) : (k+1)^2 ≤ 8^k/2 := by
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k _ ih =>
    rw [pow_succ 8 k]
    nlinarith

theorem linked_symm (hl : linked r i j) : linked r j i := ⟨hl.2,hl.1⟩

/-- Two nonempty windows anchored on the same pair of multiples
of r, with a large shared interior. -/
def separated (r i j : ℕ) : Prop :=
  (block i+1)^2 ≤ distance (block i) i j ∧
  8^(block i)/2 ≤ distance (block i) i j ∧
  distance (block i) i j < width (block i) ∧
  min i j + 1 < max i j ∧ linked r i j ∧ returns r (min i j) (max i j)

private theorem separate_pair {b : ℕ} (hi : repeatAt b r i) (hj : repeatAt b r j)
    (hne : i ≠ j) (hk : block j = block i) (hg : group (block i) j = group (block i) i)
    (hl : linked r i j) (hd : 8^(block i)/2 ≤ distance (block i) i j) :
    separated r i j := by
  let k := block i
  have hh : min i j < max i j := min_lt_max.mpr hne
  have hs : block (min i j) = k := by
    rcases le_total i j with h|h
    · rw [min_eq_left h]
    · rw [min_eq_right h]; exact hk
  have h1 := step hs hh
  have h2 : rank k (max i j) < rank k (min i j) + width k := by
    rcases lt_or_gt_of_ne hne with h|h
    · rw [max_eq_right h.le,min_eq_left h.le]
      have h' : group (block j) i = group (block j) j := by rw [hk,hg]
      have ht := near_of_group h' le_rfl
      unfold near at ht
      rw [hk] at ht
      exact ht
    · rw [max_eq_left h.le,min_eq_right h.le]
      exact near_of_group hg le_rfl
  have hpos : 0 < k := by
    by_contra! h
    have hw : width k = 1 := by simp [Nat.eq_zero_of_le_zero h,width]
    omega
  have hn := (lower hpos).trans hd
  refine ⟨hn,hd,?_,?_,hl,?_⟩
  · change rank k (max i j) - rank k (min i j + 1) < width k
    rw [next hs]
    omega
  · by_contra! h
    have hz : distance k i j = 0 := Nat.sub_eq_zero_of_le (mono k h)
    have hlt : 0 < (k+1)^2 := by positivity
    exact hlt.not_ge (hn.trans hz.le)
  · rcases lt_or_gt_of_ne hne with h|h
    · rw [min_eq_left h.le,max_eq_right h.le]
      exact pair hi hj h hl
    · rw [min_eq_right h.le,max_eq_left h.le]
      exact pair hj hi h (linked_symm hl)

/-- More than half the count survives requiring the intervening
choices below the block cutoff to number at least 8^k/2. -/
theorem windows {P : ℕ → Prop} {b : ℕ} (hp : ∀ t, P t → repeatAt b r t)
    (hi : P i) (hh : regular P r i) (earlier : Bool) :
    ∃ S : Finset ℕ, 8^(block i) < 2*S.card ∧
     ∀ j ∈ S, P j ∧ block j = block i ∧ (if earlier then j < i else i < j) ∧
       separated r i j := by
  have he : many P (fun i j => if earlier then j < i else i < j) r i := by
    cases earlier
    · exact hh.2.2.1
    · exact hh.2.1
  obtain ⟨S,hs,hS⟩ := he
  have ht : (∀ j ∈ S, j < i) ∨ ∀ j ∈ S, i < j := by
    cases earlier
    · exact Or.inr fun j hj => (hS j hj).2.2.2.1
    · exact Or.inl fun j hj => (hS j hj).2.2.2.1
  refine ⟨_,far hs (fun j hj => (hS j hj).2.1) ht,?_⟩
  intro j hj
  obtain ⟨hj,hd⟩ := mem_filter.mp hj
  obtain ⟨hj',hk,hg,hl,hr⟩ := hS j hj
  have hn : i ≠ j := by
    rcases ht with ht|ht
    · exact (ht j hj).ne'
    · exact (ht j hj).ne
  exact ⟨hj',hk,hl,separate_pair (hp i hi) (hp j hj') hn hk hg hr hd⟩

/-- An entire side of the long returns must reach past the component
that splits at i, even when both of its immediate children are empty. -/
theorem beyond {u v a b : ℕ} (hn : narrow i) (h : Split u v i a b) :
    (∀ j < i, separated r i j → j < a) ∨
    (∀ j > i, separated r i j → b < j) := by
  rcases hn u v a b h with hl|hr
  · left
    intro j hj hs
    by_contra! he
    have hd := hs.1
    rw [distance,max_eq_left hj.le,min_eq_right hj.le] at hd
    have hh := mono (block i) (show a ≤ j+1 by omega)
    have : 0 < (block i+1)^2 := by positivity
    omega
  · right
    intro j hj hs
    by_contra! he
    have hd := hs.1
    rw [distance,max_eq_right hj.le,min_eq_left hj.le] at hd
    have hh := mono (block i) he
    have : 0 < (block i+1)^2 := by positivity
    omega

def family (b r : ℕ) (s : Bool × Bool) (i : ℕ) := repeatAt b r i ∧ shape i = s

def retained (b r i : ℕ) := regular (family b r (shape i)) r i

theorem thin {b : ℕ} (hr : r.Prime) (hl : 11 ≤ r) :
    Summable (fun p => if byPrime (fun i => repeatAt b r i ∧ ¬retained b r i) p
      then (1:ℝ)/p else 0) := by
  apply transfer
  let f (s : Bool × Bool) (i : ℕ) :=
    if family b r s i ∧ ¬regular (family b r s) r i then (1:ℝ)/q i else 0
  have hh (s : Bool × Bool) : Summable (f s) :=
    regular_sum hl (P := family b r s) (fun _ h => (failure_of_repeat hr h.1).1)
  apply (summable_sum (f := f) (s := univ) (fun s _ => hh s)).congr
  intro i
  rw [sum_eq_single (shape i)]
  · simp [f,family,retained,q]
  · intro s _ h
    simp [f,family,Ne.symm h]
  · simp

theorem both_sides {b : ℕ} (hi : repeatAt b r i) (hh : retained b r i) (earlier : Bool) :
    ∃ S : Finset ℕ, 8^(block i) < 2*S.card ∧
      ∀ j ∈ S, (repeatAt b r j ∧ shape j = shape i) ∧ block j = block i ∧
        (if earlier then j < i else i < j) ∧ separated r i j :=
  windows (P := family b r (shape i)) (fun _ h => h.1) ⟨hi,rfl⟩ hh earlier

open Filter hiding seq
open scoped Topology

/-- All four local shapes together retain the full previous concentration
threshold, while each stage has to find peers of its own shape. -/
theorem concentration (hw : WeakMullin) (hn : ¬MullinConjecture) :
    ∃ r : ℕ, r ∈ MissingPrimes ∧ (∀ᶠ i in atTop, HeadDynamics.head i = r) ∧
      ∃ b ∈ Ico 2 r, ∀ c : ℝ, c < 1 / (((r:ℝ)-1)*(r-2)) →
        ∃ᶠ x in atTop, c < mass (byPrime (fun i =>
          repeatAt b r i ∧ rich b r i ∧ GapDispersion.controlled b r i ∧ spread i ∧
          ¬GapDispersion.exceptionalPrime (fun _ => True) (q i) ∧ retained b r i)) x := by
  obtain ⟨r,hr,hh,b,hb,hc⟩ := GapEndpoints.concentration hw hn
  refine ⟨r,hr,hh,b,hb,fun c hlt => ?_⟩
  let A (i : ℕ) := repeatAt b r i ∧ rich b r i ∧ GapDispersion.controlled b r i ∧
    spread i ∧ ¬GapDispersion.exceptionalPrime (fun _ => True) (q i)
  let B (i : ℕ) := repeatAt b r i ∧ rich b r i ∧ GapDispersion.controlled b r i ∧
    spread i ∧ ¬GapDispersion.exceptionalPrime (fun _ => True) (q i) ∧ retained b r i
  have hf := GapDispersion.mass_remove (A := byPrime A)
    (B := byPrime (fun i => repeatAt b r i ∧ ¬retained b r i)) (C := byPrime B) (by
      rintro p ⟨i,rfl,ha,hj,hk,hs,hh⟩ he
      exact ⟨i,rfl,ha,hj,hk,hs,hh,by_contra fun h => he ⟨i,rfl,ha,h⟩⟩)
  obtain ⟨d,hcd,hd⟩ := exists_between hlt
  have hz := (zero_of_summable (thin (b := b) hr.1 (large hr))).eventually_lt_const
    (sub_pos.mpr hcd)
  refine ((hc d hd).and_eventually (hf.and hz)).mono ?_
  rintro x ⟨hx,h1,h2⟩
  change d < mass (byPrime A) x at hx
  change c < mass (byPrime B) x
  linarith

end MutualWindows
