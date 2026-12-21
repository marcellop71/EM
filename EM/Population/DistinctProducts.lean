import EM.Population.CofactorLists

/-!
# Covering a finite abelian group by products without repetition

When the remaining choices still generate the group and their two-term
products occupy a substantial fraction, one unused choice increases
the number of subset products by a definite relative amount.
-/

open Finset
open scoped Classical

noncomputable section
namespace DistinctProducts

variable {G : Type*} [CommGroup G] {f : ℕ → G}
  {S T : Finset ℕ} {m t : ℕ}

/-- How many elements of A leave A under translation by x. -/
def loss (A : Finset G) (x : G) := (A.filter fun a => x*a ∉ A).card

theorem triangle (A : Finset G) (x y : G) :
    loss A (x*y) ≤ loss A x + loss A y := by
  let U := A.filter fun a => x*y*a ∉ A
  rw [loss,← card_filter_add_card_filter_not (s := U) (fun a => y*a ∈ A)]
  apply Nat.add_le_add
  · apply card_le_card_of_injOn (fun a => y*a)
    · intro a ha
      obtain ⟨hu,hy⟩ := mem_filter.mp ha
      exact mem_filter.mpr ⟨hy,by rw [← mul_assoc]; exact (mem_filter.mp hu).2⟩
    exact fun _ _ _ _ h => mul_left_cancel h
  · exact card_le_card fun a ha =>
      mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp ha).1).1,(mem_filter.mp ha).2⟩

theorem inv_loss (A : Finset G) (x : G) : loss A x⁻¹ = loss A x := by
  have he : (A.filter fun a => x*a ∈ A).card = (A.filter fun a => x⁻¹*a ∈ A).card := by
    refine card_bij (fun a _ => x*a) ?_ (fun _ _ _ _ h => mul_left_cancel h) ?_
    · intro a ha
      obtain ⟨ha,hx⟩ := mem_filter.mp ha
      exact mem_filter.mpr ⟨hx,by simpa using ha⟩
    intro b hb
    obtain ⟨hb,hx⟩ := mem_filter.mp hb
    exact ⟨x⁻¹*b,mem_filter.mpr ⟨hx,by simpa using hb⟩,by simp⟩
  have := card_filter_add_card_filter_not (s := A) (fun a => x*a ∈ A)
  have := card_filter_add_card_filter_not (s := A) (fun a => x⁻¹*a ∈ A)
  unfold loss
  omega

theorem large_loss [Fintype G] (A : Finset G) (h : 2*A.card ≤ Fintype.card G) :
    ∃ x : G, A.card ≤ 2*loss A x := by
  have he : ∑ x : G, loss A x = A.card * (Fintype.card G - A.card) := by
    simp only [loss,card_filter]
    rw [sum_comm]
    have hu (a : G) : (∑ x : G, if x*a ∉ A then 1 else 0) = Fintype.card G - A.card := by
      rw [← card_filter]
      have ht : (univ.filter fun x : G => x*a ∉ A).card = Aᶜ.card := by
        refine card_bij (fun x _ => x*a) (fun x hx => mem_compl.mpr (mem_filter.mp hx).2)
          (fun _ _ _ _ h => mul_right_cancel h) ?_
        intro b hb
        exact ⟨b*a⁻¹,mem_filter.mpr ⟨mem_univ _,by simpa using mem_compl.mp hb⟩,by simp⟩
      rw [ht,card_compl]
    simp_rw [hu,sum_const,smul_eq_mul]
  by_contra! hn
  have hu := sum_lt_sum_of_nonempty (univ_nonempty (α := G)) (fun x _ => hn x)
  rw [← mul_sum,he,sum_const,card_univ,smul_eq_mul] at hu
  exact hu.not_ge (by
    rw [mul_left_comm 2,mul_comm (Fintype.card G)]
    exact Nat.mul_le_mul_left _ (by omega))

def generates (f : ℕ → G) (S : Finset ℕ) : Prop :=
  ∀ H : Subgroup G, (∀ i ∈ S, f i ∈ H) → H = ⊤

private theorem crossing (A : Finset G) (hg : generates f S)
    (hm : ∀ i ∈ S, loss A (f i) ≤ m) {b : ℕ} (h : ∃ x, b < loss A x) :
    ∃ x, b < loss A x ∧ loss A x ≤ b + m := by
  by_contra! hn
  let H : Subgroup G :=
    { carrier := {g | ∀ x, loss A (x*g) ≤ b ↔ loss A x ≤ b}
      one_mem' := by simp
      mul_mem' := by
        intro a c ha hc x
        rw [← mul_assoc,hc,ha]
      inv_mem' := by
        intro a ha x
        simpa using (ha (x*a⁻¹)).symm }
  have ht : H = ⊤ := by
    apply hg
    intro i hi x
    have h1 := triangle A x (f i)
    have h2 := triangle A (x*f i) (f i)⁻¹
    rw [inv_loss,mul_inv_cancel_right] at h2
    have h3 := hm i hi
    have h4 := hn x
    have h5 := hn (x*f i)
    omega
  obtain ⟨g,hg⟩ := h
  have hmem : g ∈ H := by rw [ht]; trivial
  have he := hmem 1
  have h1 : loss A 1 = 0 := by simp [loss]
  rw [one_mul,h1] at he
  exact hg.not_ge (he.mpr (Nat.zero_le _))

def pairs (f : ℕ → G) (S : Finset ℕ) : Finset G :=
  (S.powersetCard 2).image fun s => ∏ i ∈ s, f i

private theorem pair_loss (A : Finset G) (hm : ∀ i ∈ S, loss A (f i) ≤ m)
    {x : G} (hx : x ∈ pairs f S) : loss A x ≤ 2*m := by
  obtain ⟨s,hs,rfl⟩ := mem_image.mp hx
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp hs
  obtain ⟨i,j,hij,rfl⟩ := card_eq_two.mp hc
  rw [prod_pair hij]
  refine (triangle _ _ _).trans ?_
  rw [two_mul]
  exact Nat.add_le_add (hm i (hs (by simp))) (hm j (hs (by simp)))


/-- Translating the pair products to successive levels of the loss
packs disjoint sets into the group. -/
private theorem packing (A : Finset G) (hg : generates f S)
    (hm : ∀ i ∈ S, loss A (f i) ≤ m) [Fintype G]
    (h : ∃ x, t*(5*m) < loss A x) :
    t*(pairs f S).card ≤ (univ.filter fun x => loss A x ≤ t*(5*m)).card := by
  induction t with
  | zero => simp
  | succ t ih =>
    simp only [Nat.succ_mul t] at h ⊢
    obtain ⟨x,hx⟩ := h
    obtain ⟨g,hl,hr⟩ := crossing A hg hm (b := t*(5*m)+2*m) ⟨x,by omega⟩
    let B := (pairs f S).image (fun y => g*y)
    let L (n : ℕ) := univ.filter fun x => loss A x ≤ n
    have hc : B.card = (pairs f S).card := card_image_of_injective _ (fun _ _ h => mul_left_cancel h)
    have hn (z : G) (hz : z ∈ B) :
        t*(5*m) < loss A z ∧ loss A z ≤ t*(5*m)+5*m := by
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
      have hh := pair_loss A hm hy
      have h1 := triangle A g y
      have h2 := triangle A (g*y) y⁻¹
      rw [inv_loss,mul_inv_cancel_right] at h2
      omega
    have hd : Disjoint (L (t*(5*m))) B :=
      disjoint_left.mpr fun z hz hb => (hn z hb).1.not_ge (mem_filter.mp hz).2
    refine le_trans (Nat.add_le_add (ih ⟨x,by omega⟩) hc.ge) ?_
    change (L (t*(5*m))).card + B.card ≤ _
    rw [← card_union_of_disjoint hd]
    apply card_le_card
    intro z hz
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rcases mem_union.mp hz with h|h
    · exact (mem_filter.mp h).2.trans (Nat.le_add_right _ _)
    exact (hn z h).2

def values (f : ℕ → G) (T : Finset ℕ) : Finset G :=
  T.powerset.image fun s => ∏ i ∈ s, f i

theorem mono (f : ℕ → G) (h : S ⊆ T) : values f S ⊆ values f T :=
  image_mono _ (powerset_mono.mpr h)

private theorem add_choice (f : ℕ → G) (T : Finset ℕ) {i : ℕ} (hi : i ∉ T) :
    (values f T).card + loss (values f T) (f i) ≤ (values f (insert i T)).card := by
  let A := values f T
  let B := (A.filter fun a => f i*a ∉ A).image (fun a => f i*a)
  have he : B.card = loss A (f i) := card_image_of_injective _ (fun _ _ h => mul_left_cancel h)
  have hd : Disjoint A B := by
    refine disjoint_left.mpr ?_
    intro z hz hb
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
    exact (mem_filter.mp hy).2 hz
  change A.card + loss A (f i) ≤ _
  rw [← he,← card_union_of_disjoint hd]
  apply card_le_card
  intro z hz
  rcases mem_union.mp hz with ha|hb
  · exact mono f (subset_insert _ _) ha
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
  obtain ⟨s,hs,rfl⟩ := mem_image.mp (mem_filter.mp hy).1
  have hh := mem_powerset.mp hs
  exact mem_image.mpr ⟨insert i s,mem_powerset.mpr (insert_subset_insert i hh),
    prod_insert (fun h => hi (hh h))⟩

variable [Fintype G]

def ready (f : ℕ → G) (S : Finset ℕ) (t : ℕ) : Prop :=
  generates f S ∧ Fintype.card G < t * (pairs f S).card

private theorem grow (h : ready f (S \ T) t) (ha : 2*(values f T).card ≤ Fintype.card G) :
    ∃ i ∈ S \ T, (values f T).card + (10*t)*(values f T).card ≤
      (10*t)*(values f (insert i T)).card := by
  let A := values f T
  have he : (S \ T).Nonempty := by
    by_contra hn
    have := h.2
    have hp : pairs f (S \ T) = ∅ := by
      rw [pairs,not_nonempty_iff_eq_empty.mp hn,powersetCard_eq_empty.mpr (by simp),image_empty]
    simp [hp] at this
  obtain ⟨i,hi,hm⟩ := exists_max_image _ (fun i => loss A (f i)) he
  have hu : A.card ≤ 10*t*loss A (f i) := by
    by_contra! hn
    obtain ⟨x,hx⟩ := large_loss A ha
    have hh := packing A h.1 hm (t := t) ⟨x,by nlinarith⟩
    exact h.2.not_ge (hh.trans (card_le_univ _))
  refine ⟨i,hi,?_⟩
  have hh := Nat.mul_le_mul_left (10*t) (add_choice f T (mem_sdiff.mp hi).2)
  rw [Nat.mul_add,add_comm] at hh
  exact (Nat.add_le_add hu le_rfl).trans hh


/-- Starting with T, either cross half the group or double the number
of products in at most 10t further choices. -/
private theorem double (ht : 0 < t) (hT : T ⊆ S)
    (h : ∀ U : Finset ℕ, U.card ≤ T.card + 10*t → ready f (S \ U) t) :
    ∃ U ⊆ S, U.card ≤ T.card + 10*t ∧
      (Fintype.card G < 2*(values f U).card ∨ 2*(values f T).card ≤ (values f U).card) := by
  let c := 10*t
  have hc : 0 < c := by unfold c; positivity
  have step (n : ℕ) (hn : n ≤ c) :
      ∃ U ⊆ S, T ⊆ U ∧ U.card ≤ T.card+n ∧
        (Fintype.card G < 2*(values f U).card ∨
         (c+n)*(values f T).card ≤ c*(values f U).card) := by
    induction n with
    | zero => exact ⟨T,hT,Subset.rfl,by simp,Or.inr (by simp)⟩
    | succ n ih =>
      obtain ⟨U,hu,hsub,hub,hx⟩ := ih (by omega)
      by_cases hl : Fintype.card G < 2*(values f U).card
      · exact ⟨U,hu,hsub,by omega,Or.inl hl⟩
      have hh := hx.resolve_left hl
      obtain ⟨i,hi,he⟩ := grow (h U (show U.card ≤ T.card+c by omega)) (le_of_not_gt hl)
      obtain ⟨hi,hni⟩ := mem_sdiff.mp hi
      refine ⟨insert i U,insert_subset hi hu,hsub.trans (subset_insert _ _),
        by rw [card_insert_of_notMem hni]; omega,Or.inr ?_⟩
      rw [← add_assoc,add_mul,one_mul,add_comm]
      exact (Nat.add_le_add (card_le_card (mono f hsub)) hh).trans he
  obtain ⟨U,hu,_,hb,he⟩ := step c le_rfl
  refine ⟨U,hu,hb,he.imp_right fun hx => Nat.le_of_mul_le_mul_left ?_ hc⟩
  rw [← mul_assoc,mul_two]
  exact hx

private theorem many (ht : 0 < t) (b : ℕ)
    (h : ∀ U : Finset ℕ, U.card ≤ b*(10*t) → ready f (S \ U) t) :
    ∃ T ⊆ S, T.card ≤ b*(10*t) ∧
      (Fintype.card G < 2*(values f T).card ∨ 2^b ≤ (values f T).card) := by
  induction b with
  | zero => exact ⟨∅,empty_subset _,by simp,Or.inr (by simp [values])⟩
  | succ b ih =>
    rw [Nat.succ_mul] at h ⊢
    obtain ⟨T,hT,hb,hs⟩ := ih (fun U hu => h U (by omega))
    rcases hs with hl|hs
    · exact ⟨T,hT,by omega,Or.inl hl⟩
    obtain ⟨U,hU,hc,he⟩ := double ht hT (fun U hu => h U (by omega))
    exact ⟨U,hU,by omega,he.imp_right fun hu => by
      rw [pow_succ']; exact (Nat.mul_le_mul_left 2 hs).trans hu⟩

private theorem half (ht : 0 < t) {b : ℕ} (hb : Fintype.card G < 2^b)
    (h : ∀ U : Finset ℕ, U.card ≤ b*(10*t) → ready f (S \ U) t) :
    ∃ T ⊆ S, T.card ≤ b*(10*t) ∧ Fintype.card G < 2*(values f T).card := by
  obtain ⟨T,hT,hc,he⟩ := many ht b h
  exact ⟨T,hT,hc,he.resolve_right fun hu => hb.not_ge (hu.trans (card_le_univ _))⟩

/-- Two disjoint sets each yield more than half the group by subset
products. Together they cover every element, using each index at most once. -/
theorem cover (ht : 0 < t) {b : ℕ} (hb : Fintype.card G < 2^b)
    (h : ∀ U : Finset ℕ, U.card ≤ 2*(b*(10*t)) → ready f (S \ U) t) :
    ∃ T ⊆ S, T.card ≤ 2*(b*(10*t)) ∧ ∀ g : G, ∃ U ⊆ T, ∏ i ∈ U, f i = g := by
  obtain ⟨A,hA,ha,hx⟩ := half ht hb (S := S) (f := f) (fun U hu => h U (by omega))
  obtain ⟨B,hB,hb',hy⟩ := half ht hb (S := S \ A) (f := f) (by
    intro U hu
    have he : ((S \ A) \ U) = (S \ (A ∪ U)) := by ext; simp; tauto
    rw [he]
    exact h _ ((card_union_le _ _).trans (by omega)))
  refine ⟨A ∪ B,union_subset hA (hB.trans sdiff_subset),
    (card_union_le _ _).trans (by omega),fun g => ?_⟩
  let C := (values f B).image fun u => g*u⁻¹
  have hc : C.card = (values f B).card := card_image_of_injective _
    fun _ _ he => inv_injective (mul_left_cancel he)
  have hn : (values f A ∩ C).Nonempty := by
    have := card_union_add_card_inter (values f A) C
    have := card_le_univ (values f A ∪ C)
    exact card_pos.mp (by omega)
  obtain ⟨x,hx⟩ := hn
  obtain ⟨hx,hc⟩ := mem_inter.mp hx
  obtain ⟨a,ha',rfl⟩ := mem_image.mp hx
  obtain ⟨y,hy',he⟩ := mem_image.mp hc
  obtain ⟨b,hb'',rfl⟩ := mem_image.mp hy'
  have hu := mem_powerset.mp ha'
  have hv := mem_powerset.mp hb''
  have hs : b ⊆ S \ A := hv.trans hB
  have hd : Disjoint a b := disjoint_left.mpr fun _ hi hj => (mem_sdiff.mp (hs hj)).2 (hu hi)
  refine ⟨a ∪ b,union_subset_union hu hv,?_⟩
  rw [prod_union hd,← he,inv_mul_cancel_right]

end DistinctProducts
