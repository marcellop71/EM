import EM.Population.GapDispersion

/-!
# Final products of maximal intervals of large multipliers

In a finite observation interval, raise the cutoff past a single prime.
One maximal gap splits into two. Testing all three final products detects
every change, with at most two charges per nonempty gap. This works even
when the steps between successive small primes have negligible weight.
-/

open Finset Mullin EuclidClasses WindowEscape PredecessorSieve
open scoped Classical

noncomputable section
namespace GapEndpoints

abbrev q (j : ℕ) := seq (j+1)

private theorem injective : Function.Injective q :=
  fun _ _ h => Nat.succ.inj (seq_injective _ _ h)

def left (u a : ℕ) := if u < a then q (a-1) else 0

def right (v b : ℕ) := if b < v then q b else 0

/-- At this cutoff the gap is maximal, allowing clipping at the two
ends of the observation interval. A missing neighbor has value zero. -/
def boundary (u v : ℕ) (g : ℕ × ℕ) := max (left u g.1) (right v g.2)

/-- The first cutoff at which the gap splits. -/
def low (g : ℕ × ℕ) : ℕ :=
  if h : (Ico g.1 g.2).Nonempty then
    ((Ico g.1 g.2).image q).min' (h.image q)
  else 0

/-- Nonempty maximal gaps over all cutoffs, recorded by their endpoints. -/
def whole (u v : ℕ) (g : ℕ × ℕ) : Prop :=
  u ≤ g.1 ∧ g.1 < g.2 ∧ g.2 ≤ v ∧
  ∀ j ∈ Ico g.1 g.2, boundary u v g < q j

def gaps (u v : ℕ) := ((Icc u v) ×ˢ (Icc u v)).filter (whole u v)

variable {u v a b j p d : ℕ} {g : ℕ × ℕ}

theorem mem : g ∈ gaps u v ↔ whole u v g := by
  refine ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨?_,h⟩⟩
  exact mem_product.mpr ⟨mem_Icc.mpr ⟨h.1,h.2.1.le.trans h.2.2.1⟩,
    mem_Icc.mpr ⟨h.1.trans h.2.1.le,h.2.2.1⟩⟩

theorem limits (hg : g ∈ gaps u v) :
    boundary u v g < low g ∧ ∀ t ∈ Ico g.1 g.2, low g ≤ q t := by
  have hw := mem.mp hg
  have hn : (Ico g.1 g.2).Nonempty := ⟨g.1,mem_Ico.mpr ⟨le_rfl,hw.2.1⟩⟩
  unfold low
  rw [dite_eq_left hn]
  obtain ⟨i,hi,he⟩ := mem_image.mp (min'_mem _ (hn.image q))
  exact ⟨he ▸ hw.2.2.2 i hi,fun t ht => min'_le _ _ (mem_image_of_mem q ht)⟩

/-- Every proper prefix avoids the forbidden residue at all smaller
primes simultaneously. There is no restriction of this kind on the end. -/
theorem prefixes (hg : g ∈ gaps u v) (hp : p.Prime) (hl : p < low g)
    (hj : j ∈ Ico g.1 g.2) :
    (prod g.1 : ZMod p) * segment g.1 j ≠ -1 := by
  rw [← Nat.cast_mul,product (mem_Ico.mp hj).1]
  exact GapDispersion.safe hp ⟨(mem.mp hg).2.1.le,
    fun t ht => hl.trans_le ((limits hg).2 t ht)⟩ hj

/-- A nonempty gap ending at a smaller selection has no nonempty
suffix with product one modulo that selection. -/
theorem no_suffix (hg : g ∈ gaps u v) (hb : g.2 < v) (hj : j ∈ Ico g.1 g.2) :
    ¬ segment j g.2 ≡ 1 [MOD q g.2] := by
  have h := (mem.mp hg).2.2.2 j hj
  rw [boundary,right,ite_eq_left hb] at h
  exact fun he => (smaller (mem_Ico.mp hj).2 he).not_ge (le_max_right _ _ |>.trans h.le)

/-- The component containing j immediately before q j is removed. -/
structure Split (u v j a b : ℕ) : Prop where
  start : u ≤ a
  last : b ≤ v
  loc : a ≤ j
  stop : j < b
  before : left u a < q j
  after : right v b < q j
  earlier : ∀ t ∈ Ico a j, q j < q t
  later : ∀ t ∈ Ico (j+1) b, q j < q t

theorem split_exists (hj : j ∈ Ico u v) : ∃ a b, Split u v j a b := by
  obtain ⟨hu,hv⟩ := mem_Ico.mp hj
  have hp := (seq_nat_prime (j+1)).pos
  let L := (Icc u j).filter fun a => left u a < q j
  let R := (Icc (j+1) v).filter fun b => right v b < q j
  have hL : L.Nonempty := ⟨u,mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,hu⟩,by simpa [left,q]⟩⟩
  have hR : R.Nonempty := ⟨v,mem_filter.mpr ⟨mem_Icc.mpr ⟨hv,le_rfl⟩,by simpa [right,q]⟩⟩
  let a := L.max' hL
  let b := R.min' hR
  obtain ⟨ha,hl⟩ := mem_filter.mp (max'_mem L hL)
  obtain ⟨hb,hr⟩ := mem_filter.mp (min'_mem R hR)
  obtain ⟨h1,h2⟩ := mem_Icc.mp ha
  obtain ⟨h3,h4⟩ := mem_Icc.mp hb
  change u ≤ a at h1
  change b ≤ v at h4
  refine ⟨a,b,h1,h4,h2,h3,hl,hr,?_,?_⟩
  · intro t ht
    obtain ⟨ha,ht⟩ := mem_Ico.mp ht
    refine lt_of_le_of_ne (le_of_not_gt fun h => ?_) (fun he => ht.ne (injective he.symm))
    have hm : t+1 ∈ L := mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,ht⟩,by
      rw [left,ite_eq_left (by omega : u < t+1),Nat.add_sub_cancel]
      exact h⟩
    exact (show a < t+1 by omega).not_ge (le_max' L _ hm)
  · intro t ht
    obtain ⟨ht,hb⟩ := mem_Ico.mp ht
    refine lt_of_le_of_ne (le_of_not_gt fun h => ?_) (fun he => (Nat.ne_of_lt ht) (injective he))
    have hm : t ∈ R := mem_filter.mpr ⟨mem_Icc.mpr ⟨ht,hb.le.trans h4⟩,by
      rw [right,ite_eq_left (hb.trans_le h4)]
      exact h⟩
    exact hb.not_ge (min'_le R _ hm)

theorem Split.parent (h : Split u v j a b) :
    (a,b) ∈ gaps u v ∧ low (a,b) = q j := by
  have hj : j ∈ Ico a b := mem_Ico.mpr ⟨h.loc,h.stop⟩
  have least (t : ℕ) (ht : t ∈ Ico a b) : q j ≤ q t := by
    obtain ⟨hl,hr⟩ := mem_Ico.mp ht
    rcases lt_trichotomy t j with he|rfl|he
    · exact (h.earlier t (mem_Ico.mpr ⟨hl,he⟩)).le
    · exact le_rfl
    · exact (h.later t (mem_Ico.mpr ⟨he,hr⟩)).le
  have hg : (a,b) ∈ gaps u v := mem.mpr ⟨h.start,h.loc.trans_lt h.stop,h.last,
    fun t ht => lt_of_lt_of_le (max_lt h.before h.after) (least t ht)⟩
  refine ⟨hg,le_antisymm ((limits hg).2 j hj) ?_⟩
  have hn : (Ico a b).Nonempty := ⟨j,hj⟩
  simp only [low,dite_eq_left hn]
  obtain ⟨t,ht,he⟩ := mem_image.mp (min'_mem _ (hn.image q))
  exact he ▸ least t ht

theorem Split.first (h : Split u v j a b) (ha : a < j) :
    (a,j) ∈ gaps u v ∧ boundary u v (a,j) = q j := by
  have hv := h.stop.trans_le h.last
  have he : boundary u v (a,j) = q j := by
    simp only [boundary,right,ite_eq_left hv,max_eq_right h.before.le]
  refine ⟨mem.mpr ⟨h.start,ha,hv.le,?_⟩,he⟩
  rw [he]
  exact h.earlier

theorem Split.second (h : Split u v j a b) (hb : j+1 < b) :
    (j+1,b) ∈ gaps u v ∧ boundary u v (j+1,b) = q j := by
  have hu := h.start.trans h.loc
  have he : boundary u v (j+1,b) = q j := by
    simp only [boundary,left,ite_eq_left (Nat.lt_succ_of_le hu),
      Nat.add_sub_cancel,max_eq_left h.after.le]
  refine ⟨mem.mpr ⟨Nat.le_succ_of_le hu,hb,h.last,?_⟩,he⟩
  rw [he]
  exact h.later

/-- Keep only gaps on which the endpoint powers differ. -/
def moving (u v p d : ℕ) := (gaps u v).filter fun g =>
  (prod g.1 : ZMod p)^d ≠ (prod g.2 : ZMod p)^d

def value (g : ℕ × ℕ) := segment g.1 g.2

theorem final_product (hg : g ∈ moving u v p d) : (value g : ZMod p)^d ≠ 1 := by
  obtain ⟨hh,hne⟩ := mem_filter.mp hg
  intro he
  apply hne
  rw [← product (mem.mp hh).2.1.le,Nat.cast_mul,mul_pow,show
    (segment g.1 g.2 : ZMod p)^d = 1 from he,mul_one]

theorem outside {r : ℕ} (hp : p.Prime) (hr : r ∣ p-1)
    (hg : g ∈ moving u v p ((p-1)/r)) (hunit : ¬p ∣ prod g.2) :
    ∀ x : ZMod p, (value g : ZMod p) ≠ x^r := by
  let : Fact p.Prime := ⟨hp⟩
  intro x hx
  have hn : x ≠ 0 := by
    intro hz
    have hh := (mem.mp (mem_filter.mp hg).1).2.1.le
    apply hunit
    rw [← ZMod.natCast_eq_zero_iff,← product hh,Nat.cast_mul,
      show (segment g.1 g.2 : ZMod p) = x^r from hx,hz,
      zero_pow (by rintro rfl; simp at hr; have := hp.one_lt; omega),mul_zero]
  apply final_product hg
  rw [hx,← pow_mul,Nat.mul_div_cancel' hr,ZMod.pow_card_sub_one_eq_one hn]

/-- Every change at j appears either at the parent gap or at one of
the two children. In the first case its prime is the interior minimum,
and in the second it is the larger of the two neighboring primes. -/
theorem witness (hj : j ∈ Ico u v)
    (hm : (prod j : ZMod p)^d ≠ (prod (j+1) : ZMod p)^d) :
    ∃ g ∈ moving u v p d, low g = q j ∨ boundary u v g = q j := by
  obtain ⟨a,b,h⟩ := split_exists hj
  by_cases hl : (prod a : ZMod p)^d = (prod j : ZMod p)^d
  · by_cases hr : (prod (j+1) : ZMod p)^d = (prod b : ZMod p)^d
    · exact ⟨(a,b),mem_filter.mpr ⟨h.parent.1,fun e => hm (hl.symm.trans (e.trans hr.symm))⟩,
        Or.inl h.parent.2⟩
    have hb := lt_of_le_of_ne (show j+1 ≤ b from h.stop) (by rintro he; exact hr (by rw [he]))
    exact ⟨(j+1,b),mem_filter.mpr ⟨(h.second hb).1,hr⟩,Or.inr (h.second hb).2⟩
  have ha := lt_of_le_of_ne h.loc (by rintro rfl; exact hl rfl)
  exact ⟨(a,j),mem_filter.mpr ⟨(h.first ha).1,hl⟩,Or.inr (h.first ha).2⟩

theorem cover {S : Finset ℕ} (hs : S ⊆ Ico u v)
    (hm : ∀ j ∈ S, (prod j : ZMod p)^d ≠ (prod (j+1) : ZMod p)^d) :
    S.image q ⊆ (moving u v p d).image low ∪ (moving u v p d).image (boundary u v) := by
  intro t ht
  obtain ⟨j,hj,rfl⟩ := mem_image.mp ht
  obtain ⟨g,hg,h|h⟩ := witness (hs hj) (hm j hj)
  · exact mem_union_left _ (mem_image.mpr ⟨g,hg,h⟩)
  · exact mem_union_right _ (mem_image.mpr ⟨g,hg,h⟩)

/-- At most two different primes can charge the same gap. -/
theorem count {S : Finset ℕ} (hs : S ⊆ Ico u v)
    (hm : ∀ j ∈ S, (prod j : ZMod p)^d ≠ (prod (j+1) : ZMod p)^d) :
    S.card ≤ 2 * (moving u v p d).card := by
  rw [← card_image_of_injective S injective,two_mul]
  exact (card_le_card (cover hs hm)).trans ((card_union_le _ _).trans
    (Nat.add_le_add card_image_le card_image_le))

/-- Distinct final residues, with 1 included for an empty child. -/
def residues (u v p : ℕ) :=
  insert (1 : ZMod p) ((moving u v p 1).image fun g => (value g : ZMod p))

private theorem represented (hp : p.Prime) (hv : ¬p ∣ prod v)
    (hb : b ≤ v) (hab : a ≤ b) (hg : a < b → (a,b) ∈ gaps u v) :
    (segment a b : ZMod p) ∈ residues u v p := by
  let : Fact p.Prime := ⟨hp⟩
  have hn : (prod a : ZMod p) ≠ 0 := by
    rw [Ne,ZMod.natCast_eq_zero_iff]
    exact fun hd => hv (hd.trans (HeadDynamics.prod_dvd_prod_of_le (hab.trans hb)))
  by_cases h : (segment a b : ZMod p) = 1
  · exact mem_insert.mpr (Or.inl h)
  have he : a < b := lt_of_le_of_ne hab (by
    rintro rfl
    exact h (by simp [WindowEscape.segment,QuadraticWindows.window]))
  refine mem_insert.mpr (Or.inr (mem_image.mpr ⟨(a,b),mem_filter.mpr ⟨hg he,?_⟩,rfl⟩))
  change (prod a : ZMod p)^1 ≠ (prod b : ZMod p)^1
  rw [pow_one,pow_one,← product hab,Nat.cast_mul]
  exact fun eq => h (mul_left_cancel₀ hn (eq.symm.trans (mul_one _).symm))

private theorem factor (h : Split u v j a b) :
    segment a b = segment a j * q j * segment (j+1) b := by
  apply Nat.mul_left_cancel (show 0 < prod a by have := prod_ge_two a; omega)
  rw [product (h.loc.trans_lt h.stop).le,← mul_assoc,← mul_assoc,product h.loc,
    show prod j * q j = prod (j+1) from (prod_succ j).symm,product h.stop]

private theorem ratio [Fact p.Prime] (hp : p.Prime) (hv : ¬p ∣ prod v) (hj : j ∈ Ico u v) :
    ∃ x ∈ residues u v p, ∃ y ∈ residues u v p, ∃ z ∈ residues u v p,
      (q j : ZMod p) = x / (y*z) := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨a,b,h⟩ := split_exists hj
  have ht := (mem_Ico.mp hj).2
  have he : a ≤ b := (h.loc.trans_lt h.stop).le
  refine ⟨_,represented hp hv h.last he (fun _ => h.parent.1),
    _,represented hp hv ht.le h.loc (fun hl => (h.first hl).1),
    _,represented hp hv h.last h.stop (fun hl => (h.second hl).1),?_⟩
  have nz {s t : ℕ} (h1 : s ≤ t) (h2 : t ≤ v) : (segment s t : ZMod p) ≠ 0 := by
    rw [Ne,ZMod.natCast_eq_zero_iff]
    intro hd
    apply hv
    refine dvd_trans ?_ (HeadDynamics.prod_dvd_prod_of_le h2)
    rw [← product h1]
    exact dvd_mul_of_dvd_right hd _
  rw [eq_div_iff (mul_ne_zero (nz h.loc ht.le) (nz h.stop h.last)),factor h]
  push_cast
  ring

/-- Count distinct final residues, not visits. Each ratio has at most B
representatives in the interval of integers below B*p. -/
theorem diversity (hp : p.Prime) (hv : ¬p ∣ prod v)
    {B : ℕ} {S : Finset ℕ} (hs : S ⊆ Ico u v) (hb : ∀ j ∈ S, q j < B*p) :
    S.card ≤ B * (residues u v p).card^3 := by
  let : Fact p.Prime := ⟨hp⟩
  let R := residues u v p
  let D := (R ×ˢ (R ×ˢ R)).image fun w => w.1 / (w.2.1 * w.2.2)
  have hc : D.card ≤ R.card^3 := card_image_le.trans (by
    simp only [card_product]
    exact le_of_eq (by ring))
  have sub : Set.MapsTo (fun j => (q j / p,(q j : ZMod p))) ↑S ↑((range B) ×ˢ D) := by
    intro t ht
    obtain ⟨x,hx,y,hy,z,hz,he⟩ := ratio hp hv (hs ht)
    exact mem_product.mpr ⟨mem_range.mpr ((Nat.div_lt_iff_lt_mul hp.pos).mpr (hb t ht)),
      mem_image.mpr ⟨(x,y,z),mem_product.mpr ⟨hx,mem_product.mpr ⟨hy,hz⟩⟩,he.symm⟩⟩
  refine (card_le_card_of_injOn _ sub ?_).trans ?_
  · intro j _ k _ he
    obtain ⟨he,hr⟩ := Prod.mk.inj he
    have hh : q j % p = q k % p := (ZMod.natCast_eq_natCast_iff _ _ _).mp hr
    apply injective
    calc
      _ = q j % p + p * (q j / p) := (Nat.mod_add_div _ _).symm
      _ = q k := by rw [he,hh,Nat.mod_add_div]
  · rw [card_product,card_range]
    exact Nat.mul_le_mul_left _ hc

/-- Start of the same recent history as in the local multiplier test.
No bound on elapsed ordinary time is imposed. -/
def start (i : ℕ) := sInf {j | near i j}

theorem recent (i : ℕ) : start i ≤ i ∧ near i (start i) := by
  have hn : i ∈ {j | near i j} := near_of_group (j := i) rfl le_rfl
  exact ⟨Nat.sInf_le hn,Nat.sInf_mem ⟨i,hn⟩⟩

theorem absent (i : ℕ) : ¬ q i ∣ prod i := by
  intro hd
  have h := (Nat.dvd_add_right hd).mp (QuadraticStep.seq_succ_dvd_euclid i)
  exact (seq_nat_prime (i+1)).ne_one (Nat.eq_one_of_dvd_one h)

/-- The same interval works for every exponent. -/
def spread (i : ℕ) : Prop :=
  8^(block i) < 16 * (residues (start i) i (q i)).card^3 ∧
  ∀ d : ℕ, 0 < d → d < q i - 1 →
    8^(block i) < 2 * (moving (start i) i (q i) d).card

theorem spread_of_local {A : ℕ → Prop} {i : ℕ} (ht : localTest A i) : spread i := by
  have hp := seq_nat_prime (i+1)
  have aux (d : ℕ) (hd : 0 < d) (hd' : d < q i - 1) :
      8^(block i) < 16 * (residues (start i) i (q i)).card^3 ∧
      8^(block i) < 2 * (moving (start i) i (q i) d).card := by
    obtain ⟨S,hs,hS⟩ := ht d hd hd'
    have hsub : S ⊆ Ico (start i) i := by
      intro j hj
      have hh := hS j hj
      exact mem_Ico.mpr ⟨Nat.sInf_le (show j ∈ {t | near i t} from
        near_of_group hh.2.1.2 le_rfl),hh.1⟩
    constructor
    · refine hs.trans_le (diversity hp (absent i) hsub ?_)
      intro j hj
      have h := Nat.lt_pow_succ_log_self (by decide : 1 < 16) (seq (j+1))
      change q j < 16^(block j + 1) at h
      rw [(hS j hj).2.2.1,pow_succ'] at h
      exact h.trans_le (Nat.mul_le_mul_left 16 (Nat.pow_log_le_self _ hp.ne_zero))
    · refine hs.trans_le (count hsub ?_)
      intro j hj
      exact Ne.symm ((GapDispersion.change_iff hp (absent i) (hS j hj).1.le).mp (hS j hj).2.2.2)
  have hodd := seq_odd (show 1 ≤ i+1 by omega)
  have hlarge : 2 < q i := by
    have := hp.two_le
    have : q i ≠ 2 := by
      intro he
      change Odd (q i) at hodd
      rw [he] at hodd
      exact (by decide : ¬ Odd 2) hodd
    unfold q at *
    omega
  exact ⟨(aux 1 (by decide) (by omega)).1,fun d hd hd' => (aux d hd hd').2⟩

theorem thin (A : ℕ → Prop) :
    Summable (fun p => if byPrime (fun i => A i ∧ ¬spread i) p then (1:ℝ)/p else 0) := by
  apply transfer
  refine Summable.of_nonneg_of_le (fun _ => by split <;> positivity) (fun i => ?_)
    (local_exceptions A)
  split
  · next h => rw [ite_eq_left (show A i ∧ ¬localTest A i from
      ⟨h.1,fun hl => h.2 (spread_of_local hl)⟩)]
  · split <;> positivity

/-- Each gap counted here has an actual product outside the r-th powers.
Its interior also avoids the forbidden residue at *every* prime below low g. -/
theorem repeats {i r b : ℕ} (hr : r.Prime) (hi : repeatAt b r i) (hs : spread i) :
    let S := moving (start i) i (q i) ((q i - 1)/r)
    8^(block i) < 2 * S.card ∧
    ∀ g ∈ S, g ∈ gaps (start i) i ∧ ∀ x : ZMod (q i), (value g : ZMod (q i)) ≠ x^r := by
  have hp := seq_nat_prime (i+1)
  have hd := (Nat.modEq_iff_dvd' hp.one_lt.le).mp (failure_of_repeat hr hi).1.symm
  have hh : 0 < q i - 1 := Nat.sub_pos_of_lt hp.one_lt
  refine ⟨hs.2 _ (Nat.div_pos (Nat.le_of_dvd hh hd) hr.pos)
    (Nat.div_lt_self hh hr.one_lt),fun g hg => ⟨(mem_filter.mp hg).1,?_⟩⟩
  apply outside hp hd hg
  exact fun hv => absent i (hv.trans
    (HeadDynamics.prod_dvd_prod_of_le (mem.mp (mem_filter.mp hg).1).2.2.1))

/-- Charge a moving gap at its two thresholds. Each threshold is used
only when assigned positive weight. -/
def charge (w : ℕ → ℝ) (u v p d : ℕ) :=
  ∑ g ∈ moving u v p d, (w (low g) + w (boundary u v g))

theorem weighted (w : ℕ → ℝ) (hw : ∀ t, 0 ≤ w t) {S : Finset ℕ}
    (hs : ∀ t ∈ S, ∃ j ∈ Ico u v, q j = t ∧
      (prod j : ZMod p)^d ≠ (prod (j+1) : ZMod p)^d) :
    ∑ t ∈ S, w t ≤ charge w u v p d := by
  let L := (moving u v p d).image low
  let H := (moving u v p d).image (boundary u v)
  have sub : S ⊆ L ∪ H := by
    intro t ht
    obtain ⟨j,hj,rfl,hm⟩ := hs t ht
    obtain ⟨g,hg,h|h⟩ := witness hj hm
    · exact mem_union_left _ (mem_image.mpr ⟨g,hg,h⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨g,hg,h⟩)
  unfold charge
  rw [sum_add_distrib]
  calc
    _ ≤ ∑ t ∈ L ∪ H, w t := sum_le_sum_of_subset_of_nonneg sub (fun t _ _ => hw t)
    _ ≤ (∑ t ∈ L ∪ H, w t) + ∑ t ∈ L ∩ H, w t :=
      le_add_of_nonneg_right (sum_nonneg fun t _ => hw t)
    _ = (∑ t ∈ L, w t) + ∑ t ∈ H, w t := sum_union_inter
    _ ≤ _ := add_le_add (sum_image_le_of_nonneg (fun t _ => hw t))
      (sum_image_le_of_nonneg (fun t _ => hw t))

/-- The earlier dispersion estimate now counts complete gaps within the
interval. The exceptional set is still uniform in both endpoints and d. -/
theorem short_gap (hp : p.Prime) (he : ¬GapDispersion.exceptionalPrime (fun _ => True) p)
    (hd : 0 < d) (hd' : d < p-1) (hg : GapDispersion.gap p u v)
    (hlen : v-u ≤ GapDispersion.horizon p) (hv : ¬p ∣ prod v) :
    GapDispersion.weight (Ico u v) ≤ 5/(2:ℝ)^(Nat.log 1024 p) +
      128 * charge (fun t => 1/(t:ℝ)) u v p d := by
  have hh := GapDispersion.short_gap (fun _ => True) hp he hd hd' hg hlen
  simp only [GapDispersion.family,filter_true] at hh
  refine hh.trans (add_le_add_right (mul_le_mul_of_nonneg_left ?_ (by norm_num)) _)
  let S := (Ico u v).filter (GapDispersion.changes p d)
  have hn := weighted (u := u) (v := v) (p := p) (d := d) (S := S.image q)
    (fun t => 1/(t:ℝ)) (by intro; positivity)
  rw [sum_image injective.injOn] at hn
  apply hn
  intro t ht
  obtain ⟨j,hj,rfl⟩ := mem_image.mp ht
  obtain ⟨hj,hm⟩ := mem_filter.mp hj
  exact ⟨j,hj,rfl,Ne.symm ((GapDispersion.change_iff hp hv (mem_Ico.mp hj).2.le).mp hm)⟩

open Filter hiding seq
open scoped Topology

/-- Count by prime size, even if the complete gap contains primes
larger than x. Each nonempty interval is included just once. -/
def cost (u v r : ℕ) (x : ℝ) : ℝ :=
  charge (fun t => if t ≤ ⌊x⌋₊ then 1/(t:ℝ) else 0) u v r 1 / Real.log (Real.log x)

def observed (u v : ℕ) (t : ℕ) : Prop := ∃ j ∈ Ico u v, q j = t

/-- Finite observations, without Weak Mullin. As long as r is absent,
every choice outside 1 mod r has to be paid for by a changed endpoint. -/
theorem sample_bound {r : ℕ} (hr : r.Prime) (hv : ¬r ∣ prod v)
    {x : ℝ} (hx : 0 < Real.log (Real.log x)) (u : ℕ) :
    mass (observed u v) x ≤ mass (fun t => t ≡ 1 [MOD r]) x + cost u v r x := by
  let S := (Icc 2 ⌊x⌋₊).filter Nat.Prime
  let T := S.filter fun t => observed u v t ∧ ¬ t ≡ 1 [MOD r]
  let w (t : ℕ) : ℝ := if t ≤ ⌊x⌋₊ then 1/(t:ℝ) else 0
  have h : ∑ t ∈ T, w t ≤ charge w u v r 1 := by
    apply weighted _ (by intro; unfold w; split <;> positivity)
    intro t ht
    obtain ⟨_,⟨j,hj,rfl⟩,hne⟩ := mem_filter.mp ht
    refine ⟨j,hj,rfl,Ne.symm ((GapDispersion.change_iff hr hv (mem_Ico.mp hj).2.le).mp ?_)⟩
    unfold GapDispersion.changes
    rw [Ne,pow_one,← Nat.cast_one (R := ZMod r),ZMod.natCast_eq_natCast_iff]
    exact hne
  unfold mass cost
  rw [← add_div]
  refine div_le_div_of_nonneg_right (le_trans ?_ (add_le_add_right h _)) hx.le
  unfold T
  rw [sum_filter (s := S),← sum_add_distrib]
  refine sum_le_sum (fun t ht => ?_)
  have hl := (mem_Icc.mp (mem_filter.mp ht).1).2
  simp only [w,ite_eq_left hl]
  by_cases ha : observed u v t <;> by_cases he : t ≡ 1 [MOD r] <;> simp [ha,he]

private theorem scale : Tendsto (fun x : ℝ => Real.log (Real.log x)) atTop atTop :=
  Real.tendsto_log_atTop.comp Real.tendsto_log_atTop

/-- Under Weak Mullin the observation can start at any fixed u.
The required end may depend on the prime cutoff, with no deadline. -/
theorem observed_large (hw : WeakMullin) (u : ℕ) {c : ℝ} (hc : c < 1) :
    ∀ᶠ x in atTop, ∀ᶠ v in atTop, c < mass (observed u v) x := by
  have hall : Tendsto (mass selected) atTop (𝓝 1) := by
    rw [← show passes ∅ = selected by funext t; simp [passes]]
    simpa using pass_limit hw ∅ (by simp)
  have hearly : Tendsto (mass (observed 0 u)) atTop (𝓝 0) := by
    apply zero_of_summable
    apply summable_of_ne_finset_zero (s := (Ico 0 u).image q)
    exact fun t ht => ite_eq_right (fun ⟨j,hj,h⟩ => ht (mem_image.mpr ⟨j,hj,h⟩))
  have hd := hall.sub hearly
  rw [sub_zero] at hd
  have hx (t : ℕ) : ∃ n : ℕ, selected t → q n = t := by
    by_cases h : selected t
    · obtain ⟨n,hn⟩ := h
      exact ⟨n,fun _ => hn⟩
    exact ⟨0,fun e => (h e).elim⟩
  choose n hn using hx
  filter_upwards [hd.eventually_const_lt hc,scale.eventually (eventually_gt_atTop 0)]
    with x h hx
  let S := (Icc 2 ⌊x⌋₊).filter Nat.Prime
  filter_upwards [eventually_gt_atTop (S.sup n)] with v hv
  refine lt_of_lt_of_le h (sub_le_iff_le_add.mpr ?_)
  unfold mass
  rw [← add_div,← sum_add_distrib]
  apply div_le_div_of_nonneg_right _ hx.le
  apply sum_le_sum
  intro t ht
  by_cases hs : selected t
  · have hl : n t < v := (le_sup (s := S) (f := n) ht).trans_lt hv
    rw [ite_eq_left hs]
    rcases lt_or_ge (n t) u with hu|hu
    · have he : observed 0 u t := ⟨n t,mem_Ico.mpr ⟨Nat.zero_le _,hu⟩,hn t hs⟩
      rw [ite_eq_left he]
      exact le_add_of_nonneg_left (by split <;> positivity)
    · have he : observed u v t := ⟨n t,mem_Ico.mpr ⟨hu,hl⟩,hn t hs⟩
      rw [ite_eq_left he]
      exact le_add_of_nonneg_right (by split <;> positivity)
  rw [ite_eq_right hs]
  split_ifs <;> positivity

/-- A fixed missed r forces nearly a full unit of normalized weight
on gaps with different endpoints when r is large. -/
theorem missed_cost (hw : WeakMullin) {r : ℕ} (hr : r ∈ MissingPrimes)
    (u : ℕ) {c : ℝ} (hc : c < 1 - 1 / (r.totient:ℝ)) :
    ∀ᶠ x in atTop, ∀ᶠ v in atTop, c < cost u v r x := by
  obtain ⟨y,hy,hy'⟩ := exists_between (show c + 1 / (r.totient:ℝ) < 1 by linarith)
  filter_upwards [observed_large hw u hy',
    (progression r hr.1.one_lt).eventually_lt_const
      (show 1 / (r.totient:ℝ) < y - c by linarith),
    scale.eventually (eventually_gt_atTop 0)] with x hyx hh hx
  filter_upwards [hyx] with v hv
  have := sample_bound hr.1 (missing_not_dvd_prod hr v) hx u
  linarith

theorem captured_cost {r : ℕ} (hr : r ∣ prod u) (v : ℕ) (x : ℝ) :
    cost u v r x = 0 := by
  have he : moving u v r 1 = ∅ := by
    apply eq_empty_of_forall_notMem
    intro g hg
    obtain ⟨hg,hm⟩ := mem_filter.mp hg
    have hh := mem.mp hg
    have hz (t : ℕ) (ht : u ≤ t) : (prod t : ZMod r) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr (hr.trans (HeadDynamics.prod_dvd_prod_of_le ht))
    exact hm (by rw [hz _ hh.1,hz _ (hh.1.trans hh.2.1.le)])
  simp [cost,charge,he]

/-- A lower bound on just one finite observation per successful cutoff.
The interval endpoints can be chosen after the prime cutoff. -/
def Surplus : Prop := ∀ r : ℕ, r.Prime → 3 ≤ r →
  ∃ c : ℝ, 1 / (r.totient:ℝ) < c ∧
    ∃ᶠ x in atTop, ∃ u v, c < mass (observed u v) x - cost u v r x

theorem mullin_iff : MullinConjecture ↔ Surplus := by
  constructor
  · intro hm r hr h3
    obtain ⟨u,hu⟩ := hm r ((MullinGroup.isPrime_iff_natPrime r).mpr hr)
    have hd : r ∣ prod u := hu ▸ seq_dvd_prod u u le_rfl
    have hl : 1 / (r.totient:ℝ) < 1 := by
      rw [Nat.totient_prime hr]
      have h : (1:ℝ) < ((r-1:ℕ):ℝ) := by exact_mod_cast (show 1 < r-1 by omega)
      rwa [div_lt_one (by linarith : 0 < ((r-1:ℕ):ℝ))]
    obtain ⟨c,hc,hc'⟩ := exists_between hl
    refine ⟨c,hc,(observed_large (mc_implies_wm hm) u hc').frequently.mono ?_⟩
    intro x hx
    obtain ⟨v,hv⟩ := hx.exists
    exact ⟨u,v,by rwa [captured_cost hd,sub_zero]⟩
  intro h r hr
  have hp := (MullinGroup.isPrime_iff_natPrime r).mp hr
  by_cases h2 : r = 2
  · exact ⟨0,seq_zero.trans h2.symm⟩
  by_contra hn
  have hm : r ∈ MissingPrimes := ⟨hp,fun k he => hn ⟨k,he⟩⟩
  obtain ⟨c,hc,hf⟩ := h r hp (by have := hp.two_le; omega)
  obtain ⟨x,⟨u,v,hv⟩,hl,hx⟩ := (hf.and_eventually
    (((progression r hp.one_lt).eventually_lt_const hc).and
      (scale.eventually (eventually_gt_atTop 0)))).exists
  have := sample_bound hp (missing_not_dvd_prod hm v) hx u
  linarith

/-- Both previous tests and the new constraints on the final products
can be imposed together in one repeat class, at no density loss. -/
theorem concentration (hw : WeakMullin) (hn : ¬MullinConjecture) :
    ∃ r : ℕ, r ∈ MissingPrimes ∧ (∀ᶠ i in atTop, HeadDynamics.head i = r) ∧
      ∃ b ∈ Ico 2 r, ∀ c : ℝ, c < 1 / (((r:ℝ)-1)*(r-2)) →
        ∃ᶠ x in atTop, c < mass (byPrime (fun i =>
          repeatAt b r i ∧ rich b r i ∧ GapDispersion.controlled b r i ∧ spread i ∧
          ¬GapDispersion.exceptionalPrime (fun _ => True) (q i))) x := by
  obtain ⟨r,hr,hh,b,hb,hc⟩ := GapDispersion.concentration hw hn
  refine ⟨r,hr,hh,b,hb,fun c hlt => ?_⟩
  let A (i : ℕ) := repeatAt b r i ∧ rich b r i ∧ GapDispersion.controlled b r i
  let B (i : ℕ) := A i ∧ spread i
  let P (i : ℕ) := repeatAt b r i ∧ rich b r i ∧ GapDispersion.controlled b r i ∧
    spread i ∧ ¬GapDispersion.exceptionalPrime (fun _ => True) (q i)
  have hf := GapDispersion.mass_remove (A := byPrime A)
    (B := byPrime (fun i => A i ∧ ¬spread i)) (C := byPrime B) (by
      rintro p ⟨i,rfl,ha⟩ he
      exact ⟨i,rfl,ha,by_contra fun h => he ⟨i,rfl,ha,h⟩⟩)
  have hg := GapDispersion.mass_remove (A := byPrime B)
    (B := GapDispersion.exceptionalPrime (fun _ => True)) (C := byPrime P) (by
      rintro p ⟨i,rfl,⟨hi,hj,hk⟩,hs⟩ he
      exact ⟨i,rfl,hi,hj,hk,hs,he⟩)
  obtain ⟨d,hcd,hd⟩ := exists_between hlt
  have hz := ((zero_of_summable (thin A)).add
    (zero_of_summable (GapDispersion.summable (fun _ => True)))).eventually_lt_const
      (show (0:ℝ)+0 < d-c by linarith)
  refine ((hc d hd).and_eventually (hf.and (hg.and hz))).mono ?_
  rintro x ⟨hx,h1,h2,h3⟩
  change d < mass (byPrime A) x at hx
  change c < mass (byPrime P) x
  linarith

end GapEndpoints
