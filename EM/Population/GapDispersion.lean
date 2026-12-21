import EM.Population.WindowEscape

/-!
# Power changes on intervals with large Euclid–Mullin multipliers

We test arbitrary smaller primes, including ones never selected.
An unequal second moment and a partition by the starting rank give
one exceptional set for all chronological intervals and exponents.
-/

open Finset Mullin EuclidClasses
open scoped Classical

noncomputable section
namespace GapDispersion

variable (P : ℕ → Prop)

/-- Count a dyadic size range within any chronological interval. -/
def band (Y j : ℕ) : Prop := P j ∧ Y ≤ 2*seq (j+1) ∧ seq (j+1) < Y

def times (Y u v : ℕ) := (Ico u v).filter (band P Y)

private def rank (Y n : ℕ) := ((range n).filter (band P Y)).card

private theorem rank_add {u v : ℕ} (Y : ℕ) (hu : u ≤ v) :
    rank P Y u + (times P Y u v).card = rank P Y v := by
  simp only [rank,times,card_filter]
  exact sum_range_add_sum_Ico _ hu

private theorem rank_le (Y n : ℕ) : rank P Y n ≤ Y := by
  conv_rhs => rw [← card_range Y]
  exact card_le_card_of_injOn (fun i => seq (i+1))
    (fun i hi => mem_range.mpr (mem_filter.mp hi).2.2.2)
    (fun _ _ _ _ he => Nat.succ.inj (seq_injective _ _ he))

private theorem times_sub {Y u v a b : ℕ} (ha : u ≤ a) (hb : b ≤ v) :
    times P Y a b ⊆ times P Y u v := by
  apply filter_subset_filter
  exact Ico_subset_Ico ha hb

def changes (p d j : ℕ) : Prop := (seq (j+1) : ZMod p)^d ≠ 1

/-- An interval of at least 2m multipliers in the band, with few changes
in one power projection. The interval and exponent may depend on p. -/
def bad (Y m p : ℕ) : Prop :=
  ∃ u v d : ℕ, u ≤ v ∧ 0 < d ∧ d < p-1 ∧ 2*m ≤ (times P Y u v).card ∧
    32*((times P Y u v).filter (changes p d)).card ≤ m

def exceptional (Y m : ℕ) := (range Y).filter fun p => p.Prime ∧ bad P Y m p

/-- A fixed list of m times controls all moduli for which it has too few changes. -/
private theorem common {Y m : ℕ} (hm : 4 ≤ m) (A T : Finset ℕ) (d : ℕ → ℕ)
    (ha : ∀ p ∈ A, p.Prime ∧ (0 < d p ∧ d p < p-1) ∧ p < Y)
    (ht : ∀ j ∈ T, band P Y j) (hc : T.card = m)
    (hf : ∀ p ∈ A, 32*(T.filter (changes p (d p))).card ≤ m) :
    A.card*m^3 ≤ 192*Y^3 := by
  let f (j : ℕ) := seq (j+1)
  have hin : Function.Injective f := fun _ _ he => Nat.succ.inj (seq_injective _ _ he)
  have hb : ∀ q ∈ T.image f, q.Prime ∧ q < Y := by
    intro q hq
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hq
    exact ⟨seq_nat_prime _,(ht j hj).2.2⟩
  rw [show 192 = 48*(2:ℕ)^2 by decide]
  apply MultiplierPowers.uneven d ha hb _
    ((card_image_of_injective T hin).trans hc) hm
  intro p hp
  let U := T.filter (changes p (d p))
  have hs : U ⊆ T := filter_subset _ _
  refine ⟨(T \ U).image f,image_mono f sdiff_subset,?_,?_⟩
  · rw [card_image_of_injective _ hin,card_image_of_injective _ hin,
      card_sdiff_of_subset hs,hc]
    have hu : 32*U.card ≤ m := hf p hp
    exact WindowEscape.many_triples hm (by omega)
  intro q hq
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hq
  obtain ⟨hj,hn⟩ := mem_sdiff.mp hj
  exact of_not_not fun h => hn (mem_filter.mpr ⟨hj,h⟩)

/-- Starts in one group of m ranks share an interval with at least m
multipliers in the band, even if the original intervals are very long. -/
private theorem overlap {Y m : ℕ} (hm : 4 ≤ m) (A : Finset ℕ) (u v : ℕ → ℕ)
    (hne : A.Nonempty)
    (h : ∀ p ∈ A, u p ≤ v p ∧ 2*m ≤ (times P Y (u p) (v p)).card)
    (hg : ∀ p ∈ A, ∀ q ∈ A, rank P Y (u p)/m = rank P Y (u q)/m) :
    ∃ T : Finset ℕ, T.card = m ∧ ∀ p ∈ A, T ⊆ times P Y (u p) (v p) := by
  obtain ⟨p,hp,hmax⟩ := exists_max_image A u hne
  obtain ⟨q,hq,hmin⟩ := exists_min_image A v hne
  have he := Nat.lt_mul_div_succ (rank P Y (u p)) (show 0 < m by omega)
  rw [hg p hp q hq,mul_add,mul_one,mul_comm m] at he
  have hv : rank P Y (u p) + m ≤ rank P Y (v q) := by
    have := Nat.div_mul_le_self (rank P Y (u q)) m
    have := rank_add P Y (h q hq).1
    have := (h q hq).2
    omega
  have huv : u p ≤ v q := by
    by_contra! hlt
    have := rank_add P Y hlt.le
    omega
  have hc : m ≤ (times P Y (u p) (v q)).card := by have := rank_add P Y huv; omega
  obtain ⟨T,ht,hcard⟩ := exists_subset_card_eq hc
  exact ⟨T,hcard,fun a ha => ht.trans (times_sub P (hmax _ ha) (hmin _ ha))⟩

/-- Uniform in all intervals. The size of Y relative to m is the only
cost. The moduli do not have to be selected by the sequence. -/
theorem count {Y m : ℕ} (hm : 4 ≤ m) :
    (exceptional P Y m).card * m^3 ≤ (Y/m+1) * (192*Y^3) := by
  let S := exceptional P Y m
  have he : ∀ p ∈ S, ∃ u v d : ℕ, u ≤ v ∧ 0 < d ∧ d < p-1 ∧
      2*m ≤ (times P Y u v).card ∧ 32*((times P Y u v).filter (changes p d)).card ≤ m :=
    fun p hp => (mem_filter.mp hp).2.2
  choose! u v d hd using he
  let g (p : ℕ) := rank P Y (u p)/m
  have hh : Set.MapsTo g (↑S) (↑(range (Y/m+1))) :=
    fun p _ => mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (rank_le P Y (u p))))
  change S.card * m^3 ≤ _
  rw [card_eq_sum_card_fiberwise hh,sum_mul]
  refine le_trans (sum_le_sum (g := fun _ => 192*Y^3) ?_) (by simp)
  intro a _
  let A := S.filter fun p => g p = a
  change A.card * m^3 ≤ _
  rcases A.eq_empty_or_nonempty with h|h
  · simp [h]
  have sub : A ⊆ S := filter_subset _ _
  obtain ⟨T,hc,ht⟩ := overlap P (Y := Y) hm A u v h
    (fun p hp => ⟨(hd p (sub hp)).1,(hd p (sub hp)).2.2.2.1⟩)
    (fun _ hp _ hq => (mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm)
  apply common P hm A T d _ _ hc
  · intro p hp
    have ht' := card_le_card (filter_subset_filter (changes p (d p)) (ht p hp))
    exact (Nat.mul_le_mul_left _ ht').trans (hd p (sub hp)).2.2.2.2
  · intro p hp
    have hv := hd p (sub hp)
    obtain ⟨hp',hp'',_⟩ := mem_filter.mp (sub hp)
    exact ⟨hp'',⟨hv.2.1,hv.2.2.1⟩,mem_range.mp hp'⟩
  · intro j hj
    obtain ⟨p,hp⟩ := h
    exact (mem_filter.mp (ht p hp hj)).2

/-- A sharp cut in the ordered list, ignoring all choices outside the band. -/
private theorem cut {Y u v a : ℕ} (h : u ≤ v) (ha : a ≤ (times P Y u v).card) :
    ∃ w, u ≤ w ∧ w ≤ v ∧ (times P Y u w).card = a := by
  induction v, h using Nat.le_induction with
  | base =>
    simp [times] at ha
    exact ⟨u,le_rfl,le_rfl,by simp [ha,times]⟩
  | succ v h ih =>
    by_cases hlt : a ≤ (times P Y u v).card
    · obtain ⟨w,hu,hw,he⟩ := ih hlt
      exact ⟨w,hu,hw.trans (Nat.le_succ _),he⟩
    refine ⟨v+1,by omega,le_rfl,?_⟩
    have := rank_add P Y h
    have := rank_add P Y (show u ≤ v+1 by omega)
    have hstep : rank P Y (v+1) ≤ rank P Y v + 1 := by
      simp only [rank,card_filter,sum_range_succ]
      split <;> omega
    omega

private theorem pieces (f : ℕ → Prop) {Y u w v : ℕ} (hu : u ≤ w) (hv : w ≤ v) :
    ((times P Y u w).filter f).card + ((times P Y w v).filter f).card =
      ((times P Y u v).filter f).card := by
  simp only [times,filter_filter,card_filter]
  exact sum_Ico_consecutive _ hu hv

/-- On every interval there is a positive proportion of changes up to
an additive error of two groups. -/
theorem proportion {Y m p d : ℕ} (hm : 4 ≤ m) (hp : ¬bad P Y m p)
    (hd : 0 < d) (hd' : d < p-1) {u v : ℕ} (huv : u ≤ v) :
    (times P Y u v).card ≤ 2*m + 64*((times P Y u v).filter (changes p d)).card := by
  suffices hh : ∀ n : ℕ, ∀ a ≤ v, (times P Y a v).card ≤ n →
      (times P Y a v).card ≤ 2*m + 64*((times P Y a v).filter (changes p d)).card from
    hh _ _ huv le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro a ha hn
    by_cases h : 2*m ≤ (times P Y a v).card
    · obtain ⟨w,hw,hv,he⟩ := cut P ha h
      have hsum : (times P Y a w).card + (times P Y w v).card = (times P Y a v).card := by
        have := rank_add P Y ha
        have := rank_add P Y hw
        have := rank_add P Y hv
        omega
      have hgood : ¬32*((times P Y a w).filter (changes p d)).card ≤ m :=
        fun hle => hp ⟨a,w,d,hw,hd,hd',he.ge,hle⟩
      have hu := ih (times P Y w v).card (by omega) w hv le_rfl
      have hpart := pieces P (changes p d) (Y := Y) hw hv
      omega
    omega

/-- The gap can contain other scales. The weight here uses only the
multipliers in the chosen band. -/
def weight (S : Finset ℕ) := ∑ j ∈ S, (1:ℝ)/seq (j+1)

/-- The weighted cost of a band in which changes are rare. -/
theorem band_weight {R m p d : ℕ} (hr : 0 < R) (hm : 4 ≤ m)
    (hp : ¬bad P (R*m) m p) (hd : 0 < d) (hd' : d < p-1) {u v : ℕ} (huv : u ≤ v) :
    weight (times P (R*m) u v) ≤ 4/R +
      128 * weight ((times P (R*m) u v).filter (changes p d)) := by
  let S := times P (R*m) u v
  let T := S.filter (changes p d)
  have hm' : 0 < m := by omega
  have ha : weight S * (R*m:ℕ) ≤ 2 * (S.card:ℝ) := by
    unfold weight
    rw [sum_mul]
    refine le_trans (sum_le_sum (g := fun _ => (2:ℝ)) ?_) (by simp [mul_comm])
    intro j hj
    have hj0 := (seq_nat_prime (j+1)).pos
    rw [one_div,inv_mul_le_iff₀ (by exact_mod_cast hj0 : (0:ℝ) < seq (j+1)),mul_comm (seq (j+1):ℝ)]
    exact_mod_cast (mem_filter.mp hj).2.2.1
  have hb : (T.card : ℝ) ≤ weight T * (R*m:ℕ) := by
    unfold weight
    rw [sum_mul]
    refine le_trans (b := ∑ _j ∈ T, (1:ℝ)) (by simp) (sum_le_sum ?_)
    intro j hj
    have hj0 := (seq_nat_prime (j+1)).pos
    rw [one_div,le_inv_mul_iff₀ (by exact_mod_cast hj0 : (0:ℝ) < seq (j+1)),mul_one]
    exact_mod_cast (mem_filter.mp (mem_filter.mp hj).1).2.2.2.le
  have hc : (S.card : ℝ) ≤ 2*m + 64*(T.card:ℝ) := by
    exact_mod_cast proportion P hm hp hd hd' huv
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < ↑(R*m:ℕ) by positivity)
  rw [add_mul,Nat.cast_mul,← mul_assoc (4/(R:ℝ)),div_mul_cancel₀ _ (by positivity)]
  change weight S * _ ≤ _ + 128*weight T * _
  push_cast at ha hb
  linarith

/-- For primes in [1024^k,1024^(k+1)), use 2^k consecutive bands.
Each band costs at most 384 * (4^k)^4 exceptional moduli. -/
def excluded (k : ℕ) := (range (2^k)).biUnion fun t =>
  exceptional P (4^k * (4 * 2^t)) (4 * 2^t)

private theorem band_count {m R : ℕ} (hm : 4 ≤ m) (hr : 0 < R) :
    (exceptional P (R*m) m).card ≤ 384 * R^4 := by
  apply Nat.le_of_mul_le_mul_right _ (show 0 < m^3 by have : 0 < m := (by omega); positivity)
  have he := count P (Y := R*m) hm
  rw [Nat.mul_div_cancel _ (by omega : 0 < m)] at he
  refine he.trans ?_
  calc
    _ ≤ (2*R) * (192*(R*m)^3) := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by ring

theorem excluded_card (k : ℕ) : (excluded P k).card ≤ 384 * 512^k := by
  unfold excluded
  refine card_biUnion_le.trans ((sum_le_sum (g := fun _ => 384*(4^k)^4) ?_).trans ?_)
  · intro j _
    apply band_count P _ (by positivity)
    have : 0 < 2^j := by positivity
    omega
  rw [sum_const,card_range,smul_eq_mul,← pow_mul,Nat.mul_comm k 4,pow_mul,
    mul_left_comm,← mul_pow]
  norm_num

def exceptionalPrime (p : ℕ) : Prop := p ∈ excluded P (Nat.log 1024 p)

/-- A single set of finite reciprocal sum, independent of all interval
endpoints, the exponent and the position in the EM sequence. -/
theorem summable :
    Summable (fun p => if exceptionalPrime P p then (1:ℝ)/p else 0) := by
  have hc : Summable (fun k : ℕ => 384*(1/2:ℝ)^k) :=
    (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_left 384
  apply summable_of_sum_le (c := ∑' k : ℕ, 384*(1/2:ℝ)^k)
  · intro p
    simp only [Pi.zero_apply]
    split <;> positivity
  intro S
  rw [← sum_filter]
  let T := S.filter (exceptionalPrime P)
  have hm (p : ℕ) (hp : p ∈ T) : Nat.log 1024 p ∈ T.image (Nat.log 1024) :=
    mem_image_of_mem _ hp
  rw [← sum_fiberwise_of_maps_to hm]
  refine (sum_le_sum ?_).trans (hc.sum_le_tsum (T.image (Nat.log 1024)) (fun _ _ => by positivity))
  intro k _
  let U := T.filter fun p => Nat.log 1024 p = k
  have hu : U ⊆ excluded P k := by
    intro p hp
    obtain ⟨hp,hk⟩ := mem_filter.mp hp
    rw [← hk]
    exact (mem_filter.mp hp).2
  calc
    _ ≤ ∑ _p ∈ U, (1:ℝ)/1024^k := by
      apply sum_le_sum
      intro p hp
      by_cases h : p = 0
      · simp [h]
      have hh := Nat.pow_log_le_self 1024 h
      rw [(mem_filter.mp hp).2] at hh
      gcongr
      exact_mod_cast hh
    _ = (U.card:ℝ)*(1/1024^k) := by simp
    _ ≤ 384 * (512:ℝ)^k * (1/1024^k) := by
      gcongr
      exact_mod_cast (card_le_card hu).trans (excluded_card P k)
    _ = _ := by
      rw [show (1/2:ℝ) = 512/1024 by norm_num,div_pow]
      ring

/-- Bottom of band t, including the first size of the next band as the
top cutoff when aggregating. -/
def lower (k t : ℕ) := 2 * 4^k * 2^t

private theorem next (k t : ℕ) : lower k (t+1) = 4^k * (4*2^t) := by
  unfold lower
  rw [pow_succ]
  ring

def slice (k n u v : ℕ) := (Ico u v).filter fun j =>
  P j ∧ lower k 0 ≤ seq (j+1) ∧ seq (j+1) < lower k n

private theorem slice_weight (k n u v : ℕ) (f : ℕ → Prop) :
    weight ((slice P k (n+1) u v).filter f) =
    weight ((slice P k n u v).filter f) +
      weight ((times P (4^k * (4*2^n)) u v).filter f) := by
  have hl : lower k 0 ≤ lower k n := by
    unfold lower
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.zero_le _))
  have he : 4^k*(4*2^n) = 2*lower k n := by unfold lower; ring
  simp only [weight,slice,times,filter_filter]
  rw [sum_filter,sum_filter,sum_filter,← sum_add_distrib]
  simp only [band,next]
  apply sum_congr rfl
  intro j _
  by_cases hj : P j
  · simp only [hj,true_and]
    by_cases h : f j
    · simp only [h,and_true]
      split_ifs <;> first | solve | simp | omega
    simp [h]
  simp [hj]

private theorem uniform {p k n u v d : ℕ} (hp : p.Prime) (he : p ∉ excluded P k)
    (huv : u ≤ v) (hd : 0 < d) (hd' : d < p-1)
    (hs : ∀ j ∈ Ico u v, p < seq (j+1)) (hn : n ≤ 2^k) :
    weight (slice P k n u v) ≤ n * (4/(4:ℝ)^k) +
      128 * weight ((slice P k n u v).filter (changes p d)) := by
  induction n with
  | zero =>
    have hz : slice P k 0 u v = ∅ := by
      apply eq_empty_of_forall_notMem
      intro j hj
      exact (mem_filter.mp hj).2.2.2.not_ge (mem_filter.mp hj).2.2.1
    simp [hz,weight]
  | succ n ih =>
    let m := 4*2^n
    let B := times P (4^k*m) u v
    have hm : 4 ≤ m := by unfold m; have : 0 < 2^n := (by positivity); omega
    have hh : weight B ≤ 4/(4:ℝ)^k + 128*weight (B.filter (changes p d)) := by
      by_cases h : p < 4^k*m
      · have hb : ¬bad P (4^k*m) m p := fun hb => he (mem_biUnion.mpr
          ⟨n,mem_range.mpr hn,mem_filter.mpr ⟨mem_range.mpr h,hp,hb⟩⟩)
        simpa [B] using band_weight P (by positivity : 0 < 4^k) hm hb hd hd' huv
      have hz : B = ∅ := eq_empty_of_forall_notMem fun j hj =>
        h ((hs j (mem_filter.mp hj).1).trans (mem_filter.mp hj).2.2.2)
      simp [hz,weight]
      positivity
    have hsplit := slice_weight P k n u v (fun _ => True)
    simp only [filter_true] at hsplit
    rw [hsplit,slice_weight,Nat.cast_succ]
    specialize ih (by omega)
    unfold B m at hh
    linarith

/-- A gap has no multiplier at or below p. This includes the case
where p is selected at v. -/
def gap (p u v : ℕ) := u ≤ v ∧ ∀ j ∈ Ico u v, p < seq (j+1)

def horizon (p : ℕ) : ℕ := 2^(2^(Nat.log 1024 p))

def family (u v : ℕ) := (Ico u v).filter P

theorem mono {S T : Finset ℕ} (h : S ⊆ T) : weight S ≤ weight T :=
  sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => by positivity)

private theorem bottom {p : ℕ} (hp : p.Prime) : lower (Nat.log 1024 p) 0 ≤ p := by
  have hh := Nat.pow_log_le_self 1024 hp.ne_zero
  unfold lower
  rw [pow_zero,mul_one]
  generalize Nat.log 1024 p = k at *
  cases k with
  | zero => simpa using hp.two_le
  | succ k =>
    rw [pow_succ] at hh ⊢
    have := Nat.pow_le_pow_left (by decide : 4 ≤ 1024) k
    omega

/-- No hypothesis on the size of the multipliers. Beyond the last
dyadic band each term costs at most the reciprocal of its lower cutoff. -/
theorem gap_weight {p d u v : ℕ} (hp : p.Prime) (he : ¬exceptionalPrime P p)
    (hd : 0 < d) (hd' : d < p-1) (hg : gap p u v) :
    weight (family P u v) ≤ 4/(2:ℝ)^(Nat.log 1024 p) +
      ((v-u:ℕ):ℝ) / lower (Nat.log 1024 p) (2^(Nat.log 1024 p)) +
      128 * weight ((family P u v).filter (changes p d)) := by
  let k := Nat.log 1024 p
  let Y := lower k (2^k)
  let S := slice P k (2^k) u v
  let T := family P u v
  have hsub : S ⊆ T := fun _ h => mem_filter.mpr
    ⟨(mem_filter.mp h).1,(mem_filter.mp h).2.1⟩
  have ht : weight (T \ S) ≤ ((v-u:ℕ):ℝ) / Y := by
    calc
      _ ≤ ∑ _j ∈ T \ S, (1:ℝ)/Y := by
        apply sum_le_sum
        intro j hj
        obtain ⟨hj,hn⟩ := mem_sdiff.mp hj
        obtain ⟨hj,hj'⟩ := mem_filter.mp hj
        have hle : Y ≤ seq (j+1) := le_of_not_gt fun hlt =>
          hn (mem_filter.mpr ⟨hj,hj',(bottom hp).trans (hg.2 j hj).le,hlt⟩)
        have hpos : 0 < Y := by unfold Y lower; positivity
        exact one_div_le_one_div_of_le (by exact_mod_cast hpos) (by exact_mod_cast hle)
      _ = ((T \ S).card:ℝ)/Y := by simp [div_eq_mul_inv]
      _ ≤ _ := by
        have hcard : (T \ S).card ≤ v-u := (card_le_card sdiff_subset).trans
          ((card_filter_le _ _).trans (Nat.card_Ico _ _).le)
        gcongr
  have hh := uniform P hp he hg.1 hd hd' hg.2 (le_refl (2^k))
  have hc : ((2^k:ℕ):ℝ) * (4/(4:ℝ)^k) = 4/(2:ℝ)^k := by
    push_cast
    rw [show (4:ℝ)^k = 2^k * 2^k by rw [← mul_pow]; norm_num]
    field_simp
  rw [hc] at hh
  have hu := mono (filter_subset_filter (changes p d) hsub)
  have heq : weight (T \ S) + weight S = weight T := sum_sdiff hsub
  change weight T ≤ 4/(2:ℝ)^k + ((v-u:ℕ):ℝ) / Y + 128*weight (T.filter (changes p d))
  change weight S ≤ 4/(2:ℝ)^k + 128*weight (S.filter (changes p d)) at hh
  linarith

theorem short_gap {p d u v : ℕ} (hp : p.Prime) (he : ¬exceptionalPrime P p)
    (hd : 0 < d) (hd' : d < p-1) (hg : gap p u v) (hlen : v-u ≤ horizon p) :
    weight (family P u v) ≤ 5/(2:ℝ)^(Nat.log 1024 p) +
      128 * weight ((family P u v).filter (changes p d)) := by
  refine (gap_weight P hp he hd hd' hg).trans (add_le_add_left ?_ _)
  let k := Nat.log 1024 p
  have hv : (v-u)*2^k ≤ lower k (2^k) := by
    rw [Nat.mul_comm,lower]
    have hk : 2^k ≤ 2*4^k := by have := Nat.pow_le_pow_left (by decide : 2 ≤ 4) k; omega
    exact Nat.mul_le_mul hk hlen
  have hh : ((v-u:ℕ):ℝ) / lower k (2^k) ≤ 1/(2:ℝ)^k := by
    have hpos : 0 < lower k (2^k) := by unfold lower; positivity
    rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    exact_mod_cast hv
  change 4/(2:ℝ)^k + _ ≤ 5/(2:ℝ)^k
  rw [show (5:ℝ) = 4+1 by norm_num,add_div]
  exact add_le_add_right hh _

/-- Every gap step excludes the distinguished residue by the actual
least-prime rule. -/
theorem safe {p u v j : ℕ} (hp : p.Prime) (hg : gap p u v) (hj : j ∈ Ico u v) :
    (prod j : ZMod p) ≠ -1 := by
  intro he
  have hd : p ∣ prod j + 1 := by
    rwa [← ZMod.natCast_eq_zero_iff,Nat.cast_add,Nat.cast_one,← eq_neg_iff_add_eq_zero]
  exact (hg.2 j hj).not_ge (guardian_min_candidate_factor
    (Nat.mem_primeFactors.mpr ⟨hp,hd,by omega⟩))

/-- The measured changes are actual transitions of the ordered products,
including when v is the selection stage of p. -/
theorem change_iff {p v j d : ℕ} (hp : p.Prime) (hv : ¬p ∣ prod v) (hj : j ≤ v) :
    changes p d j ↔ (prod (j+1) : ZMod p)^d ≠ (prod j : ZMod p)^d := by
  let : Fact p.Prime := ⟨hp⟩
  have hn : (prod j : ZMod p) ≠ 0 := by
    rw [Ne,ZMod.natCast_eq_zero_iff]
    exact fun h => hv (h.trans (HeadDynamics.prod_dvd_prod_of_le hj))
  rw [prod_succ,Nat.cast_mul,mul_pow,Ne,mul_eq_left₀ (pow_ne_zero d hn)]
  rfl

/-- If the projected product is constant throughout the gap, the
family contributes at most the additive error. -/
theorem constant_gap {p d u v : ℕ} (hp : p.Prime) (he : ¬exceptionalPrime P p)
    (hd : 0 < d) (hd' : d < p-1) (hg : gap p u v) (hlen : v-u ≤ horizon p)
    (hv : ¬p ∣ prod v) (a : ZMod p)
    (hc : ∀ j ∈ family P u v, (prod j : ZMod p)^d = a ∧ (prod (j+1) : ZMod p)^d = a) :
    weight (family P u v) ≤ 5/(2:ℝ)^(Nat.log 1024 p) := by
  have hz : (family P u v).filter (changes p d) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro j hj
    obtain ⟨hj,hj'⟩ := mem_filter.mp hj
    have hv' := (mem_Ico.mp (mem_filter.mp hj).1).2.le
    exact (change_iff hp hv hv').mp hj' ((hc j hj).2.trans (hc j hj).1.symm)
  have hh := short_gap P hp he hd hd' hg hlen
  simpa [hz,weight] using hh

open WindowEscape PredecessorSieve
open Filter hiding seq
open scoped Topology

/-- For an earlier repeat we test whether at least one of the two windows
returns modulo r and lies outside the r-th powers at the selected prime. -/
def paired (b r i j : ℕ) : Prop := returnAt b r i j ∨ returnAt b r i (j+1)

/-- This condition tests all earlier gaps against the same endpoint.
The weight of a pair is always that of the earlier selected prime. -/
def controlled (b r i : ℕ) : Prop :=
  ∀ u v : ℕ, v ≤ i → gap (seq (i+1)) u v → v-u ≤ horizon (seq (i+1)) →
    weight (family (repeatAt b r) u v) ≤ 5/(2:ℝ)^(Nat.log 1024 (seq (i+1))) +
      128 * weight ((family (repeatAt b r) u v).filter (paired b r i))

theorem repeat_gaps {b r i : ℕ} (hr : r.Prime) (hi : repeatAt b r i)
    (he : ¬exceptionalPrime (repeatAt b r) (seq (i+1))) : controlled b r i := by
  intro u v hv hg hlen
  have hp := seq_nat_prime (i+1)
  have hd := (Nat.modEq_iff_dvd' hp.one_lt.le).mp (failure_of_repeat hr hi).1.symm
  have hu : 0 < seq (i+1)-1 := Nat.sub_pos_of_lt hp.one_lt
  have hh := short_gap _ hp he (Nat.div_pos (Nat.le_of_dvd hu hd) hr.pos)
    (Nat.div_lt_self hu hr.one_lt) hg hlen
  refine hh.trans (add_le_add_right (mul_le_mul_of_nonneg_left (mono ?_) (by norm_num)) _)
  intro j hj
  obtain ⟨hj,hc⟩ := mem_filter.mp hj
  refine mem_filter.mpr ⟨hj,?_⟩
  obtain ⟨hj,hf⟩ := mem_filter.mp hj
  have hl := (mem_Ico.mp hj).2.trans_le hv
  rcases separate hl hc with h|h
  · exact Or.inl (return_of_power hi hl.le hf.1 hd h).2
  · exact Or.inr (return_of_power hi hl hf.2 hd h).2

theorem mass_remove {A B C : ℕ → Prop} (h : ∀ p, A p → ¬ B p → C p) :
    ∀ᶠ x in atTop, mass A x ≤ mass C x + mass B x := by
  filter_upwards [(Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually
    (eventually_gt_atTop 0)] with x hx
  unfold mass
  rw [← add_div,← sum_add_distrib]
  apply div_le_div_of_nonneg_right _ (le_of_lt hx)
  apply sum_le_sum
  intro p _
  by_cases ha : A p
  · by_cases hb : B p
    · simp [ha,hb]; split <;> positivity
    simp [ha,hb,h p ha hb]
  rw [ite_eq_right ha]
  split_ifs <;> positivity

/-- A fixed bin would retain the full lower bound after imposing both
the recent-window count and the uniform control of all earlier gaps. -/
theorem concentration (hw : WeakMullin) (hn : ¬MullinConjecture) :
    ∃ r : ℕ, r ∈ MissingPrimes ∧ (∀ᶠ i in atTop, HeadDynamics.head i = r) ∧
      ∃ b ∈ Ico 2 r, ∀ c : ℝ, c < 1 / (((r:ℝ)-1)*(r-2)) →
        ∃ᶠ x in atTop, c < mass (byPrime
          (fun i => repeatAt b r i ∧ rich b r i ∧ controlled b r i)) x := by
  obtain ⟨r,hr,hh,b,hb,hc⟩ := WindowEscape.concentration hw hn
  refine ⟨r,hr,hh,b,hb,fun c hlt => ?_⟩
  obtain ⟨d,hcd,hd⟩ := exists_between hlt
  have h := mass_remove (A := byPrime (fun i => repeatAt b r i ∧ rich b r i))
    (B := exceptionalPrime (repeatAt b r))
    (C := byPrime (fun i => repeatAt b r i ∧ rich b r i ∧ controlled b r i))
    (by
      rintro p ⟨i,rfl,hi,hs⟩ he
      exact ⟨i,rfl,hi,hs,repeat_gaps hr.1 hi he⟩)
  have hz := (zero_of_summable (summable (repeatAt b r))).eventually_lt_const (sub_pos.mpr hcd)
  apply ((hc d hd).and_eventually (h.and hz)).mono
  rintro x ⟨hx,hx',hx''⟩
  linarith

end GapDispersion
