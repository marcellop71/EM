import EM.Population.GapEndpoints

/-!
# The cost of returning at both ends of a repeat

If the multiplier is one modulo r, the middle two states in a gap
split coincide. Either all four states coincide, or at least two
different gaps have unequal endpoints. The extra charge distinguishes
these cases even for gaps containing arbitrarily large prime choices.
-/

open Finset Mullin EuclidClasses GapEndpoints PredecessorSieve
open Filter hiding seq
open scoped Classical Topology

noncomputable section
namespace GapRepeats

variable {u v r t j a b : ℕ}

def incident (u v r t : ℕ) :=
  (moving u v r 1).filter (fun g => low g = t ∨ boundary u v g = t)

/-- All four states at a split agree. Either child can be empty. -/
def flat (u v r t : ℕ) : Prop :=
  ∃ j a b, Split u v j a b ∧ q j = t ∧ t ≡ 1 [MOD r] ∧
    (prod a : ZMod r) = prod j ∧ (prod j : ZMod r) = prod (j+1) ∧
    (prod (j+1) : ZMod r) = prod b

theorem two (h : Split u v j a b) (he : q j ≡ 1 [MOD r])
    (hf : ¬flat u v r (q j)) : 2 ≤ (incident u v r (q j)).card := by
  have hm : (prod j : ZMod r) = prod (j+1) := by
    rw [prod_succ,Nat.cast_mul,show (seq (j+1) : ZMod r) = 1 by
      simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr he,mul_one]
  have first (hl : (prod a : ZMod r) ≠ prod j) : (a,j) ∈ incident u v r (q j) := by
    obtain ⟨hg,hq⟩ := h.first (lt_of_le_of_ne h.loc (by rintro rfl; exact hl rfl))
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hg,by simpa using hl⟩,Or.inr hq⟩
  have second (hr : (prod (j+1) : ZMod r) ≠ prod b) :
      (j+1,b) ∈ incident u v r (q j) := by
    obtain ⟨hg,hq⟩ := h.second (lt_of_le_of_ne (show j+1 ≤ b from h.stop)
      (fun he => hr (by rw [he])))
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hg,by simpa using hr⟩,Or.inr hq⟩
  apply one_lt_card.mpr
  by_cases hab : (prod a : ZMod r) = prod b
  · have hl : (prod a : ZMod r) ≠ prod j :=
      fun h1 => hf ⟨j,a,b,h,rfl,he,h1,hm,hm.symm.trans (h1.symm.trans hab)⟩
    have hr : (prod (j+1) : ZMod r) ≠ prod b :=
      fun h2 => hl (hab.trans (h2.symm.trans hm.symm))
    exact ⟨_,first hl,_,second hr,fun hx => (Nat.ne_of_lt h.stop) (Prod.mk.inj hx).2⟩
  have hp : (a,b) ∈ incident u v r (q j) :=
    mem_filter.mpr ⟨mem_filter.mpr ⟨h.parent.1,by simpa using hab⟩,Or.inl h.parent.2⟩
  by_cases hl : (prod a : ZMod r) = prod j
  · exact ⟨_,hp,_,second (fun hr => hab (hl.trans (hm.trans hr))),
      fun hx => (Nat.ne_of_lt (Nat.lt_succ_of_le h.loc)) (Prod.mk.inj hx).1⟩
  exact ⟨_,first hl,_,hp,fun hx => (Nat.ne_of_lt h.stop) (Prod.mk.inj hx).2⟩

theorem one (hr : r ∈ MissingPrimes) (hj : j ∈ Ico u v) (he : ¬q j ≡ 1 [MOD r]) :
    1 ≤ (incident u v r (q j)).card := by
  have hm : GapDispersion.changes r 1 j := by
    unfold GapDispersion.changes
    rw [Ne,pow_one,← Nat.cast_one (R := ZMod r),ZMod.natCast_eq_natCast_iff]
    exact he
  obtain ⟨g,hg,h⟩ := GapEndpoints.witness hj
    (Ne.symm ((GapDispersion.change_iff hr.1 (missing_not_dvd_prod hr v)
      (mem_Ico.mp hj).2.le).mp hm))
  exact card_pos.mpr ⟨g,mem_filter.mpr ⟨hg,h⟩⟩

/-- Count by prime instead of by gap. At most the two labels of a
gap can occur in the inner sum. -/
theorem sum_incident (u v r : ℕ) (S : Finset ℕ) (w : ℕ → ℝ) (hw : ∀ t, 0 ≤ w t) :
    ∑ t ∈ S, ((incident u v r t).card:ℝ) * w t ≤ charge w u v r 1 := by
  let G := moving u v r 1
  let f (t : ℕ) (g : ℕ × ℕ) := if low g = t ∨ boundary u v g = t then w t else 0
  have he (t : ℕ) : ((incident u v r t).card:ℝ) * w t = ∑ g ∈ G, f t g := by
    unfold f
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    rfl
  simp_rw [he]
  rw [sum_comm]
  apply sum_le_sum
  intro g _
  unfold f
  rw [← sum_filter]
  have hs : (S.filter fun t => low g = t ∨ boundary u v g = t) ⊆ {low g,boundary u v g} := by
    intro t ht
    simpa [eq_comm] using (mem_filter.mp ht).2
  refine (sum_le_sum_of_subset_of_nonneg hs (fun t _ _ => hw t)).trans ?_
  by_cases h : low g = boundary u v g
  · simpa [h] using hw (boundary u v g)
  rw [sum_pair h]

private def term (P : ℕ → Prop) (t : ℕ) : ℝ := if P t then 1/(t:ℝ) else 0

private theorem pointwise (hr : r ∈ MissingPrimes) (u v t : ℕ) :
    2 * term (observed u v) t + term (mismatch r) t ≤
      ((incident u v r t).card:ℝ) * (1/t) + term selected t + 2 * term (flat u v r) t := by
  have hn : 0 ≤ term (flat u v r) t := by unfold term; split <;> positivity
  have hp : 0 ≤ ((incident u v r t).card:ℝ) * (1/(t:ℝ)) := by positivity
  by_cases ho : observed u v t
  · obtain ⟨j,hj,hq⟩ := ho
    have hs : selected t := ⟨j,hq⟩
    rw [show term (observed u v) t = 1/t from ite_eq_left ⟨j,hj,hq⟩,
      show term selected t = 1/t from ite_eq_left hs]
    by_cases ha : t ≡ 1 [MOD r]
    · have hmis : mismatch r t :=
        ⟨j,hq,ha,fun h => missing_not_dvd_prod hr j ((test (hq.symm ▸ ha : q j ≡ 1 [MOD r])).mp h)⟩
      rw [show term (mismatch r) t = 1/t from ite_eq_left hmis]
      by_cases hf : flat u v r t
      · rw [show term (flat u v r) t = 1/t from ite_eq_left hf]
        linarith
      obtain ⟨a,b,h⟩ := split_exists hj
      have hh : (2:ℝ) ≤ (incident u v r t).card := by
        subst t
        exact_mod_cast two h ha hf
      linarith [mul_le_mul_of_nonneg_right hh (show 0 ≤ 1/(t:ℝ) by positivity)]
    · have hmis : ¬mismatch r t := fun ⟨_,_,he,_⟩ => ha he
      rw [show term (mismatch r) t = 0 from ite_eq_right hmis]
      have hh : (1:ℝ) ≤ (incident u v r t).card := by
        subst t
        exact_mod_cast one hr hj ha
      linarith [mul_le_mul_of_nonneg_right hh (show 0 ≤ 1/(t:ℝ) by positivity)]
  have he : term (mismatch r) t ≤ term selected t := by
    by_cases h : mismatch r t
    · obtain ⟨j,hj,_⟩ := h
      rw [show term selected t = 1/t from ite_eq_left ⟨j,hj⟩]
      unfold term
      split <;> first | exact le_rfl | positivity
    rw [show term (mismatch r) t = 0 from ite_eq_right h]
    unfold term
    split <;> positivity
  rw [show term (observed u v) t = 0 from ite_eq_right ho]
  linarith

theorem finite_bound (hr : r ∈ MissingPrimes) (u v : ℕ) {x : ℝ}
    (hx : 0 < Real.log (Real.log x)) :
    2 * mass (observed u v) x + mass (mismatch r) x ≤
      cost u v r x + mass selected x + 2 * mass (flat u v r) x := by
  let S := (Icc 2 ⌊x⌋₊).filter Nat.Prime
  let w (t : ℕ) : ℝ := if t ≤ ⌊x⌋₊ then 1/(t:ℝ) else 0
  have hc := sum_incident u v r S w (fun _ => by unfold w; split <;> positivity)
  have he (t : ℕ) (ht : t ∈ S) : w t = 1/t :=
    ite_eq_left (mem_Icc.mp (mem_filter.mp ht).1).2
  unfold cost mass
  simp only [← mul_div_assoc,← add_div]
  apply div_le_div_of_nonneg_right _ hx.le
  refine le_trans ?_ (add_le_add_left (add_le_add_left hc _) _)
  rw [mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
  apply sum_le_sum
  intro t ht
  rw [he t ht]
  exact pointwise hr u v t

/-- At every sufficiently large cutoff, throughout all sufficiently
long observations, either the endpoint cost exceeds one or the equal
states carry at least half the progression's limiting weight, up to ε. -/
theorem alternative (hw : WeakMullin) (hr : r ∈ MissingPrimes) (u : ℕ)
    {c : ℝ} (hc : 2*c < 1 / (r.totient:ℝ)) :
    ∀ᶠ x in atTop, ∀ᶠ v in atTop, 1 < cost u v r x ∨ c < mass (flat u v r) x := by
  have hall : Tendsto (mass selected) atTop (𝓝 1) := by
    rw [← show passes ∅ = selected by funext t; simp [passes]]
    simpa using pass_limit hw ∅ (by simp)
  have hlim := (missed_limit hw hr).sub hall
  obtain ⟨y,hy,hy'⟩ := exists_between (show 1+2*c-2 < 1 / (r.totient:ℝ) - 1 by linarith)
  have hpos := (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually
    (eventually_gt_atTop 0)
  filter_upwards [observed_large hw u (show (1+2*c-y)/2 < 1 by linarith),
    hlim.eventually_const_lt hy',hpos] with x ho ht hx
  filter_upwards [ho] with v hv
  have hh := finite_bound hr u v (x := x) hx
  by_cases he : 1 < cost u v r x
  · exact Or.inl he
  exact Or.inr (by linarith)

private theorem same_least {k s : ℕ} (ht : HeadDynamics.head s = r)
    (hj : (k*prod j+1).minFac = r) (he : (prod s : ZMod r) = prod j) :
    (k*prod s+1).minFac = r := by
  have hp := ht ▸ HeadDynamics.head_prime s
  have hd : r ∣ k*prod j+1 := hj ▸ Nat.minFac_dvd _
  have hs : r ∣ k*prod s+1 := by
    rw [← ZMod.natCast_eq_zero_iff,Nat.cast_add,Nat.cast_mul,he,← Nat.cast_mul,
      ← Nat.cast_add,ZMod.natCast_eq_zero_iff]
    exact hd
  refine le_antisymm (Nat.minFac_le_of_dvd hp.two_le hs) ?_
  by_contra! h
  have hf := Nat.minFac_prime (show k*prod s+1 ≠ 1 by
    intro he
    exact hp.not_dvd_one (he ▸ hs))
  obtain ⟨i,hi,he⟩ := HeadDynamics.inBag_of_prime_lt_head hf (h.trans_eq ht.symm)
  have hm : (k*prod s+1).minFac ∣ prod s := he ▸ seq_dvd_prod i s hi
  exact hf.not_dvd_one ((Nat.dvd_add_right (dvd_mul_of_dvd_right hm k)).mp (Nat.minFac_dvd _))

private theorem returns (hr : r ∈ MissingPrimes) (hab : a ≤ b)
    (he : (prod a : ZMod r) = prod b) :
    WindowEscape.segment a b ≡ 1 [MOD r] := by
  let : Fact r.Prime := ⟨hr.1⟩
  have hn := (ZMod.natCast_eq_zero_iff _ _).not.mpr (missing_not_dvd_prod hr a)
  rw [← WindowEscape.product hab,Nat.cast_mul] at he
  rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_one]
  exact mul_left_cancel₀ hn (he.symm.trans (mul_one _).symm)

/-- In the stalled-head case the same dilation gives the least factor r
at all four boundaries. Each nonempty child returns modulo r, but
cannot return modulo the smaller prime selected at its right edge. -/
theorem four (hr : r ∈ MissingPrimes) (hu : ∀ s ≥ u, HeadDynamics.head s = r)
    (hf : flat u v r t) :
    ∃ j a b, Split u v j a b ∧ q j = t ∧
      (∃ k ∈ Ico 2 r, repeatAt k r j ∧
        (k*prod a+1).minFac = r ∧ (k*prod b+1).minFac = r) ∧
      WindowEscape.segment a j ≡ 1 [MOD r] ∧ WindowEscape.segment (j+1) b ≡ 1 [MOD r] ∧
      (a < j → ¬WindowEscape.segment a j ≡ 1 [MOD t]) ∧
      (j+1 < b → b < v → ¬WindowEscape.segment (j+1) b ≡ 1 [MOD q b]) := by
  obtain ⟨j,a,b,h,rfl,ht,ha,_,hb⟩ := hf
  have hj := h.start.trans h.loc
  obtain ⟨k,hk,hrep⟩ := short_repeat (hu j hj)
    ⟨ht,fun hc => missing_not_dvd_prod hr j ((test ht).mp hc)⟩
  refine ⟨j,a,b,h,rfl,⟨k,hk,hrep,same_least (hu a h.start) hrep.1 ha,
    same_least (hu b (hj.trans h.stop.le)) hrep.2 hb.symm⟩,
    returns hr h.loc ha,returns hr h.stop hb,fun hl => ?_,fun hl hv => ?_⟩
  · exact no_suffix (h.first hl).1 (h.stop.trans_le h.last) (mem_Ico.mpr ⟨le_rfl,hl⟩)
  · exact no_suffix (h.second hl).1 hv (mem_Ico.mpr ⟨le_rfl,hl⟩)

end GapRepeats
