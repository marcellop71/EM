import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic

/-!
# Two marked values for a Sylvester iterate

We work over the integers and keep all finite critical values integral
by scaling the tower. A polynomial with two equal marked values and a
third marked point where its derivative vanishes reduces the number of
marks. The degree estimate pays for precisely the repeated factors.
-/

open Finset Polynomial

namespace TowerMarks

/-- Primes above the marks of g are covered by f and a monic polynomial
q of controlled degree. The target polynomial f is kept separate. -/
def Tracks (f g : ℤ[X]) (S : Finset ℤ) : Prop :=
  g.Monic ∧ 0 < g.natDegree ∧ ∃ q : ℤ[X], q.Monic ∧
    f.natDegree + q.natDegree + g.natDegree ≤ S.card * g.natDegree + 1 ∧
    ∀ x p : ℤ, Prime p → ∀ s ∈ S, p ∣ g.eval x - s → p ∣ f.eval x * q.eval x

theorem monic_sub (g : ℤ[X]) (hg : g.Monic) (hd : 0 < g.natDegree) (s : ℤ) :
    (g - C s).Monic :=
  hg.sub_of_left (degree_C_le.trans_lt (natDegree_pos_iff_degree_pos.mp hd))

theorem Tracks.insert_mark {f g : ℤ[X]} {S : Finset ℤ} (h : Tracks f g S) (a : ℤ) :
    Tracks f g (insert a S) := by
  by_cases ha : a ∈ S
  · rwa [insert_eq_of_mem ha]
  obtain ⟨hg,hd,q,hq,hb,hc⟩ := h
  have hm := monic_sub g hg hd a
  refine ⟨hg,hd,q * (g - C a),hq.mul hm,?_,?_⟩
  · rw [hq.natDegree_mul hm,natDegree_sub_C,card_insert_of_notMem ha,add_mul,one_mul]
    omega
  intro x p hp s hs hdv
  rw [eval_mul,eval_sub,eval_C,← mul_assoc]
  rcases mem_insert.mp hs with rfl|hs
  · exact dvd_mul_of_dvd_right hdv _
  exact dvd_mul_of_dvd_left (hc _ _ hp s hs hdv) _

/-- Distinct linear factors over the integers may have nonunit
resultant. Prove divisibility over the rationals and descend by monicity. -/
private theorem divide {S : Finset ℤ} {w : ℤ → ℕ} {P : ℤ[X]}
    (h : ∀ s ∈ S, (X-C s)^w s ∣ P) :
    (∏ s ∈ S, (X-C s)^w s) ∣ P := by
  have hm : (∏ s ∈ S, (X-C s)^w s).Monic :=
    monic_prod_of_monic _ _ fun s _ => (monic_X_sub_C s).pow _
  let j := Int.castRingHom ℚ
  have hj : Function.Injective j := Int.cast_injective
  rw [← map_dvd_map j hj hm, Polynomial.map_prod]
  refine prod_dvd_of_coprime (fun a _ b _ hab => ?_)
    (fun s hs => Polynomial.map_dvd j (h s hs))
  simp only [Function.onFun, Polynomial.map_pow, Polynomial.map_sub,map_X,map_C]
  exact (pairwise_coprime_X_sub_C hj hab).pow

private theorem factor_of_prod {p : ℤ} (hp : Prime p) {S : Finset ℤ} {u : ℤ → ℤ}
    (h : p ∣ ∏ s ∈ S, u s) : ∃ s ∈ S, p ∣ u s := by
  induction S using Finset.induction_on with
  | empty => exact (hp.not_dvd_one (by simpa using h)).elim
  | @insert a S ha ih =>
    rw [prod_insert ha] at h
    rcases hp.dvd_or_dvd h with hd|hd
    · exact ⟨a,mem_insert_self _ _,hd⟩
    obtain ⟨s,hs,hh⟩ := ih hd
    exact ⟨s,mem_insert_of_mem hs,hh⟩

/-- One step of the construction. The multiplicities w account for
at least deg H - 1 extra copies of the old marked factors. -/
theorem Tracks.lift {f g : ℤ[X]} {S : Finset ℤ} (h : Tracks f g S)
    (H : ℤ[X]) (hH : H.Monic) (hdH : 0 < H.natDegree)
    (w : ℤ → ℕ) (hw : ∀ s ∈ S, (X - C s)^w s ∣ H - C (H.eval s))
    (hs : S.card + H.natDegree ≤ (∑ s ∈ S, w s) + 1) :
    Tracks f (H.comp g) (S.image fun s => H.eval s) := by
  obtain ⟨hg,hd,q,hq,hb,hc⟩ := h
  let T := S.image fun s => H.eval s
  let P := ∏ y ∈ T, (H - C y)
  let A := ∏ s ∈ S, (X - C s)^w s
  have hP : P.Monic := monic_prod_of_monic _ _ fun s _ => monic_sub _ hH hdH s
  have hA : A.Monic := monic_prod_of_monic _ _ fun s _ => (monic_X_sub_C s).pow _
  have hdiv : A ∣ P := divide fun s hmem => (hw s hmem).trans
    (dvd_prod_of_mem (fun y => H - C y) (mem_image_of_mem _ hmem))
  obtain ⟨Q,hQ⟩ := hdiv
  have hm : Q.Monic := hA.of_mul_monic_left (hQ ▸ hP)
  have he : T.card * H.natDegree = (∑ s ∈ S, w s) + Q.natDegree := by
    have hu := congrArg natDegree hQ
    rw [hA.natDegree_mul hm] at hu
    unfold A P at hu
    rw [natDegree_prod _ _ (fun y _ => (monic_sub _ hH hdH y).ne_zero),
      natDegree_prod _ _ (fun s _ => ((monic_X_sub_C s).pow (w s)).ne_zero)] at hu
    simpa only [natDegree_sub_C,natDegree_pow,natDegree_X_sub_C,natDegree_X,mul_one,sum_const,
      smul_eq_mul] using hu
  have hm' := hm.comp hg hd.ne'
  refine ⟨hH.comp hg hd.ne',by rw [natDegree_comp]; positivity,
    q * Q.comp g,hq.mul hm',?_,?_⟩
  · rw [hq.natDegree_mul hm',natDegree_comp,natDegree_comp,← mul_assoc]
    change _ ≤ T.card * H.natDegree * g.natDegree + 1
    rw [he,add_mul]
    have hu := Nat.mul_le_mul_right g.natDegree hs
    rw [add_mul,add_mul,one_mul] at hu
    omega
  intro x p hp y hy hpy
  rw [eval_comp] at hpy
  have hPP : p ∣ P.eval (g.eval x) := by
    unfold P
    rw [eval_prod]
    exact (show p ∣ eval (eval x g) (H - C y) by simpa using hpy).trans
      (dvd_prod_of_mem (fun t => eval (eval x g) (H - C t)) hy)
  rw [hQ,eval_mul] at hPP
  rw [eval_mul,eval_comp,← mul_assoc]
  rcases hp.dvd_or_dvd hPP with ha|ha
  · unfold A at ha
    rw [eval_prod] at ha
    obtain ⟨s,hs',hsd⟩ := factor_of_prod hp ha
    rw [eval_pow,eval_sub,eval_X,eval_C] at hsd
    exact dvd_mul_of_dvd_left (hc _ _ hp _ hs' (hp.dvd_of_dvd_pow hsd)) _
  exact dvd_mul_of_dvd_right ha _

private theorem double {g : ℤ[X]} {a : ℤ} (h : eval a (derivative g) = 0) :
    (X-C a)^2 ∣ g - C (eval a g) := by
  obtain ⟨q,hq⟩ := (dvd_iff_isRoot.mpr (show IsRoot (g-C (eval a g)) a by simp [IsRoot]))
  have he := congrArg (fun r : ℤ[X] => eval a (derivative r)) hq
  have hh : eval a q = 0 := by simpa [h] using he.symm
  rw [sq,hq]
  exact mul_dvd_mul_left _ (dvd_iff_isRoot.mpr hh)

private theorem ordered {S : Finset ℤ} (h : 2 < S.card) :
    ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, a < b ∧ b < c := by
  obtain ⟨a,ha,b,hb,c,hc,h1,h2,h3⟩ := two_lt_card.mp h
  rcases lt_or_gt_of_ne h1 with h1|h1 <;> rcases lt_or_gt_of_ne h2 with h2|h2 <;>
    rcases lt_or_gt_of_ne h3 with h3|h3
  all_goals first
    | exact ⟨a,ha,b,hb,c,hc,by omega,by omega⟩
    | exact ⟨a,ha,c,hc,b,hb,by omega,by omega⟩
    | exact ⟨b,hb,a,ha,c,hc,by omega,by omega⟩
    | exact ⟨b,hb,c,hc,a,ha,by omega,by omega⟩
    | exact ⟨c,hc,a,ha,b,hb,by omega,by omega⟩
    | exact ⟨c,hc,b,hb,a,ha,by omega,by omega⟩

/-- Merge a and c. The exponents make b a critical point. -/
theorem Tracks.shrink {f g : ℤ[X]} {S : Finset ℤ} (h : Tracks f g S) (hs : 2 < S.card) :
    ∃ (G : ℤ[X]) (T : Finset ℤ), Tracks f G T ∧ 2 ≤ T.card ∧ T.card < S.card := by
  obtain ⟨a,ha,b,hb,c,hc,hab,hbc⟩ := ordered hs
  have hac := hab.trans hbc
  let u := (b-a-1).toNat
  let v := (c-b-1).toNat
  have hu : ((u+1:ℕ):ℤ) = b-a := by unfold u; omega
  have hv : ((v+1:ℕ):ℤ) = c-b := by unfold v; omega
  let H := (X-C a)^(u+1) * (X-C c)^(v+1)
  have hH : H.Monic := ((monic_X_sub_C a).pow _).mul ((monic_X_sub_C c).pow _)
  have hd : H.natDegree = (u+1)+(v+1) := by
    unfold H
    rw [((monic_X_sub_C a).pow _).natDegree_mul ((monic_X_sub_C c).pow _)]
    simp only [natDegree_pow,natDegree_X_sub_C,mul_one]
  have ea : H.eval a = 0 := by simp [H]
  have ec : H.eval c = 0 := by simp [H]
  have eb : H.eval b ≠ 0 := by
    simp only [H,eval_mul,eval_pow,eval_sub,eval_X,eval_C]
    exact mul_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr hab.ne'))
      (pow_ne_zero _ (sub_ne_zero.mpr hbc.ne))
  have hb' : (X-C b)^2 ∣ H - C (H.eval b) := by
    apply double
    simp only [H,derivative_mul,derivative_pow,derivative_X_sub_C,Nat.add_sub_cancel,
      mul_one,eval_add,eval_mul,eval_C,eval_pow,eval_sub,eval_X,hu,hv]
    rw [pow_succ,pow_succ]
    ring
  let w (s : ℤ) := 1 + (if s=a then u else 0) + (if s=c then v else 0) +
    (if s=b then 1 else 0)
  have hw (s : ℤ) (_ : s ∈ S) : (X-C s)^w s ∣ H - C (H.eval s) := by
    by_cases hsa : s = a
    · subst s
      rw [ea,map_zero,sub_zero,show w a = u+1 by simp [w,hac.ne,hab.ne,add_comm]]
      exact dvd_mul_right _ _
    by_cases hsc : s = c
    · subst s
      rw [ec,map_zero,sub_zero,show w c = v+1 by simp [w,hac.ne',hbc.ne',add_comm]]
      exact dvd_mul_left _ _
    by_cases hsb : s = b
    · subst s
      rwa [show w b = 2 by simp [w,hsa,hsc]]
    rw [show w s = 1 by simp [w,hsa,hsc,hsb],pow_one,dvd_iff_isRoot]
    simp [IsRoot]
  have hs' : S.card + H.natDegree ≤ (∑ s ∈ S, w s) + 1 := by
    simp [w,hd,sum_add_distrib,ha,hb,hc]
    omega
  refine ⟨_,_,h.lift H hH (by omega) w hw hs',?_,?_⟩
  · exact one_lt_card.mpr ⟨_,mem_image_of_mem _ ha,_,mem_image_of_mem _ hb,
      fun he => eb (he.symm.trans ea)⟩
  exact lt_of_le_of_ne card_image_le fun he =>
    hac.ne ((card_image_iff.mp he) ha hc (ea.trans ec.symm))

/-- The arithmetic data used by the final abc application. -/
def TwoMarks (f : ℤ[X]) : Prop :=
  ∃ (g q : ℤ[X]) (a b : ℤ), a < b ∧ g.Monic ∧ 0 < g.natDegree ∧ q.Monic ∧
    f.natDegree + q.natDegree ≤ g.natDegree + 1 ∧
    ∀ x p : ℤ, Prime p → p ∣ (g.eval x - a) * (g.eval x - b) → p ∣ f.eval x * q.eval x

theorem Tracks.reduce {f g : ℤ[X]} {S : Finset ℤ} (h : Tracks f g S) (hs : 2 ≤ S.card) :
    TwoMarks f := by
  induction S using (measure (fun T : Finset ℤ => T.card)).wf.induction generalizing g with
  | _ S ih =>
    rcases hs.eq_or_lt with he|hl
    · obtain ⟨a,b,hab,hs'⟩ := card_eq_two.mp he.symm
      obtain ⟨a,b,hab,hs'⟩ : ∃ a b : ℤ, a < b ∧ S = {a,b} := by
        rcases lt_or_gt_of_ne hab with ht|ht
        · exact ⟨a,b,ht,hs'⟩
        · exact ⟨b,a,ht,hs'.trans (pair_comm _ _)⟩
      obtain ⟨hg,hd,q,hq,hb,hc⟩ := h
      refine ⟨g,q,a,b,hab,hg,hd,hq,by rw [← he,two_mul] at hb; omega,?_⟩
      intro x p hp hdiv
      rcases hp.dvd_or_dvd hdiv with h1|h1
      · exact hc x p hp a (by simp [hs']) h1
      exact hc x p hp b (by simp [hs']) h1
    obtain ⟨G,T,hT,h2,ht⟩ := h.shrink hl
    exact ih T ht hT h2

/-- If E is the current Euclid number, the coordinate at step k is 2 * scale k * E. -/
def scale : ℕ → ℕ
  | 0 => 1
  | k+1 => 2 * scale k ^ 2

theorem scale_pos (k : ℕ) : 0 < scale k := by
  induction k <;> rw [scale] <;> positivity

noncomputable def quad (c : ℤ) := (X - C c)^2 + C (3*c^2)

theorem quad_monic (c : ℤ) : (quad c).Monic := by
  apply ((monic_X_sub_C c).pow 2).add_of_left
  apply degree_C_le.trans_lt
  rw [← natDegree_pos_iff_degree_pos,natDegree_pow,natDegree_X_sub_C]
  decide

theorem quad_degree (c : ℤ) : (quad c).natDegree = 2 := by
  rw [quad,natDegree_add_C,natDegree_pow,natDegree_X_sub_C,mul_one]

noncomputable def tower : ℕ → ℤ[X]
  | 0 => X
  | k+1 => (quad (scale k)).comp (tower k)

theorem tower_degree (k : ℕ) : (tower k).natDegree = 2^k := by
  induction k with
  | zero => rw [tower,natDegree_X,pow_zero]
  | succ k ih => rw [tower,natDegree_comp,quad_degree,ih,pow_succ']

private theorem marked (k : ℕ) :
    ∃ S : Finset ℤ, Tracks 1 (tower k) S ∧ 0 ∉ S ∧ (0 < k → S.Nonempty) := by
  induction k with
  | zero =>
    rw [tower]
    exact ⟨∅,⟨monic_X,by simp,1,monic_one,by simp,by simp⟩,by simp,by simp⟩
  | succ k ih =>
    obtain ⟨S,h,-,-⟩ := ih
    let c : ℤ := scale k
    have hc : 0 < c := by unfold c; exact_mod_cast scale_pos k
    let T := insert c S
    have hmem : c ∈ T := mem_insert_self _ _
    let w (s : ℤ) := 1 + if s=c then 1 else 0
    have hw (s : ℤ) (_ : s ∈ T) : (X-C s)^w s ∣ quad c - C ((quad c).eval s) := by
      by_cases he : s = c
      · subst s
        rw [show w c = 2 by simp [w],quad,eval_add,eval_pow,eval_sub,eval_X,eval_C,eval_C,
          sub_self,zero_pow (by decide : 2 ≠ 0),zero_add,add_sub_cancel_right]
      rw [show w s = 1 by simp [w,he],pow_one,dvd_iff_isRoot]
      simp [IsRoot]
    have hs : T.card + (quad c).natDegree ≤ (∑ s ∈ T, w s) + 1 := by
      simp [w,quad_degree,sum_add_distrib,hmem,add_assoc]
    rw [tower]
    refine ⟨_,(h.insert_mark c).lift (quad c) (quad_monic _) (by rw [quad_degree]; decide)
      w hw hs,?_,fun _ => ⟨_,mem_image_of_mem _ hmem⟩⟩
    intro hm
    obtain ⟨s,_,he⟩ := mem_image.mp hm
    have hpos : 0 < eval s (quad c) := by
      rw [quad,eval_add,eval_pow,eval_sub,eval_C,eval_X,eval_C]
      positivity
    exact hpos.ne' he

theorem tower_monic (k : ℕ) : (tower k).Monic := (marked k).choose_spec.1.1

theorem tower_two {k : ℕ} (hk : 0 < k) : TwoMarks (tower k) := by
  obtain ⟨S,⟨hm,hd,q,hq,hb,hc⟩,hz,hs⟩ := marked k
  have ht : Tracks (tower k) (tower k) (insert 0 S) := by
    refine ⟨hm,hd,q,hq,?_,?_⟩
    · rw [card_insert_of_notMem hz,add_mul,one_mul]
      omega
    intro x p hp s hmem hdiv
    rcases mem_insert.mp hmem with rfl|hs'
    · rw [sub_zero] at hdiv
      exact dvd_mul_of_dvd_left hdiv _
    have hu := hc _ _ hp _ hs' hdiv
    rw [eval_one,one_mul] at hu
    exact dvd_mul_of_dvd_right hu _
  apply ht.reduce
  rw [card_insert_of_notMem hz]
  have := card_pos.mpr (hs hk)
  omega

end TowerMarks
