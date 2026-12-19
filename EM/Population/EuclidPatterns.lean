import EM.Population.EuclidSquareClasses
import EM.Population.QuadraticPattern

/-!
# Quadratic signs of the Euclid numbers up to the square root

A prescribed sequence of signs on all Euclid numbers E with E² ≤ q
matches a set of primes q of bounded reciprocal sum. The bound is
uniform in the prescription. Both external inputs are checked together
with the EM argument on PF1.
-/

open Finset Mullin EuclidRadical EuclidSquareClasses QuadraticPattern
open scoped NumberTheorySymbols

namespace EuclidPatterns

/-- Only use Euclid numbers up to the square root of the test prime. -/
def Matches (τ : ℕ → ℤ) (q : ℕ) : Prop :=
  q.Prime ∧ q ≠ 2 ∧ ∀ i, (prod i+1)^2 ≤ q → J(((prod i+1 : ℕ) : ℤ) | q) = τ i

private theorem coprime {m q : ℕ} (hq : q.Prime) (hm : 0 < m) (hl : m^2 ≤ q) :
    (m : ℤ).gcd ↑q = 1 := by
  rw [Int.gcd_natCast_natCast, Nat.gcd_comm]
  apply Nat.Coprime.gcd_eq_one
  apply hq.coprime_iff_not_dvd.mpr
  intro hd
  have hh := Nat.le_of_dvd hm hd
  nlinarith [hq.two_le]

private theorem expand (S : Finset ℕ) (q : ℕ) :
    J(((∏ p ∈ S, p : ℕ) : ℤ) | q) = ∏ p ∈ S, J((p : ℤ) | q) := by
  induction S using Finset.induction_on with
  | empty => simp [jacobiSym.one_left]
  | @insert p S hp ih =>
    rw [prod_insert hp,prod_insert hp,Nat.cast_mul,jacobiSym.mul_left,ih]

private theorem value {τ : ℕ → ℤ} {q i : ℕ} (hq : Matches τ q) (hl : (prod i+1)^2 ≤ q) :
    (∏ p ∈ (kernel i).primeFactors, J((p : ℤ) | q)) = τ i ∧ τ i ≠ 0 := by
  obtain ⟨b,hk,hb,he,hs⟩ := kernel_spec i
  have hg := coprime hq.1 (Nat.succ_pos (prod i)) hl
  have hs' := hq.2.2 i hl
  have hz : τ i ≠ 0 := fun h => (jacobiSym.eq_zero_iff.mp (hs'.trans h)).2 hg
  have hbg : (b : ℤ).gcd ↑q = 1 := by
    refine coprime hq.1 hb (le_trans ?_ hl)
    rw [← he]
    exact Nat.pow_le_pow_left ((Nat.le_self_pow (by decide : 2 ≠ 0) _).trans
      (Nat.le_mul_of_pos_right _ hk)) _
  rw [← he,Nat.cast_mul,Nat.cast_pow,jacobiSym.mul_left,jacobiSym.sq_one' hbg,one_mul] at hs'
  rw [← expand, Nat.prod_primeFactors_of_squarefree hs]
  exact ⟨hs',hz⟩

private def Agree (S : Finset ℕ) (q q' : ℕ) : Prop :=
  ∀ p ∈ S, J((p : ℤ) | q) = J((p : ℤ) | q')

private theorem recover {τ : ℕ → ℤ} {q q' p i : ℕ}
    (hq : Matches τ q) (hq' : Matches τ q')
    (hl : (prod i+1)^2 ≤ q) (hl' : (prod i+1)^2 ≤ q')
    (hp : p ∈ (kernel i).primeFactors)
    (ha : Agree ((kernel i).primeFactors.erase p) q q') :
    J((p : ℤ) | q) = J((p : ℤ) | q') := by
  obtain ⟨h,hz⟩ := value hq hl
  have h' := (value hq' hl').1
  have hu := Finset.prod_congr (s₁ := (kernel i).primeFactors.erase p) rfl ha
  rw [← mul_prod_erase _ _ hp,hu] at h
  rw [← mul_prod_erase _ _ hp] at h'
  exact mul_right_cancel₀ (right_ne_zero_of_mul (h'.trans_ne hz)) (h.trans h'.symm)

/-- Signs at T follow from the other signs and the prescribed values.
The primes of M can occur in several of the Euclid numbers used. -/
private def Determines (M : ℕ) (T : Finset ℕ) : Prop :=
  ∀ τ : ℕ → ℤ, ∀ q q', Matches τ q → Matches τ q' → M^2 ≤ q → M^2 ≤ q' →
    Agree (M.primeFactors \ T) q q' → Agree M.primeFactors q q'

private theorem enlarge {M i p : ℕ} {T : Finset ℕ} (hm : 0 < M) (ht : T ⊆ M.primeFactors)
    (h : Determines M T) (hp : p ∈ (kernel i).primeFactors) (hn : ¬ p ∣ M) :
    Determines (M*(prod i+1)) (insert p T) := by
  intro τ q q' hq hq' hl hl' ha
  have hnew := Nat.mul_pos hm (Nat.succ_pos (prod i))
  have hs := Nat.primeFactors_mono (dvd_mul_right M (prod i+1)) hnew.ne'
  have hu := Nat.pow_le_pow_left (Nat.le_mul_of_pos_right M (Nat.succ_pos (prod i))) 2
  have hold : Agree M.primeFactors q q' := by
    apply h τ q q' hq hq' (hu.trans hl) (hu.trans hl')
    intro t hmem
    obtain ⟨htm,htt⟩ := mem_sdiff.mp hmem
    have hne : t ≠ p := fun he => hn (he ▸ Nat.dvd_of_mem_primeFactors htm)
    exact ha t (mem_sdiff.mpr ⟨hs htm,by simp [hne,htt]⟩)
  have heq (t : ℕ) (htm : t ∈ (M*(prod i+1)).primeFactors) (hne : t ≠ p) :
      J((t : ℤ) | q) = J((t : ℤ) | q') := by
    by_cases hT : t ∈ T
    · exact hold t (ht hT)
    exact ha t (mem_sdiff.mpr ⟨htm,by simp [hne,hT]⟩)
  intro t htm
  by_cases he : t = p
  · subst t
    have hv := Nat.pow_le_pow_left (Nat.le_mul_of_pos_left (prod i+1) hm) 2
    apply recover hq hq' (hv.trans hl) (hv.trans hl') hp
    intro u hu'
    exact heq u (Nat.primeFactors_mono (dvd_mul_of_dvd_right (kernel_dvd i) M) hnew.ne'
      (mem_of_mem_erase hu')) (ne_of_mem_erase hu')
  exact heq t htm he

private theorem controls (hj : JointBound) :
    ∃ D : ℕ, 2 ≤ D ∧ ∀ r : ℕ, ∃ (M : ℕ) (T : Finset ℕ), 0 < M ∧ ¬ 2 ∣ M ∧
      2*M ≤ 2^(D^r) ∧ T ⊆ M.primeFactors ∧ T.card = r ∧ Determines M T := by
  obtain ⟨d,hd,h⟩ := cheap_escape hj
  refine ⟨d+1,by omega,?_⟩
  intro r
  induction r with
  | zero =>
    refine ⟨1,∅,one_pos,by decide,by simp,empty_subset _,card_empty,?_⟩
    intro τ q q' _ _ _ _ ha
    simpa using ha
  | succ r ih =>
    obtain ⟨M,T,hm,h2,hb,ht,hc,hD⟩ := ih
    obtain ⟨i,⟨p,hp,hk,hn⟩,hu⟩ := h (2*M) (by omega)
    have hne : ¬ p ∣ M := fun hv => hn (dvd_mul_of_dvd_right hv _)
    have hpm := Nat.mem_primeFactors.mpr ⟨hp,hk,(kernel_pos i).ne'⟩
    have hnot : p ∉ T := fun hv => hne (Nat.dvd_of_mem_primeFactors (ht hv))
    have hpos := Nat.mul_pos hm (Nat.succ_pos (prod i))
    refine ⟨M*(prod i+1),insert p T,hpos,?_,?_,?_,by rw [card_insert_of_notMem hnot,hc],
      enlarge hm ht hD hpm hne⟩
    · rw [Nat.prime_two.dvd_mul]
      have := EuclidClasses.euclid_mod_four i
      omega
    · rw [← mul_assoc,pow_succ (d+1) r,pow_mul]
      calc
        _ ≤ (2*M)*(2*M)^d := Nat.mul_le_mul_left _ hu
        _ = (2*M)^(d+1) := (pow_succ' _ _).symm
        _ ≤ _ := Nat.pow_le_pow_left hb _
    · exact insert_subset (Nat.primeFactors_mono (dvd_mul_of_dvd_right (kernel_dvd i) M)
        hpos.ne' hpm) (ht.trans (Nat.primeFactors_mono (dvd_mul_right _ _) hpos.ne'))

private theorem patterns {C B : ℝ} (hBT : BrunTitchmarsh C B) (hC : 0 ≤ C) (hB : 1 < B)
    {M : ℕ} (hm : 0 < M) (h2 : ¬ 2 ∣ M) {T : Finset ℕ}
    (ht : T ⊆ M.primeFactors) (hD : Determines M T)
    {X : ℕ} (hX : B ≤ (X : ℝ) / ((4 * ∏ p ∈ M.primeFactors, p : ℕ) : ℝ))
    {τ : ℕ → ℤ} {F : Finset ℕ} (hF : ∀ q ∈ F, Matches τ q ∧ M^2 ≤ q ∧ q ≤ X) :
    (F.card : ℝ) ≤ C * X / (2 ^ T.card *
      Real.log ((X : ℝ) / ((4 * ∏ p ∈ M.primeFactors, p : ℕ) : ℝ))) := by
  let S := M.primeFactors
  let U := S \ T
  have hp (p : ℕ) (h : p ∈ S) : p.Prime ∧ p ≠ 2 :=
    ⟨Nat.prime_of_mem_primeFactors h,fun he => h2 (he ▸ Nat.dvd_of_mem_primeFactors h)⟩
  have hsign (q : ℕ) (hq : q ∈ F) (p : ℕ) (h : p ∈ S) :
      J((p : ℤ) | q) = 1 ∨ J((p : ℤ) | q) = -1 := by
    have hu := Nat.le_of_dvd hm (Nat.dvd_of_mem_primeFactors h)
    exact jacobiSym.eq_one_or_neg_one (coprime (hF q hq).1.1 (hp p h).1.pos
      ((Nat.pow_le_pow_left hu _).trans (hF q hq).2.1))
  let a (q : ℕ) := U.filter fun p : ℕ => J((p : ℤ) | q) = 1
  have hmaps : ∀ q ∈ F, a q ∈ U.powerset :=
    fun q _ => mem_powerset.mpr (filter_subset _ _)
  let Y := C * X / (2 ^ S.card * Real.log ((X : ℝ) / ((4 * ∏ p ∈ S, p : ℕ) : ℝ)))
  have hlog := Real.log_pos (hB.trans_le hX)
  have hy : 0 ≤ Y := by unfold Y S; positivity
  have hb (u : Finset ℕ) : ((F.filter (fun q => a q = u)).card : ℝ) ≤ Y := by
    rcases (F.filter fun q => a q = u).eq_empty_or_nonempty with he | ⟨q,hq⟩
    · rwa [he,card_empty,Nat.cast_zero]
    obtain ⟨hf,ha⟩ := mem_filter.mp hq
    refine le_trans ?_ (good_card hBT hC hB S hp (fun p => J((p : ℤ) | q)) (hsign q hf) X hX)
    apply Nat.cast_le.mpr
    apply card_le_card
    intro w hw
    obtain ⟨hg,hw'⟩ := mem_filter.mp hw
    obtain ⟨hqw,hl,hr⟩ := hF w hg
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hqw.1.pos,hr⟩,hqw.1,hqw.2.1,
      hD τ w q hqw (hF q hf).1 hl (hF q hf).2.1 ?_⟩
    intro p hu
    have hh : p ∈ a w ↔ p ∈ a q := by rw [hw',ha]
    change p ∈ U at hu
    simp only [a,mem_filter,hu,true_and] at hh
    rcases hsign w hg p (mem_sdiff.mp hu).1 with h|h
    · exact h.trans (hh.mp h).symm
    rcases hsign q hf p (mem_sdiff.mp hu).1 with k|k
    · exact (hh.mpr k).trans k.symm
    exact h.trans k.symm
  have hc : S.card = U.card + T.card := by
    change T ⊆ S at ht
    rw [show U = S \ T from rfl,card_sdiff_of_subset ht,Nat.sub_add_cancel (card_le_card ht)]
  calc
    (F.card : ℝ) = ∑ u ∈ U.powerset, ((F.filter (fun q => a q = u)).card : ℝ) := by
      rw [card_eq_sum_card_fiberwise hmaps]; push_cast; rfl
    _ ≤ ∑ _u ∈ U.powerset, Y := sum_le_sum fun u _ => hb u
    _ = _ := by
      rw [sum_const,nsmul_eq_mul,card_powerset]
      unfold Y
      rw [hc,pow_add,Nat.cast_pow,Nat.cast_ofNat]
      unfold S
      field_simp

open Real

/-- Reciprocal mass in a single dyadic interval. The parameter r counts
the signs saved by the independent square classes. -/
theorem dyadic (hj : JointBound) {C B : ℝ} (hBT : BrunTitchmarsh C B)
    (hC : 0 < C) (hB : 1 < B) :
    ∃ d : ℕ, 2 ≤ d ∧ ∀ r j : ℕ, d^(r+1) ≤ j → ∀ (τ : ℕ → ℤ) (F : Finset ℕ),
      (∀ q ∈ F, Matches τ q ∧ 2^j ≤ q ∧ q < 2^(j+1)) →
      ∑ q ∈ F, (1 : ℝ) / q ≤ (2*C / log 2) / ((d : ℝ)^r * 2^r) := by
  obtain ⟨D,hD,h⟩ := controls hj
  let d := D + ⌈B⌉₊ + 4
  refine ⟨d,by unfold d; omega,?_⟩
  intro r j hjr τ F hF
  obtain ⟨M,T,hm,h2,hb,ht,hc,hdet⟩ := h r
  let m := 4 * ∏ p ∈ M.primeFactors, p
  have hm0 : 0 < m := Nat.mul_pos (by decide)
    (prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos)
  have hmle : m ≤ 2^(D^r+1) := by
    have ht' := Nat.le_of_dvd hm (Nat.prod_primeFactors_dvd M)
    unfold m
    rw [pow_succ]
    omega
  have h1 : D^r ≤ d^r := Nat.pow_le_pow_left (by unfold d; omega) _
  have h3 : 4*d^r + ⌈B⌉₊ ≤ j := by
    rw [pow_succ] at hjr
    have hh := Nat.one_le_pow r d (by unfold d; omega)
    have hh' : 4+⌈B⌉₊ ≤ d := by unfold d; omega
    nlinarith
  have hd0 := Nat.one_le_pow r d (by unfold d; omega)
  have hms : M^2 ≤ 2^j := by
    calc
      _ ≤ (2^(D^r))^2 := Nat.pow_le_pow_left (by omega) _
      _ ≤ 2^j := by rw [← pow_mul]; exact Nat.pow_le_pow_right (by decide) (by omega)
  let e := d^r + ⌈B⌉₊
  have hX : (2 : ℝ)^e ≤ ((2^(j+1) : ℕ) : ℝ) / (m : ℝ) := by
    rw [le_div_iff₀ (by exact_mod_cast hm0)]
    have hv : 2^e * m ≤ 2^(j+1) := by
      refine (Nat.mul_le_mul_left (2^e) hmle).trans ?_
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by unfold e; omega)
    exact_mod_cast hv
  have hBX : B ≤ ((2^(j+1) : ℕ) : ℝ) / (m : ℝ) := by
    refine le_trans (Nat.le_ceil B) (le_trans ?_ hX)
    exact_mod_cast (show ⌈B⌉₊ ≤ 2^e from le_trans (Nat.le_add_left _ _) Nat.lt_two_pow_self.le)
  have hl : 0 < log 2 := log_pos one_lt_two
  have hlower : (d:ℝ)^r * log 2 ≤ log (((2^(j+1) : ℕ) : ℝ) / (m : ℝ)) := by
    refine le_trans ?_ (log_le_log (by positivity) hX)
    rw [log_pow]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_add_right (d^r) ⌈B⌉₊) hl.le
  have hcard := patterns hBT hC.le hB hm h2 ht hdet hBX
    (τ := τ) (F := F) (fun q hq => ⟨(hF q hq).1,hms.trans (hF q hq).2.1,(hF q hq).2.2.le⟩)
  rw [hc] at hcard
  have hd : 0 < d := by unfold d; omega
  calc
    _ ≤ ∑ _q ∈ F, (1 : ℝ) / 2^j := by
      exact sum_le_sum fun q hq => one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast (hF q hq).2.1)
    _ = (F.card : ℝ) * (1 / 2^j) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ (C * ((2^(j+1) : ℕ) : ℝ) / (2^r * ((d:ℝ)^r * log 2))) * (1 / 2^j) :=
      mul_le_mul_of_nonneg_right (hcard.trans (div_le_div_of_nonneg_left (by positivity)
        (by positivity) (mul_le_mul_of_nonneg_left hlower (by positivity)))) (by positivity)
    _ = _ := by push_cast; rw [pow_succ]; field_simp

private theorem group_sum (f : ℕ → ℝ) (d : ℕ) (hd : 2 ≤ d) (K : ℝ) (hK : 0 ≤ K)
    (h1 : ∀ j, f j ≤ 1) (h0 : ∀ j, 0 ≤ f j)
    (h : ∀ r j : ℕ, d^(r+1) ≤ j → f j ≤ K / ((d:ℝ)^r * 2^r)) (N : ℕ) :
    ∑ j ∈ range N, f j ≤ d + 2 * K * (d:ℝ)^2 := by
  have hd0 : 0 < d := by omega
  have hu (r : ℕ) : ∑ j ∈ range (d^(r+1)), f j ≤
      d + K * (d:ℝ)^2 * (∑ i ∈ range r, (1/2 : ℝ)^i) := by
    induction r with
    | zero =>
      simpa using sum_le_sum (s := range d) (fun j _ => h1 j)
    | succ r ih =>
      have he : d^(r+1) ≤ d^(r+1+1) := Nat.pow_le_pow_right hd0 (by omega)
      rw [← Nat.add_sub_of_le he, sum_range_add, sum_range_succ (fun i => (1/2 : ℝ)^i),
        mul_add,← add_assoc]
      refine add_le_add ih ?_
      calc
        _ ≤ ∑ _j ∈ range (d^(r+1+1)-d^(r+1)), K / ((d:ℝ)^r * 2^r) :=
          sum_le_sum fun j _ => h r _ (Nat.le_add_right _ _)
        _ ≤ ((d^(r+1+1) : ℕ) : ℝ) * (K / ((d:ℝ)^r * 2^r)) := by
          rw [sum_const,nsmul_eq_mul,card_range]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le _ _) (by positivity)
        _ = _ := by rw [Nat.cast_pow, pow_succ, pow_succ,div_pow,one_pow]; field_simp
  have hn : N ≤ d^(N+1) := (Nat.lt_pow_self hd).le.trans (Nat.pow_le_pow_right hd0 (by omega))
  have hg : (∑ i ∈ range N, (1/2 : ℝ)^i) ≤ 2 := by
    have hgm := geom_sum_mul (1/2 : ℝ) N
    linarith [show (0 : ℝ) ≤ (1/2 : ℝ)^N by positivity]
  refine (sum_le_sum_of_subset_of_nonneg (range_mono hn) (fun j _ _ => h0 j)).trans
    ((hu N).trans ?_)
  linarith only [mul_le_mul_of_nonneg_left hg (by positivity : 0 ≤ K * (d:ℝ)^2)]

/-- The pattern can be chosen separately on each dyadic interval.
The bound is uniform over all these choices. -/
theorem bounded (hj : JointBound) (hb : ∃ C B : ℝ, 0 < C ∧ 1 < B ∧ BrunTitchmarsh C B) :
    ∃ K : ℝ, ∀ (τ : ℕ → ℕ → ℤ) (F : Finset ℕ),
      (∀ q ∈ F, Matches (τ (Nat.log 2 q)) q) → ∑ q ∈ F, (1 : ℝ) / q ≤ K := by
  obtain ⟨C,B,hC,hB,hBT⟩ := hb
  obtain ⟨d,hd,h⟩ := dyadic hj hBT hC hB
  have hl := log_pos (by norm_num : (1:ℝ) < 2)
  refine ⟨d + 2 * (2*C / log 2) * (d:ℝ)^2, ?_⟩
  intro τ F hF
  let G (j : ℕ) := F.filter fun q => Nat.log 2 q = j
  have hs (j q : ℕ) (hq : q ∈ G j) :
      Matches (τ j) q ∧ 2^j ≤ q ∧ q < 2^(j+1) := by
    obtain ⟨hf,he⟩ := mem_filter.mp hq
    subst j
    exact ⟨hF q hf, Nat.pow_log_le_self _ (hF q hf).1.ne_zero,
      Nat.lt_pow_succ_log_self (by decide) _⟩
  have hm : ∀ q ∈ F, Nat.log 2 q ∈ range (F.sup (Nat.log 2)+1) := fun q hq =>
    mem_range.mpr (Nat.lt_succ_of_le (le_sup (f := Nat.log 2) hq))
  rw [← sum_fiberwise_of_maps_to hm]
  apply group_sum (fun j => ∑ q ∈ G j, (1 : ℝ) / q) d hd _ (by positivity)
  · intro j
    have hc : (G j).card ≤ 2^j := by
      have hh := card_le_card (show G j ⊆ Ico (2^j) (2^(j+1)) from
        fun q hq => mem_Ico.mpr (hs j q hq).2)
      rw [Nat.card_Ico,pow_succ] at hh
      omega
    calc
      _ ≤ ∑ _q ∈ G j, (1 : ℝ) / 2^j :=
        sum_le_sum fun q hq => one_div_le_one_div_of_le (by positivity)
          (by exact_mod_cast (hs j q hq).2.1)
      _ ≤ 1 := by
        rw [sum_const,nsmul_eq_mul,mul_one_div,div_le_one (by positivity)]
        exact_mod_cast hc
  · intro j
    exact sum_nonneg fun _ _ => by positivity
  exact fun r j hr => h r j hr (τ j) (G j) (hs j)

theorem summable (hj : JointBound) (hb : ∃ C B : ℝ, 0 < C ∧ 1 < B ∧ BrunTitchmarsh C B)
    (τ : ℕ → ℕ → ℤ) :
    Summable (Set.indicator {q | Matches (τ (Nat.log 2 q)) q} (fun q : ℕ => (1 : ℝ) / q)) := by
  classical
  obtain ⟨K,hK⟩ := bounded hj hb
  apply summable_of_sum_le (c := K)
  · exact Set.indicator_nonneg (fun _ _ => by positivity)
  · intro u
    rw [sum_indicator_eq_sum_filter]
    exact hK τ _ fun q hq => (mem_filter.mp hq).2

end EuclidPatterns
