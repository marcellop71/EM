import EM.Population.QuadraticWindows

/-!
# A persistent bias at a fixed lag if a prime is missed

At lag h compare Aᵢ(h) Eᵢ₊ₕ with Eᵢ. A missed prime q forces frequent
agreement for at least one difference in every set of 3(q+1) offsets.
The lag is fixed before the observation horizon tends to infinity.
-/

open Finset Mullin MullinGroup QuadraticWindows
open Filter hiding seq
open scoped Classical

namespace WindowLags

/-- This congruence uses only the intervening multipliers and the two
Euclid numbers. No division at a hit is needed. -/
def agrees (q h i : ℕ) : Prop := value i h ≡ prod i + 1 [MOD q]

/-- Number of agreements up to, but excluding, the horizon N. -/
noncomputable def count (q h N : ℕ) := ((range N).filter (agrees q h)).card

variable {q : ℕ} [Fact q.Prime]

theorem agrees_iff (i h : ℕ) : agrees q h i ↔ Match q i (i+h) := by
  rw [agrees, Match, min_eq_left (Nat.le_add_right ..),max_eq_right (Nat.le_add_right ..),
    Nat.add_sub_cancel_left, ← ZMod.natCast_eq_natCast_iff, ← ZMod.natCast_eq_natCast_iff,
    ← ZMod.natCast_eq_zero_iff, value_spec, ← window_spec]
  push_cast
  let a := (window i h : ZMod q)
  let x := (prod i : ZMod q)
  have he : a * (x*a+1) - (x+1) = (a-1) * (x+x*a+1) := by ring
  change a * (x*a+1) = x+1 ↔ a = 1 ∨ x+x*a+1 = 0
  rw [← sub_eq_zero, he, mul_eq_zero, sub_eq_zero]

/-- Five off-diagonal matches per offset on average. -/
private theorem five (hm : q ∈ MissingPrimes) (S : Finset ℕ) (hs : S.card = 3*(q+1)) :
    5*S.card ≤ pairs q S := by
  have h := pairs_bound (q := q) S (fun _ _ ⟨i,_,he⟩ => hm.2 i he)
  have hc : 6*((q-1)/2+1) ≤ S.card := by have := hm.1.two_le; omega
  apply Nat.le_of_mul_le_mul_left _ (show 0 < (q-1)/2+1 by omega)
  rw [sq] at h
  have hh := (Nat.mul_le_mul_right S.card hc).trans h
  nlinarith only [hh]

private def shift (n : ℕ) : ℕ ↪ ℕ := ⟨fun i => n+i, fun _ _ he => Nat.add_left_cancel he⟩

private theorem pair_sum (q n : ℕ) (S : Finset ℕ) :
    pairs q (S.map (shift n)) =
      ∑ u ∈ S.offDiag, if Match q (n+u.1) (n+u.2) then 1 else 0 := by
  have hd : S.offDiag = (S ×ˢ S).filter (fun u => u.2 ≠ u.1) := by
    ext ⟨i,j⟩
    simp [and_assoc,ne_comm]
  rw [pairs,sum_map,hd,sum_filter,sum_product]
  apply sum_congr rfl
  intro i _
  rw [card_filter,sum_map]
  apply sum_congr rfl
  intro j _
  have hh (t : ℕ) : shift n t = n+t := rfl
  by_cases he : j = i <;> simp [hh,he]

def gap (u : ℕ × ℕ) := max u.1 u.2 - min u.1 u.2

private theorem match_shift (n : ℕ) (u : ℕ × ℕ) :
    Match q (n+u.1) (n+u.2) → agrees q (gap u) (n+min u.1 u.2) := by
  intro h
  rw [agrees_iff,gap,Nat.add_assoc,Nat.add_sub_of_le (min_le_max ..)]
  rcases le_total u.1 u.2 with he|he
  · rwa [min_eq_left he,max_eq_right he]
  rw [min_eq_right he,max_eq_left he,Match,min_comm,max_comm,add_comm (prod (n+u.2))]
  exact h

private theorem bound_one (u : ℕ × ℕ) (T N : ℕ) (h : T + u.1 ≤ N) :
    (∑ n ∈ range T, if Match q (n+u.1) (n+u.2) then 1 else 0) ≤ count q (gap u) N := by
  rw [← card_filter]
  apply card_le_card_of_injOn (fun i => i + min u.1 u.2)
  · intro i hi
    obtain ⟨hi,hm⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨mem_range.mpr (by have := mem_range.mp hi; dsimp; omega),match_shift _ _ hm⟩
  exact fun _ _ _ _ he => Nat.add_right_cancel he

private theorem lower (hm : q ∈ MissingPrimes) (S : Finset ℕ) (hs : S.card = 3*(q+1))
    (T N : ℕ) (h : T + S.sup id ≤ N) :
    T * (5*S.card) ≤ ∑ u ∈ S.offDiag, count q (gap u) N := by
  calc
    _ = ∑ _n ∈ range T, (5*S.card) := by simp
    _ ≤ ∑ n ∈ range T, pairs q (S.map (shift n)) := by
      apply sum_le_sum
      intro n _
      simpa only [card_map] using five hm (S.map (shift n)) (by rwa [card_map])
    _ = ∑ u ∈ S.offDiag, ∑ n ∈ range T, if Match q (n+u.1) (n+u.2) then 1 else 0 := by
      simp_rw [pair_sum]
      rw [sum_comm]
    _ ≤ _ := by
      apply sum_le_sum
      intro u hu
      exact bound_one u T N ((Nat.add_le_add_left (le_sup (f := id) (mem_offDiag.mp hu).1) T).trans h)

/-- The finite estimate works at every horizon at least the sample size
times the largest offset. -/
theorem finite_bias (hm : q ∈ MissingPrimes) (S : Finset ℕ) (hs : S.card = 3*(q+1))
    (N : ℕ) (h : S.card * S.sup id ≤ N) :
    ∃ u ∈ S.offDiag, 5*N ≤ S.card * count q (gap u) N := by
  have hs0 : 1 < S.card := by omega
  have hle : S.sup id ≤ N := (Nat.le_mul_of_pos_left _ (by omega : 0 < S.card)).trans h
  have hf := lower hm S hs (N-S.sup id) N (by omega)
  have hne : S.offDiag.Nonempty := by
    rw [← card_pos,offDiag_card]
    exact Nat.sub_pos_of_lt (by nlinarith)
  by_contra! hno
  have hu := sum_lt_sum_of_nonempty hne (fun u hu => hno u hu)
  rw [← mul_sum, sum_const, smul_eq_mul, offDiag_card] at hu
  have hc := (Nat.mul_le_mul_left S.card hf).trans_lt hu
  have hh : S.card * (N - S.sup id) = S.card * N - S.card * S.sup id := Nat.mul_sub _ _ _
  have hb : (S.card*S.card-S.card)*(5*N) ≤ S.card*((N-S.sup id)*(5*S.card)) := by
    rw [← mul_assoc S.card (N-S.sup id), hh,Nat.sub_mul,Nat.sub_mul]
    rw [show S.card * S.card * (5*N) = S.card * N * (5*S.card) by ring]
    exact Nat.sub_le_sub_left (by nlinarith [Nat.mul_le_mul_right (5*S.card) h]) _
  exact hc.not_ge hb

/-- The same lag has agreement frequency at least 5/(3(q+1)) along
an unbounded sequence of horizons. -/
def Heavy (q h : ℕ) : Prop :=
  ∃ᶠ N in atTop, 5*N ≤ 3*(q+1) * count q h N

theorem heavy_difference (hm : q ∈ MissingPrimes) (S : Finset ℕ) (hs : S.card = 3*(q+1)) :
    ∃ u ∈ S.offDiag, Heavy q (gap u) := by
  unfold Heavy
  rw [← frequently_exists_finset]
  apply Eventually.frequently
  filter_upwards [eventually_ge_atTop (S.card * S.sup id)] with N hN
  simpa only [hs] using finite_bias hm S hs N hN

/-- Fewer than 3(q+1) translates of the heavy lags cover a final interval.
The bound is on the number of translates, not the size of the offsets. -/
theorem heavy_cover (hm : q ∈ MissingPrimes) :
    ∃ S : Finset ℕ, S.card < 3*(q+1) ∧
      ∀ n > S.sup id, ∃ i ∈ S, Heavy q (n-i) := by
  by_contra! hno
  have build (k : ℕ) (hk : k ≤ 3*(q+1)) :
      ∃ S : Finset ℕ, S.card = k ∧ ∀ u ∈ S.offDiag, ¬ Heavy q (gap u) := by
    induction k with
    | zero => exact ⟨∅,rfl,by simp⟩
    | succ k ih =>
      obtain ⟨S,hs,hS⟩ := ih (by omega)
      obtain ⟨n,hn,hn'⟩ := hno S (by omega)
      have hlt : ∀ i ∈ S, i < n := fun i hi => (le_sup (f := id) hi).trans_lt hn
      have hne : n ∉ S := fun h => (hlt n h).false
      refine ⟨insert n S,by rw [card_insert_of_notMem hne, hs],?_⟩
      rintro ⟨a,b⟩ hu
      obtain ⟨ha,hb,hne'⟩ := mem_offDiag.mp hu
      change a ∈ insert n S at ha
      change b ∈ insert n S at hb
      rcases mem_insert.mp ha with ha|ha <;> rcases mem_insert.mp hb with hb|hb
      · exact False.elim (hne' (ha.trans hb.symm))
      · subst a
        simpa only [gap,max_eq_left (hlt _ hb).le,min_eq_right (hlt _ hb).le] using hn' _ hb
      · subst b
        simpa only [gap,max_eq_right (hlt _ ha).le,min_eq_left (hlt _ ha).le] using hn' _ ha
      · exact hS (a,b) (mem_offDiag.mpr ⟨ha,hb,hne'⟩)
  obtain ⟨S,hs,hS⟩ := build (3*(q+1)) le_rfl
  obtain ⟨u,hu,hh⟩ := heavy_difference hm S hs
  exact hS u hu hh

/-- Every interval of some fixed length contains a heavy positive lag. -/
theorem heavy_syndetic (hm : q ∈ MissingPrimes) :
    ∃ D : ℕ, ∀ a : ℕ, ∃ h ∈ Icc (a+1) (a+1+D), Heavy q h := by
  obtain ⟨S,_,hs⟩ := heavy_cover hm
  refine ⟨S.sup id,?_⟩
  intro a
  obtain ⟨i,hi,hh⟩ := hs (a+1+S.sup id) (by omega)
  have he : i ≤ S.sup id := le_sup (f := id) hi
  exact ⟨_,mem_Icc.mpr ⟨by omega, Nat.sub_le _ _⟩,hh⟩

/-- The small primes are excluded since the threshold does not exceed
the uniform return frequency for them. Horizons may depend on the lag. -/
def LightIntervals : Prop :=
  ∀ q : ℕ, q.Prime → 3 < q → ∀ D : ℕ, ∃ a : ℕ, ∀ h ∈ Icc (a+1) (a+1+D),
    ∀ᶠ N in atTop, 3*(q+1) * count q h N < 5*N

theorem mullin_of_lightIntervals (h : LightIntervals) : MullinConjecture := by
  intro q hq
  have hp := (isPrime_iff_natPrime _).mp hq
  let : Fact q.Prime := ⟨hp⟩
  rcases le_or_gt q 3 with hq'|hq'
  · have := hp.two_le
    rcases (show q = 2 ∨ q = 3 by omega) with rfl|rfl
    · exact ⟨0,seq_zero⟩
    · exact ⟨1,seq_one⟩
  by_contra! hmiss
  obtain ⟨D,hD⟩ := heavy_syndetic (q := q) ⟨hp,hmiss⟩
  obtain ⟨a,ha⟩ := h q hp hq' D
  obtain ⟨d,hd,hh⟩ := hD a
  obtain ⟨_,hle,hlt⟩ := (Frequently.and_eventually hh (ha d hd)).exists
  exact hle.not_gt hlt

end WindowLags
