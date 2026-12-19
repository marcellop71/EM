import EM.Population.JointRadical

/-!
# Independent square classes among the Euclid numbers

Every sufficiently long block contributes a large squarefree part,
uniformly in its starting point. The proof splits according to growth
of the accumulator. When growth is fast, use the least divisor and
the residue 3 modulo 4. In the slow case use the joint radical bound.
-/

open Finset Mullin EuclidRadical Real

namespace EuclidSquareClasses

/-- Decompose Eᵢ as a square times a squarefree integer. -/
noncomputable def kernel (i : ℕ) :=
  Classical.choose (Nat.sq_mul_squarefree_of_pos (Nat.succ_pos (prod i)))

theorem kernel_spec (i : ℕ) :
    ∃ b : ℕ, 0 < kernel i ∧ 0 < b ∧ b^2 * kernel i = prod i+1 ∧ Squarefree (kernel i) :=
  Classical.choose_spec (Nat.sq_mul_squarefree_of_pos (Nat.succ_pos (prod i)))

theorem kernel_pos (i : ℕ) : 0 < kernel i := by
  obtain ⟨_,h,_⟩ := kernel_spec i
  exact h

theorem kernel_dvd (i : ℕ) : kernel i ∣ prod i+1 := by
  obtain ⟨b,_,_,he,_⟩ := kernel_spec i
  rw [← he]
  exact dvd_mul_left _ _

/-- The selected prime need not divide the squarefree part.
Minimality still gives the size comparison. -/
theorem seq_le_kernel (i : ℕ) : seq (i+1) ≤ kernel i := by
  have hn : kernel i ≠ 1 := by
    intro he
    obtain ⟨b,_,_,hb,_⟩ := kernel_spec i
    have hh := EuclidClasses.euclid_mod_four i
    rw [← hb, he, mul_one, Nat.pow_mod] at hh
    have := Nat.mod_lt b (by decide : 0 < 4)
    interval_cases b % 4 <;> norm_num at hh
  rw [seq_succ]
  exact Euclid.minFac_min' _ _ (by have := prod_ge_two i; omega)
    (by have := kernel_pos i; omega) (kernel_dvd i)

/-- The simple part outside any prescribed M divides the kernel. -/
theorem simple_dvd_kernel (M i : ℕ) : simple M (prod i+1) ∣ kernel i := by
  obtain ⟨b,_,_,he,hs⟩ := kernel_spec i
  unfold simple
  apply dvd_trans _ (Nat.prod_primeFactors_of_squarefree hs).dvd
  apply prod_dvd_prod_of_subset
  intro p hp
  obtain ⟨h,_,h2⟩ := mem_filter.mp hp
  obtain ⟨hpp,hd,_⟩ := Nat.mem_primeFactors.mp h
  refine Nat.mem_primeFactors.mpr ⟨hpp,?_,(kernel_pos _).ne'⟩
  rw [← he] at hd h2
  exact (hpp.dvd_mul.mp hd).resolve_left fun h =>
    h2 (dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd (hpp.dvd_of_dvd_pow h) _) _)

theorem odd_of_dvd {p i : ℕ} (hp : p.Prime) (hd : p ∣ kernel i) :
    Odd ((prod i+1).factorization p) := by
  obtain ⟨b,hk,hb,he,hs⟩ := kernel_spec i
  rw [← he, Nat.factorization_mul (by positivity) hk.ne', Nat.factorization_pow,
    Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
    Nat.factorization_eq_one_of_squarefree hs hp hd]
  exact ⟨_, rfl⟩

private theorem slow_of_small (n L t : ℕ)
    (h : ∀ i ∈ Ico n (n+t), kernel i ^ L ≤ prod n) :
    prod (n+t)^L ≤ prod n^L * prod n^t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [← Nat.add_assoc, prod_succ, mul_pow, pow_succ (prod n) t, ← mul_assoc]
    exact Nat.mul_le_mul (ih (fun i hi => h i (by simp only [mem_Ico] at *; omega)))
      ((Nat.pow_le_pow_left (seq_le_kernel _) _).trans (h _ (by simp)))

/-- In every block of L steps, one squarefree part exceeds the L-th
root of the starting product. L is absolute and need not be effective. -/
theorem large_kernel (hj : JointBound) :
    ∃ L : ℕ, 2 ≤ L ∧ ∀ n : ℕ, ∃ i ∈ Ico n (n+L), prod n < kernel i ^ L := by
  obtain ⟨t,ht,h⟩ := growth_or_simple hj 2 (1/2) (by norm_num)
  refine ⟨t+1,by omega,fun n => ?_⟩
  rcases h n 1 one_pos (Nat.one_le_pow _ _ (prod_pos' n)) with hg | ⟨i,hi,hl⟩
  · by_contra! hsmall
    have hh := slow_of_small n (t+1) (t+1) hsmall
    rw [← sq, ← pow_mul, mul_comm (t+1), pow_mul] at hh
    exact (Nat.pow_lt_pow_left (hg.trans_le (prod_strictMono.monotone (by omega)))
      (by omega : t+1 ≠ 0)).not_ge hh
  · refine ⟨i,mem_Ico.mpr (by rw [mem_Ico] at hi; omega),?_⟩
    have hs := Nat.le_of_dvd (kernel_pos i) (simple_dvd_kernel (1 * prod (n+t)) i)
    have hlog := log_le_log (by exact_mod_cast simple_pos (1 * prod (n+t)) (prod i+1))
      (Nat.cast_le.mpr hs)
    have hu : prod i < kernel i ^ 2 := by
      have hp := prod_pos' i
      have hk := kernel_pos i
      have hlt : log (prod i) < log (((kernel i)^2 : ℕ) : ℝ) := by
        rw [Nat.cast_pow,log_pow,Nat.cast_ofNat]
        linarith
      exact_mod_cast (log_lt_log_iff (by positivity) (by positivity)).mp hlt
    exact ((prod_strictMono.monotone (mem_Ico.mp hi).1).trans_lt hu).trans_le
      (Nat.pow_le_pow_right (kernel_pos i) (by omega))

/-- A new prime of odd multiplicity relative to M. -/
def Fresh (M i : ℕ) : Prop := ∃ p : ℕ, p.Prime ∧ p ∣ kernel i ∧ ¬ p ∣ M

theorem fresh_of_lt {M i : ℕ} (hm : 0 < M) (hlt : M < kernel i) : Fresh M i := by
  by_contra! h
  obtain ⟨_,_,_,_,hs⟩ := kernel_spec i
  have hd : kernel i ∣ M := by
    rw [← Nat.prod_primeFactors_of_squarefree hs]
    apply dvd_trans _ (Nat.prod_primeFactors_dvd M)
    apply prod_dvd_prod_of_subset
    intro p hp
    obtain ⟨hpp,hpd,_⟩ := Nat.mem_primeFactors.mp hp
    exact Nat.mem_primeFactors.mpr ⟨hpp,by_contra fun hn => h ⟨p,hpp,hpd,hn⟩,hm.ne'⟩
  exact hlt.not_ge (Nat.le_of_dvd hm hd)

private theorem fresh_of_simple {M N i : ℕ}
    (hs : (1-(1/2 : ℝ)) * log (prod i) < log (simple (M*N) (prod i+1))) : Fresh M i := by
  have hpos : 0 < log (simple (M*N) (prod i+1)) :=
    lt_of_le_of_lt (mul_nonneg (by norm_num) (log_natCast_nonneg _)) hs
  have hn : ((prod i+1).primeFactors.filter (fun p => ¬ p ∣ M*N ∧ ¬ p^2 ∣ prod i+1)).Nonempty := by
    by_contra hh
    rw [not_nonempty_iff_eq_empty] at hh
    simp [simple,hh] at hpos
  obtain ⟨p,hp⟩ := hn
  obtain ⟨h,hM,_⟩ := mem_filter.mp hp
  have hd : p ∣ simple (M*N) (prod i+1) := dvd_prod_of_mem id hp
  exact ⟨p,(Nat.mem_primeFactors.mp h).1, hd.trans (simple_dvd_kernel _ _),
    fun he => hM (dvd_mul_of_dvd_left he _)⟩

/-- Uniform in the starting time and the exclusion set. No restriction
on whether the prime selected at i occurs to odd multiplicity. -/
theorem escape (hj : JointBound) (A : ℕ) :
    ∃ B : ℕ, ∀ n M : ℕ, 0 < M → M ≤ prod n ^ A →
      ∃ i ∈ Ico n (n+B), Fresh M i := by
  obtain ⟨L,hL,hl⟩ := large_kernel hj
  obtain ⟨t,_,ht⟩ := growth_or_simple hj (A*L) (1/2) (by norm_num)
  refine ⟨t+L, fun n M hM hm => ?_⟩
  have hu : M^L ≤ prod n^(A*L) := by rw [pow_mul]; exact Nat.pow_le_pow_left hm _
  rcases ht n M hM ((Nat.le_self_pow (by omega : L ≠ 0) _).trans hu) with hg|⟨i,hi,hs⟩
  · obtain ⟨i,hi,hh⟩ := hl (n+t)
    have hlt : M < kernel i :=
      (Nat.pow_lt_pow_iff_left (by omega : L ≠ 0)).mp ((hu.trans_lt hg).trans hh)
    exact ⟨i,mem_Ico.mpr (by rw [mem_Ico] at hi; omega),fresh_of_lt hM hlt⟩
  exact ⟨i,mem_Ico.mpr (by rw [mem_Ico] at hi; omega),fresh_of_simple hs⟩

/-- No nonempty subproduct of the Euclid numbers is a square. -/
def Independent (S : Finset ℕ) : Prop :=
  ∀ T ⊆ S, T.Nonempty → ¬ IsSquare (∏ i ∈ T, (prod i+1))

theorem extend {S : Finset ℕ} (hS : Independent S) {i : ℕ}
    (hi : Fresh (∏ j ∈ S, (prod j+1)) i) : i ∉ S ∧ Independent (insert i S) := by
  obtain ⟨p,hp,hd,hn⟩ := hi
  refine ⟨fun h => hn ((hd.trans (kernel_dvd i)).trans
    (dvd_prod_of_mem (fun j => prod j+1) h)), ?_⟩
  intro T ht hne
  by_cases hit : i ∈ T
  · have hs : T.erase i ⊆ S := by
      intro j hj
      exact (mem_insert.mp (ht (mem_of_mem_erase hj))).resolve_left (ne_of_mem_erase hj)
    have hz : ¬ p ∣ ∏ j ∈ T.erase i, (prod j+1) :=
      fun h => hn (h.trans (prod_dvd_prod_of_subset _ _ _ hs))
    have ho : Odd ((∏ j ∈ T, (prod j+1)).factorization p) := by
      rw [← mul_prod_erase T _ hit, Nat.factorization_mul (Nat.succ_ne_zero _)
        (Finset.prod_pos fun _ _ => Nat.succ_pos _).ne', Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd hz,add_zero]
      exact odd_of_dvd hp hd
    rintro ⟨s,he⟩
    have hpos : 0 < ∏ j ∈ T, (prod j+1) := Finset.prod_pos fun _ _ => Nat.succ_pos _
    have hs0 : s ≠ 0 := by intro h; rw [he,h] at hpos; omega
    rw [he,Nat.factorization_mul hs0 hs0,Finsupp.add_apply] at ho
    exact Nat.not_even_iff_odd.mpr ho ⟨_,rfl⟩
  apply hS T _ hne
  intro j hj
  exact (mem_insert.mp (ht hj)).resolve_left (fun h => hit (h ▸ hj))

/-- Every block of one fixed length contains r independent Euclid
numbers. The length may depend on r, but not on the starting time. -/
theorem every_block (hj : JointBound) (r : ℕ) :
    ∃ L : ℕ, ∀ n : ℕ, ∃ S : Finset ℕ, S ⊆ Ico n (n+L) ∧ S.card = r ∧ Independent S := by
  induction r with
  | zero =>
    exact ⟨0,fun _ => ⟨∅,empty_subset _,card_empty,fun T ht hn =>
      (hn.ne_empty (subset_empty.mp ht)).elim⟩⟩
  | succ r ih =>
    obtain ⟨L,hL⟩ := ih
    obtain ⟨B,hB⟩ := escape hj r
    refine ⟨L+B,fun n => ?_⟩
    obtain ⟨S,hS,hc,hi⟩ := hL n
    have hm : (∏ j ∈ S, (prod j+1)) ≤ prod (n+L)^r := by
      have hh : ∀ j ∈ S, prod j+1 ≤ prod (n+L) :=
        fun j hj => prod_strictMono (mem_Ico.mp (hS hj)).2
      simpa only [prod_const,hc] using Finset.prod_le_prod hh
    obtain ⟨i,hit,hf⟩ := hB (n+L) _ (Finset.prod_pos fun _ _ => Nat.succ_pos _) hm
    obtain ⟨hne,hnew⟩ := extend hi hf
    refine ⟨insert i S,insert_subset ?_ ?_,by rw [card_insert_of_notMem hne,hc],hnew⟩
    · rw [mem_Ico] at hit ⊢
      omega
    · exact hS.trans (Ico_subset_Ico le_rfl (by omega))

private theorem euclid_growth (n t : ℕ) : prod (n+t)+1 ≤ (prod n+1)^(2^t) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hseq := (seq_le_kernel (n+t)).trans
      (Nat.le_of_dvd (Nat.succ_pos _) (kernel_dvd (n+t)))
    rw [← Nat.add_assoc,prod_succ,pow_succ, pow_mul]
    exact le_trans (by nlinarith [Nat.mul_le_mul_left (prod (n+t)) hseq,prod_ge_two (n+t)] :
      prod (n+t)*seq (n+t+1)+1 ≤ (prod (n+t)+1)^2) (Nat.pow_le_pow_left ih _)

/-- Cross height M^L for the first time, then take a large kernel.
This controls the cost of each new independent square class. -/
theorem cheap_escape (hj : JointBound) :
    ∃ D : ℕ, 1 ≤ D ∧ ∀ M : ℕ, 2 ≤ M → ∃ i, Fresh M i ∧ prod i+1 ≤ M^D := by
  obtain ⟨L,hL,hl⟩ := large_kernel hj
  have hLp : 0 < L := by omega
  refine ⟨L*2*2^L, Nat.mul_pos (Nat.mul_pos hLp (by decide)) (by positivity), ?_⟩
  intro M hM
  have hex : ∃ n, M^L ≤ prod n := ⟨M^L,prod_strictMono.id_le _⟩
  let n := Nat.find hex
  have hn : M^L ≤ prod n := Nat.find_spec hex
  have hu : prod n+1 ≤ (M^L)^2 := by
    have hmin : ∀ j < n, prod j < M^L := fun _ h => lt_of_not_ge (Nat.find_min hex h)
    cases he : n with
    | zero =>
      have : 2 ≤ M^L := hM.trans (Nat.le_self_pow (by omega) _)
      rw [prod_zero]
      nlinarith
    | succ j =>
      rw [he] at hmin
      have hh := hmin j (Nat.lt_succ_self _)
      have h := euclid_growth j 1
      rw [pow_one] at h
      exact h.trans (Nat.pow_le_pow_left hh _)
  obtain ⟨i,hi,hk⟩ := hl n
  have hh : M < kernel i := (Nat.pow_lt_pow_iff_left (by omega : L ≠ 0)).mp (hn.trans_lt hk)
  refine ⟨i,fresh_of_lt (by omega) hh,?_⟩
  rw [pow_mul,pow_mul]
  exact (Nat.succ_le_succ (prod_strictMono.monotone (mem_Ico.mp hi).2.le)).trans
    ((euclid_growth n L).trans (Nat.pow_le_pow_left hu _))

/-- An independent family at bounded total height. In particular, the
number of available classes grows at least as log log of the budget. -/
theorem height_rank (hj : JointBound) :
    ∃ D : ℕ, 2 ≤ D ∧ ∀ r : ℕ, ∃ S : Finset ℕ, S.card = r ∧ Independent S ∧
      2 * (∏ i ∈ S, (prod i+1)) ≤ 2 ^ (D ^ r) := by
  obtain ⟨d,hd,h⟩ := cheap_escape hj
  refine ⟨d+1,by omega,?_⟩
  intro r
  induction r with
  | zero => exact ⟨∅,card_empty,fun T ht hn => (hn.ne_empty (subset_empty.mp ht)).elim,by simp⟩
  | succ r ih =>
    obtain ⟨S,hc,hi,hh⟩ := ih
    let M := ∏ j ∈ S, (prod j+1)
    have hp : 0 < M := Finset.prod_pos fun _ _ => Nat.succ_pos _
    obtain ⟨i,⟨p,hp',hd',hn⟩,hu⟩ := h (2*M) (by omega)
    obtain ⟨hne,hnew⟩ := extend hi ⟨p,hp',hd',fun hv => hn (dvd_mul_of_dvd_right hv _)⟩
    refine ⟨insert i S,by rw [card_insert_of_notMem hne,hc],hnew,?_⟩
    rw [prod_insert hne,pow_succ (d+1) r,pow_mul]
    calc
      _ = (2*M) * (prod i+1) := by unfold M; ring
      _ ≤ (2*M) * (2*M)^d := Nat.mul_le_mul_left _ hu
      _ = (2*M)^(d+1) := (pow_succ' _ _).symm
      _ ≤ _ := Nat.pow_le_pow_left hh _

end EuclidSquareClasses
