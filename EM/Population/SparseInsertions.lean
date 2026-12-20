import EM.Population.RecordSteering
import EM.Population.SeedHead

/-!
# How sparse can exceptions to the greedy rule be?

One inserted prime followed by a prescribed number of ordinary greedy steps
can take the least missing prime other than q and keep q out of every
subsequent candidate. Iterating gives a test for arguments that ignore rare steps.
An inserted prime exceeds the whole candidate and cannot be a factor of it.

The last section bounds how long two actual divisors can share a greedy
continuation. See docs/analysis/breakthrough_2026-12-20.md.
-/

open RecordSteering SeedHead
open scoped Classical

namespace SparseInsertions

noncomputable section

variable {P q r y d k : ℕ}

/-- The first unselected prime other than q. -/
def target (P q : ℕ) := head (P*q) 0

private theorem target_spec (hp : 1 ≤ P) (hq : q.Prime) :
    (target P q).Prime ∧ ¬ target P q ∣ P ∧ target P q ≠ q := by
  obtain ⟨hr,hn⟩ := head_missing (Nat.mul_pos hp hq.pos) 0
  exact ⟨hr,fun h => hn (dvd_mul_of_dvd_left h _),fun h => hn (dvd_mul_of_dvd_right (dvd_of_eq h) P)⟩

theorem target_le (hq : q.Prime) (hr : r.Prime) (hrq : r ≠ q) (hn : ¬ r ∣ P) :
    target P q ≤ r := by
  unfold target
  exact head_le ⟨hr,fun hd => (hr.dvd_mul.mp (show r ∣ P*q from hd)).elim hn
    (fun h => hrq ((Nat.prime_dvd_prime_iff_eq hr hq).mp h))⟩

/-- After multiplying by d, the first k choices are ordinary greedy
choices, and another record is available. -/
private structure Plan (P q d k y : ℕ) : Prop where
  prime : d.Prime
  large : y < d
  fixed : ∀ l : ℕ, l.Prime → l ∣ P → d ≡ 1 [MOD l]
  ready : Ready (P*d) k y
  first : genSeq (P*d) 0 = target P q
  clear : ¬ q ∣ P*d+1
  later : ∀ i, 0 < i → i < k → q < genSeq (P*d) i

private theorem start (hp : 1 ≤ P) (he : 2 ∣ P) (hq : q.Prime) (h5 : 5 ≤ q)
    (hy : P+1 ≤ y) (hyq : q ≤ y) (hyr : target P q ≤ y) :
    ∃ d, Plan P q d 1 y := by
  let r := target P q
  obtain ⟨hr,hn,hrq⟩ := target_spec hp hq
  let : Fact r.Prime := ⟨hr⟩
  have hx : (P : ZMod r) ≠ 0 := mt (ZMod.natCast_eq_zero_iff P r).mp hn
  have choose_one (l : ℕ) (hl : l.Prime) (hne : l ≠ r) :
      ∃ u : ℕ, ¬ l ∣ u ∧ (l ∣ P → u = 1) ∧ ¬ l ∣ P*u+1 ∧ ¬ l ∣ P*u*r+1 := by
    by_cases h : l ∣ P
    · exact ⟨1,hl.not_dvd_one,fun _ => rfl,
        fun hd => hl.not_dvd_one ((Nat.dvd_add_right (dvd_mul_of_dvd_left h 1)).mp hd),
        fun hd => hl.not_dvd_one ((Nat.dvd_add_right
          (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h 1) r)).mp hd)⟩
    have hl3 : 3 < l := by
      by_contra! hsmall
      have hlt : r < l := lt_of_le_of_ne (target_le hq hl (by omega) h) (Ne.symm hne)
      have hr2 : 2 ≤ r := hr.two_le
      exact hn ((show r = 2 by omega).symm ▸ he : r ∣ P)
    let : Fact l.Prime := ⟨hl⟩
    obtain ⟨u,hu,ha,hb⟩ := spare l hl3 P (P*r)
    refine ⟨u,hu,fun hd => (h hd).elim,?_,?_⟩
    · rw [← ZMod.natCast_eq_zero_iff, mul_comm P u]
      push_cast
      exact mt eq_neg_iff_add_eq_zero.mpr ha
    rw [← ZMod.natCast_eq_zero_iff, mul_comm P u,mul_assoc]
    push_cast
    exact mt eq_neg_iff_add_eq_zero.mpr hb
  choose g hg using choose_one
  let f (l : ℕ) := if hl : l.Prime then
    if h : l ≠ r then g l hl h else (-(P : ZMod r)⁻¹).val else 1
  have hf (l : ℕ) (hl : l.Prime) (_ : l ≤ y) : ¬ l ∣ f l := by
    by_cases h : l ≠ r
    · simpa [f,hl,h] using (hg l hl h).1
    obtain rfl : l = r := not_ne_iff.mp h
    rw [← ZMod.natCast_eq_zero_iff]
    simp [f,hl,hx]
  obtain ⟨d,hd,hdy,ha⟩ := prime_crt y f hf
  have hdv : r ∣ P*d+1 := by
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    rw [(ZMod.natCast_eq_natCast_iff _ _ _).mpr (ha r hr hyr)]
    simp [f,show r.Prime from hr,hx]
  have no (l : ℕ) (hl : l.Prime) (hly : l ≤ y) (h : l ≠ r) :
      ¬ l ∣ P*d+1 ∧ ¬ l ∣ P*d*r+1 := by
    have hh : d ≡ g l hl h [MOD l] := by simpa [f,hl,h] using ha l hl hly
    rw [((hh.mul_left P).add_right 1).dvd_iff (dvd_refl _),
      (((hh.mul_left P).mul_right r).add_right 1).dvd_iff (dvd_refl _)]
    exact (hg l hl h).2.2
  have hpos : 1 ≤ P*d := Nat.mul_pos hp hd.pos
  have hfirst : genSeq (P*d) 0 = r := by
    have hle : genSeq (P*d) 0 ≤ r := Nat.minFac_le_of_dvd hr.two_le hdv
    by_contra h
    exact (no _ (genSeq_prime hpos 0) (hle.trans hyr) h).1 (Nat.minFac_dvd _)
  refine ⟨d,hd,hdy,?_,⟨hpos,?_,?_⟩,hfirst,(no q hq hyq (Ne.symm hrq)).1,by omega⟩
  · intro l hl h
    have hne : l ≠ r := fun e => hn (dvd_trans (dvd_of_eq e.symm) h)
    simpa [f,hl,hne,(hg l hl hne).2.1 h] using ha l hl ((Nat.le_of_dvd hp h).trans (by omega))
  · intro i hi
    obtain rfl : i = 0 := by omega
    exact hfirst.le.trans hyr
  by_contra! h
  have hdiv : genSeq (P*d) 1 ∣ P*d*r+1 := by
    rw [← hfirst]
    exact genSeq_dvd_genProd_succ _ 1
  by_cases hne : genSeq (P*d) 1 ≠ r
  · exact (no _ (genSeq_prime hpos 1) h hne).2 hdiv
  rw [not_ne_iff.mp hne] at hdiv
  exact hr.not_dvd_one ((Nat.dvd_add_right (dvd_mul_left r _)).mp hdiv)

private theorem Plan.free (h : Plan P q d k y) (hq : q.Prime) (hqy : q ≤ y)
    (hp : 1 ≤ P) (hn : ¬ q ∣ P) (i : ℕ) (hi : i ≤ k) :
    ¬ q ∣ genProd (P*d) i := by
  rw [prime_dvd_genProd_iff h.ready.pos hq]
  rintro (hd|⟨j,hj,hj'⟩)
  · exact (hq.dvd_mul.mp hd).elim hn (fun hh => (hqy.trans_lt h.large).ne
      ((Nat.prime_dvd_prime_iff_eq hq h.prime).mp hh))
  cases j with
  | zero => exact (target_spec hp hq).2.2 (h.first.symm.trans hj')
  | succ j => exact (h.later _ (by omega) (by omega)).ne' hj'

private theorem Plan.extend (h : Plan P q d k y) (hq : q.Prime) (hyq : q ≤ y)
    (h5 : 5 ≤ q) (hk : 0 < k) (hp : 1 ≤ P) (hy : P+1 ≤ y) (hn : ¬ q ∣ P) :
    ∃ s z, y < z ∧ Plan P q s (k+1) z := by
  let : Fact q.Prime := ⟨hq⟩
  have hx : (genProd (P*d) k : ZMod q) ≠ 0 :=
    mt (ZMod.natCast_eq_zero_iff _ _).mp (h.free hq hyq hp hn k le_rfl)
  have hu (l : ℕ) (hl : l.Prime) (hly : l ≤ y) : ¬ l ∣ d :=
    fun ht => (hly.trans_lt h.large).ne ((Nat.prime_dvd_prime_iff_eq hl h.prime).mp ht)
  obtain ⟨s,hsp,hbig,hds,ha,hs,hz,hx',hno⟩ :=
    move_base h.ready hyq (by omega) hp (by omega) rfl hu hx hx
  let z := genSeq (P*s) k
  have hpos : 1 ≤ P*s := Nat.mul_pos hp hsp.pos
  have hnew : Ready (P*s) (k+1) z := by
    refine ⟨hpos,?_,?_⟩
    · intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi|rfl
      · rw [hs i hi]; exact (h.ready.past i hi).trans hz.le
      exact le_rfl
    by_contra! hle
    have hne : genSeq (P*s) (k+1) ≠ q := by
      intro he
      have hd : q ∣ genProd (P*s) (k+1) + 1 := he ▸ Nat.minFac_dvd _
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_one, hx',
        ← Nat.cast_one (R := ZMod q), ← Nat.cast_add, ZMod.natCast_eq_zero_iff] at hd
      exact (not_le_of_gt h.ready.next_gt)
        ((Nat.minFac_le_of_dvd hq.two_le hd).trans hyq)
    exact hno _ (genSeq_prime hpos _) hle hne (Nat.minFac_dvd _)
  refine ⟨s,z,hz,hsp,hbig,?_,hnew,(hs 0 hk).trans h.first,?_,?_⟩
  · intro l hl hd
    exact (hds l hl ((Nat.le_of_dvd hp hd).trans (by omega))).symm.trans (h.fixed _ hl hd)
  · exact fun hd => h.clear ((((ha q hq hyq).add_right 1).dvd_iff (dvd_refl _)).mpr hd)
  intro i hi hi'
  rcases Nat.lt_succ_iff_lt_or_eq.mp hi' with hi'|rfl
  · rw [hs _ hi']; exact h.later i hi hi'
  exact hyq.trans_lt hz

/-- One exceptional prime, then precisely k ordinary least-factor steps.
The final candidate is also coprime to q. -/
structure Block (P q s k : ℕ) : Prop where
  prime : s.Prime
  overshoot : P+1 < s
  congruent : s ≡ 1 [MOD P]
  first : genSeq (P*s) 0 = target P q
  below : ∀ i < k, genSeq (P*s) i < s
  safe : ∀ i ≤ k, (¬ q ∣ genProd (P*s) i) ∧ ¬ q ∣ (genProd (P*s) i + 1)

private theorem Plan.block (h : Plan P q d k y) (hq : q.Prime) (hyq : q ≤ y)
    (hp : 1 ≤ P) (hy : P+1 ≤ y) (hn : ¬ q ∣ P) (hs : Squarefree P) :
    Block P q d k := by
  refine ⟨h.prime,hy.trans_lt h.large,?_,h.first,
    fun i hi => (h.ready.past i hi).trans_lt h.large,?_⟩
  · apply Nat.ModEq.symm
    rw [Nat.modEq_iff_dvd' h.prime.one_le,← Nat.prod_primeFactors_of_squarefree hs]
    have hd : d-1 ≠ 0 := by have := h.prime.two_le; omega
    apply (Nat.prod_primeFactors_dvd_iff hd).mpr
    intro l hl
    refine (Nat.mem_primeFactors_of_ne_zero hd).mpr ⟨Nat.prime_of_mem_primeFactors hl,?_⟩
    exact (Nat.modEq_iff_dvd' h.prime.one_le).mp
      (h.fixed _ (Nat.prime_of_mem_primeFactors hl) (Nat.dvd_of_mem_primeFactors hl)).symm
  intro i hi
  refine ⟨h.free hq hyq hp hn i hi,?_⟩
  by_cases hi0 : i = 0
  · subst i; exact h.clear
  intro hd
  have hu : genSeq (P*d) i ≤ q := Nat.minFac_le_of_dvd hq.two_le hd
  rcases hi.eq_or_lt with rfl|hlt
  · exact (not_le_of_gt h.ready.next_gt) (hu.trans hyq)
  exact (not_le_of_gt (h.later _ (by omega) hlt)) hu

/-- The number of ordinary steps can be specified after fixing P. -/
theorem insert_prime (hs : Squarefree P) (he : 2 ∣ P) (hq : q.Prime) (h5 : 5 ≤ q)
    (hn : ¬ q ∣ P) (L : ℕ) : ∃ s, Block P q s (L+1) := by
  have hp := Nat.pos_of_ne_zero hs.ne_zero
  have aux (n : ℕ) : ∃ d y, P+1 ≤ y ∧ q ≤ y ∧ Plan P q d (n+1) y := by
    induction n with
    | zero =>
      let y := P+1+q+target P q
      obtain ⟨d,h⟩ := start hp he hq h5 (y := y) (by unfold y; omega)
        (by unfold y; omega) (by unfold y; omega)
      exact ⟨d,y,by unfold y; omega,by unfold y; omega,h⟩
    | succ n ih =>
      obtain ⟨d,y,hy,hyq,h⟩ := ih
      obtain ⟨s,z,hz,h'⟩ := h.extend hq hyq h5 (by omega) hp hy hn
      exact ⟨s,z,hy.trans hz.le,hyq.trans hz.le,h'⟩
  obtain ⟨d,y,hy,hyq,h⟩ := aux L
  exact ⟨d,h.block hq hyq hp hy hn hs⟩

variable {s : ℕ}

theorem Block.dvd (h : Block P q s (k+1)) :
    target P q ∣ genProd (P*s) (k+1) := by
  rw [← h.first]
  simpa [Nat.add_comm] using genSeq_dvd_genProd_later (P*s) 0 k

private structure State (q : ℕ) where
  value : ℕ
  sq : Squarefree value
  even : 2 ∣ value
  miss : ¬ q ∣ value

private theorem next (hq : q.Prime) (h5 : 5 ≤ q) (X : State q) (L : ℕ) :
    ∃ (s : ℕ) (Y : State q), Block X.value q s (L+1) ∧
      Y.value = genProd (X.value*s) (L+1) := by
  obtain ⟨s,h⟩ := insert_prime X.sq X.even hq h5 X.miss L
  have hc : Nat.Coprime X.value s := by
    apply Nat.Coprime.symm
    apply h.prime.coprime_iff_not_dvd.mpr
    intro hd
    exact (not_le_of_gt h.overshoot)
      ((Nat.le_of_dvd (Nat.pos_of_ne_zero X.sq.ne_zero) hd).trans (Nat.le_succ _))
  have hs := Nat.squarefree_mul_iff.mpr ⟨hc,X.sq,h.prime.squarefree⟩
  exact ⟨s,⟨_,genProd_squarefree hs (L+1),
    (dvd_mul_of_dvd_left X.even s).trans (start_dvd_genProd _ _),(h.safe _ le_rfl).1⟩,h,rfl⟩

/-- At stage n, insert s(n) and then make L(n)+1 exact greedy choices.
The accumulator at the start of this block is A(n). -/
structure Schedule (P q : ℕ) (L A s : ℕ → ℕ) : Prop where
  start : A 0 = P
  sq : ∀ n, Squarefree (A n)
  miss : ∀ n, ¬ q ∣ A n
  blocks : ∀ n, Block (A n) q (s n) (L n+1)
  update : ∀ n, A (n+1) = genProd (A n*s n) (L n+1)

variable {L A S : ℕ → ℕ}

theorem Schedule.chain (h : Schedule P q L A S) (n : ℕ) : A n ∣ A (n+1) := by
  rw [h.update]
  exact (dvd_mul_right _ _).trans (start_dvd_genProd _ _)

/-- The least remaining prime other than q increases strictly at every block. -/
theorem Schedule.grows (h : Schedule P q L A S) (hq : q.Prime) :
    StrictMono (fun n => target (A n) q) := by
  apply strictMono_nat_of_lt_succ
  intro n
  obtain ⟨hr,hn,hne⟩ := target_spec (Nat.pos_of_ne_zero (h.sq (n+1)).ne_zero) hq
  refine lt_of_le_of_ne (target_le hq hr hne (fun hd => hn (hd.trans (h.chain n)))) ?_
  intro he
  apply hn
  change target (A n) q = target (A (n+1)) q at he
  rw [← he,h.update n]
  exact (h.blocks n).dvd

/-- Every prime other than q appears by a specified block. -/
theorem Schedule.cover (h : Schedule P q L A S) (hq : q.Prime) (hr : r.Prime) (hne : r ≠ q) :
    r ∣ A (r+1) := by
  by_contra hn
  exact (Nat.not_succ_le_self r) (((h.grows hq).id_le (r+1)).trans
    (target_le hq hr hne hn))

/-- The gap sequence may be prescribed in advance. The omitted prime is
never even a divisor of a candidate after the first insertion. -/
theorem schedule (hs : Squarefree P) (he : 2 ∣ P) (hq : q.Prime) (h5 : 5 ≤ q)
    (hn : ¬ q ∣ P) (L : ℕ → ℕ) : ∃ A S, Schedule P q L A S := by
  choose s Y h using next hq h5
  let X : ℕ → State q := Nat.rec ⟨P,hs,he,hn⟩ (fun n x => Y x (L n))
  exact ⟨fun n => (X n).value,fun n => s (X n) (L n),rfl,fun n => (X n).sq,
    fun n => (X n).miss,fun n => (h (X n) (L n)).1,fun n => (h (X n) (L n)).2⟩

/-- Applicable after any genuine prefix from 2 in which q has not been selected. -/
theorem after_prefix (N : ℕ) (hq : q.Prime) (h5 : 5 ≤ q) (hn : ¬ q ∣ Mullin.prod N)
    (L : ℕ → ℕ) :
    ∃ A S, Schedule (Mullin.prod N) q L A S ∧
      ∀ r : ℕ, r.Prime → (r ∣ A (r+1) ↔ r ≠ q) := by
  obtain ⟨A,S,h⟩ := schedule (P := Mullin.prod N)
    (genProd_two_eq_prod N ▸ genProd_squarefree Nat.prime_two.squarefree N)
    (genProd_two_eq_prod N ▸ start_dvd_genProd 2 N) hq h5 hn L
  refine ⟨A,S,h,fun r hr => ⟨fun hd he => ?_,h.cover hq hr⟩⟩
  subst r
  exact h.miss _ hd

private theorem Schedule.pos (h : Schedule P q L A S) (n : ℕ) : 1 ≤ A n :=
  Nat.pos_of_ne_zero (h.sq n).ne_zero

private theorem Schedule.seed_pos (h : Schedule P q L A S) (n : ℕ) :
    1 ≤ A n*S n := Nat.mul_pos (h.pos n) (h.blocks n).prime.pos

theorem Schedule.chain_le (h : Schedule P q L A S) {n m : ℕ} (hnm : n ≤ m) : A n ∣ A m := by
  induction m, hnm using Nat.le_induction with
  | base => exact dvd_rfl
  | succ m _ ih => exact ih.trans (h.chain m)

private theorem Schedule.origin (h : Schedule P q L A S) (hq : q.Prime)
    (hr : r.Prime) (hne : r ≠ q) (n : ℕ) (hn : ¬ r ∣ A n) :
    ∃ m ≥ n, r = S m ∨ ∃ j < L m+1, genSeq (A m*S m) j = r := by
  have hex : ∃ t, r ∣ A t := ⟨_,h.cover hq hr hne⟩
  have hd := Nat.find_spec hex
  have hlt : n < Nat.find hex :=
    lt_of_not_ge (fun hle => hn (hd.trans (h.chain_le hle)))
  obtain ⟨m,hm⟩ : ∃ m, Nat.find hex = m+1 := ⟨Nat.find hex - 1, by omega⟩
  have hprev : ¬ r ∣ A m := Nat.find_min hex (by omega)
  rw [hm,h.update,prime_dvd_genProd_iff (h.seed_pos _) hr] at hd
  refine ⟨m,by omega,?_⟩
  rcases hd with hd|hd
  · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hr (h.blocks m).prime).mp
      ((hr.dvd_mul.mp hd).resolve_left hprev))
  exact Or.inr hd

/-- A skipped factor is eventually selected by an ordinary greedy step.
The terminal candidate of a block is included. -/
theorem Schedule.returned (h : Schedule P q L A S) (hq : q.Prime)
    {n i : ℕ} (hi : i ≤ L n+1) (hr : r.Prime)
    (hd : r ∣ genProd (A n*S n) i + 1) (hskip : genSeq (A n*S n) i ≠ r) :
    ∃ m j, j < L m+1 ∧ genSeq (A m*S m) j = r ∧ (n < m ∨ (n = m ∧ i < j)) := by
  have hn : ¬ r ∣ genProd (A n*S n) i :=
    fun ht => hr.not_dvd_one ((Nat.dvd_add_right ht).mp hd)
  have he : ¬ r ∣ A n*S n := fun ht => hn (ht.trans (start_dvd_genProd _ _))
  have hne : r ≠ q := by
    rintro rfl
    exact ((h.blocks n).safe i hi).2 hd
  obtain ⟨m,hm,hc⟩ := h.origin hq hr hne n (fun ht => he (dvd_mul_of_dvd_left ht _))
  rcases hc with hS | ⟨j,hj,hj'⟩
  · rcases hm.eq_or_lt with rfl|hlt
    · exact (he (dvd_mul_of_dvd_right (dvd_of_eq hS) _)).elim
    have hu : genProd (A n*S n) i ∣ A m := by
      apply dvd_trans _ (h.chain_le hlt)
      rw [h.update]
      exact genProd_dvd_genProd_of_le _ hi
    have hb := (Nat.le_of_dvd (Nat.succ_pos _) hd).trans
      (Nat.add_le_add_right (Nat.le_of_dvd (h.pos m) hu) 1)
    exact (not_le_of_gt (h.blocks m).overshoot (hS ▸ hb)).elim
  refine ⟨m,j,hj,hj',?_⟩
  rcases hm.eq_or_lt with rfl|hlt
  · refine Or.inr ⟨rfl,lt_of_not_ge fun hle => ?_⟩
    rcases hle.eq_or_lt with rfl|hlt
    · exact hskip hj'
    exact hn ((prime_dvd_genProd_iff (h.seed_pos _) hr _).mpr (Or.inr ⟨j,hlt,hj'⟩))
  exact Or.inl hlt

private theorem Schedule.doubles (h : Schedule P q L A S) (n : ℕ) :
    2 * A n ≤ A (n+1) := by
  have hd : A n*S n ∣ A (n+1) := by rw [h.update]; exact start_dvd_genProd _ _
  rw [mul_comm]
  exact (Nat.mul_le_mul_left _ (h.blocks n).prime.two_le).trans (Nat.le_of_dvd (h.pos _) hd)

/-- Even the sum of the reciprocals of the inserted primes converges. -/
theorem Schedule.summable (h : Schedule P q L A S) :
    Summable fun n => (1 : ℝ) / S n := by
  have hlow (n : ℕ) : 2^n ≤ A n := by
    induction n with
    | zero => exact h.pos 0
    | succ n ih =>
      rw [pow_succ']
      exact (Nat.mul_le_mul_left 2 ih).trans (h.doubles n)
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_)
    (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num))
  rw [inv_pow,← one_div]
  have hb : (2 : ℝ)^n ≤ S n := by
    exact_mod_cast (hlow n).trans ((Nat.le_succ _).trans (h.blocks n).overshoot.le)
  exact one_div_le_one_div_of_le (by positivity) hb

/-- Primes selected by a true least-factor step in a block, excluding all insertions. -/
def ordinary (L A S : ℕ → ℕ) : Set ℕ :=
  {r | ∃ n j, j < L n+1 ∧ genSeq (A n*S n) j = r}

/-- The analogue of Weak Mullin holds even after discarding every insertion. -/
theorem Schedule.weak (h : Schedule P q L A S) (hq : q.Prime) :
    Summable ({r : ℕ | r.Prime ∧ r ∉ ordinary L A S}.indicator (fun r => (1 : ℝ) / r)) := by
  let f (r : ℕ) := (1 : ℝ) / r
  have hS : StrictMono S := by
    apply strictMono_nat_of_lt_succ
    intro n
    have hd : S n ∣ A (n+1) := by
      rw [h.update]
      exact (dvd_mul_left _ _).trans (start_dvd_genProd _ _)
    exact ((Nat.le_of_dvd (h.pos _) hd).trans (Nat.le_succ _)).trans_lt
      (h.blocks _).overshoot
  have hsum : Summable ((Set.range S).indicator f) := by
    rw [← hS.injective.summable_iff (fun _ hn => Set.indicator_of_notMem hn _)]
    exact h.summable.congr (by intro i; simp [f])
  let B : Set ℕ := {r | r ≤ A 0 + q}
  have hB : Summable (B.indicator f) := by
    apply summable_of_ne_finset_zero (s := Finset.range (A 0+q+1))
    exact fun r hr => Set.indicator_of_notMem (fun (he : r ∈ B) =>
      hr (Finset.mem_range.mpr (Nat.lt_succ_of_le he))) _
  have hn (T : Set ℕ) (r : ℕ) : 0 ≤ T.indicator f r :=
    Set.indicator_nonneg (fun _ _ => by unfold f; positivity) _
  refine Summable.of_nonneg_of_le (hn _) (fun r => ?_) (hsum.add hB)
  by_cases hm : r ∈ {r : ℕ | r.Prime ∧ r ∉ ordinary L A S}
  · rw [Set.indicator_of_mem hm]
    by_cases hb : r ∈ B
    · exact le_add_of_nonneg_of_le (hn _ _) (Set.indicator_of_mem hb f).ge
    change ¬ r ≤ A 0 + q at hb
    obtain ⟨m,_,hs⟩ := h.origin hq hm.1 (by omega) 0
      (fun hd => hb ((Nat.le_of_dvd (h.pos 0) hd).trans (Nat.le_add_right _ _)))
    have hr : r ∈ Set.range S := by
      rcases hs with he|⟨j,hj,he⟩
      · exact ⟨m,he.symm⟩
      exact (hm.2 ⟨m,j,hj,he⟩).elim
    exact le_add_of_le_of_nonneg (Set.indicator_of_mem hr f).ge (hn _ _)
  rw [Set.indicator_of_notMem hm]
  exact add_nonneg (hn _ _) (hn _ _)

theorem Block.composite (h : Block P q s k) (hp : 1 ≤ P) {i : ℕ} (hi : i < k) :
    ¬ Nat.Prime (genProd (P*s) i + 1) := by
  intro he
  have hd : s ∣ genProd (P*s) i :=
    (dvd_mul_left s P).trans (start_dvd_genProd _ _)
  have hle := Nat.le_of_dvd (genProd_pos (Nat.mul_pos hp h.prime.pos) i) hd
  have heq : genSeq (P*s) i = genProd (P*s) i + 1 := he.minFac_eq
  have := h.below i hi
  omega

open SeedTypes

/-- After two different choices at P, each common subsequent multiplier
divides the difference of the choices, and so does their product. -/
theorem shared_word (hp : 1 ≤ P) (hr : 1 ≤ r)
    (h : ∀ i < k, genSeq (P*r) i = genSeq (P*s) i) :
    seedCofactor (P*r) k ∣ s-r ∧ P.Coprime (seedCofactor (P*r) k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hpre (i : ℕ) (hi : i < k) := h i (by omega)
    obtain ⟨hd,hc⟩ := ih hpre
    let W := seedCofactor (P*r) k
    let p := genSeq (P*r) k
    have hc' : p.Coprime (P*W) := by
      apply Nat.Coprime.coprime_dvd_right _ (genSeq_coprime_genProd (Nat.mul_pos hp hr) k)
      rw [genProd_eq_seed_mul_cofactor]
      exact Nat.mul_dvd_mul (dvd_mul_right _ _) dvd_rfl
    have h₁ : p ∣ P*W*r+1 := by
      rw [mul_right_comm P W r, ← genProd_eq_seed_mul_cofactor]
      exact genSeq_dvd_genProd_succ _ _
    have h₂ : p ∣ P*W*s+1 := by
      have hw : W = seedCofactor (P*s) k :=
        Finset.prod_congr rfl fun i hi => hpre _ (Finset.mem_range.mp hi)
      unfold p
      rw [h k (by omega),hw,mul_right_comm P _ s, ← genProd_eq_seed_mul_cofactor]
      exact genSeq_dvd_genProd_succ _ _
    have hv := Nat.dvd_sub h₂ h₁
    rw [Nat.add_sub_add_right,← Nat.mul_sub] at hv
    have hpw := (Nat.coprime_mul_iff_right.mp hc')
    rw [seedCofactor_succ]
    exact ⟨hpw.2.symm.mul_dvd_of_dvd_of_dvd hd (hc'.dvd_of_dvd_mul_left hv),
      hc.mul_right hpw.1.symm⟩

/-- Two distinct prime divisors of the same candidate can share only
a short continuation, bounded by the smaller choice's cofactor. -/
theorem divisor_bound (hp : 1 ≤ P) (he : 2 ∣ P) (hr : r.Prime) (hs : s.Prime)
    (hrs : r < s) (hd : r ∣ P+1) (hd' : s ∣ P+1)
    (h : ∀ i < k, genSeq (P*r) i = genSeq (P*s) i) :
    r * (r + 2 * seedCofactor (P*r) k) ≤ P+1 := by
  obtain ⟨hw,hc⟩ := shared_word hp hr.pos h
  have ho {l : ℕ} (hl : l.Prime) (hld : l ∣ P+1) : l % 2 = 1 := by
    rcases hl.eq_two_or_odd with rfl|ht
    · exact (Nat.prime_two.not_dvd_one ((Nat.dvd_add_right he).mp hld)).elim
    exact ht
  have h2 := (Nat.modEq_iff_dvd' hrs.le).mp
    (show r ≡ s [MOD 2] from (ho hr hd).trans (ho hs hd').symm)
  have hb := Nat.le_of_dvd (Nat.sub_pos_of_lt hrs)
    ((hc.coprime_dvd_left he).mul_dvd_of_dvd_of_dvd h2 hw)
  have hu := Nat.le_of_dvd (Nat.succ_pos P)
    (((Nat.coprime_primes hr hs).mpr hrs.ne).mul_dvd_of_dvd_of_dvd hd hd')
  exact (Nat.mul_le_mul_left r (by omega : r + 2 * seedCofactor (P*r) k ≤ s)).trans hu

/-- The extra size needed to reproduce a take-all continuation while
retaining its congruence at the whole old product. -/
theorem insertion_bound (hp : 1 ≤ P) (hs : P+1 < s) (hc : s ≡ 1 [MOD P])
    (h : ∀ i < k, genSeq (P*(P+1)) i = genSeq (P*s) i) :
    P+1 + P * seedCofactor (P*(P+1)) k ≤ s := by
  obtain ⟨hw,hcop⟩ := shared_word (r := P+1) hp (Nat.succ_pos _) h
  have hm : P+1 ≡ s [MOD P] := by
    exact (show P+1 ≡ 1 [MOD P] by simp [Nat.ModEq]).trans hc.symm
  have hb := Nat.le_of_dvd (Nat.sub_pos_of_lt hs)
    (hcop.mul_dvd_of_dvd_of_dvd ((Nat.modEq_iff_dvd' hs.le).mp hm) hw)
  omega

/-- If the larger factor returns at the end of a shared continuation,
it divides the square of the smaller choice plus a small even integer. -/
theorem shared_return (hp : 1 ≤ P) (he : 2 ∣ P) (hr : r.Prime) (hrs : r < s)
    (hd : r ∣ P+1) (hs : s ∣ P+1)
    (h : ∀ i < k, genSeq (P*r) i = genSeq (P*s) i)
    (hret : s ∣ genProd (P*r) k + 1) :
    ∃ t : ℕ, 0 < t ∧ 2 ∣ t ∧ 2*t < r ∧
      s = r + seedCofactor (P*r) k*t ∧ s ∣ r^2+t := by
  let W := seedCofactor (P*r) k
  obtain ⟨⟨t,ht⟩,hc⟩ := shared_word hp hr.pos h
  have ht' : s = r+W*t := by unfold W; omega
  have hw : 0 < W := Nat.pos_of_ne_zero (fun hz => by rw [hz] at ht'; simp at ht'; omega)
  have ht0 : 0 < t := Nat.pos_of_ne_zero (fun hz => by rw [hz] at ht'; simp at ht'; omega)
  have hc2 : Nat.Coprime 2 (P+1) := Nat.prime_two.coprime_iff_not_dvd.mpr
    (fun hdv => Nat.prime_two.not_dvd_one ((Nat.dvd_add_right he).mp hdv))
  have ho : Nat.Coprime 2 W := hc.coprime_dvd_left he
  have hr2 := hc2.coprime_dvd_right hd
  have hs2 := hc2.coprime_dvd_right hs
  have h2 := (Nat.modEq_iff_dvd' hrs.le).mp (show r ≡ s [MOD 2] from
    (Nat.odd_iff.mp hr2.odd_of_left).trans (Nat.odd_iff.mp hs2.odd_of_left).symm)
  rw [ht] at h2
  have hlarge : 1 < r*W := hr.one_lt.trans_le (Nat.le_mul_of_pos_right _ hw)
  have hmod : (r : ZMod s)*W = 1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_one,
      ← eq_neg_iff_add_eq_zero] at hs
    rw [genProd_eq_seed_mul_cofactor,← ZMod.natCast_eq_zero_iff] at hret
    change ((↑(P*r*W+1) : ZMod s) = 0) at hret
    push_cast at hret
    rw [hs] at hret
    linear_combination -hret
  have hdiv : s ∣ r*W-1 := by
    rw [← ZMod.natCast_eq_zero_iff,Nat.cast_sub hlarge.le,Nat.cast_mul,hmod,Nat.cast_one,sub_self]
  have h2' : 2 ∣ r*W-1 := (Nat.modEq_iff_dvd' hlarge.le).mp
    (show 1 ≡ r*W [MOD 2] from (Nat.odd_iff.mp (hr2.mul_right ho).odd_of_left).symm)
  have hb : 2*s ≤ r*W-1 := Nat.le_of_dvd (by omega)
    (hs2.mul_dvd_of_dvd_of_dvd h2' hdiv)
  refine ⟨t,ht0,ho.dvd_of_dvd_mul_left h2,?_,ht',?_⟩
  · apply Nat.lt_of_mul_lt_mul_left (a := W)
    have hh : 2*s < r*W := by omega
    nlinarith only [hh,ht',hr.pos]
  rw [← ZMod.natCast_eq_zero_iff]
  have hh := congrArg (Nat.cast : ℕ → ZMod s) ht'
  push_cast at hh ⊢
  rw [ZMod.natCast_self] at hh
  linear_combination -(r : ZMod s)*hh - (t : ZMod s)*hmod

/-- On the orbit from 2, a skipped prime beyond this bound can only
return after the alternative branch has already chosen differently. -/
theorem split_before_return (n k : ℕ) {s : ℕ} (hs : s ∣ Mullin.prod n + 1)
    (hskip : Mullin.seq (n+1) < s) (hbig : 2 * Mullin.seq (n+1)^2 + Mullin.seq (n+1) ≤ 2*s)
    (hret : s ∣ Mullin.prod (n+1+k) + 1) :
    ∃ i < k, Mullin.seq (n+1+i+1) ≠ genSeq (Mullin.prod n*s) i := by
  by_contra! h
  have hx : Mullin.prod n * Mullin.seq (n+1) = genProd 2 (n+1) := by
    rw [genProd_succ,genProd_two_eq_prod,genSeq_two_eq_seq_succ]
  have hp := genProd_pos (by decide : 1 ≤ 2) n
  have he := start_dvd_genProd 2 n
  have hr := genSeq_prime (by decide : 1 ≤ 2) n
  have hd := genSeq_dvd_genProd_succ 2 n
  rw [genProd_two_eq_prod] at hp he hd
  rw [genSeq_two_eq_seq_succ] at hr hd
  obtain ⟨t,_,_,ht,_,hdv⟩ := shared_return (k := k) hp he hr hskip hd hs
    (by intro i hi; rw [hx,genSeq_restart,genSeq_two_eq_seq_succ]; exact h i hi)
    (by rw [hx,genProd_restart,genProd_two_eq_prod]; exact hret)
  have := Nat.le_of_dvd (by have := hr.pos; positivity) hdv
  omega

end
end SparseInsertions
