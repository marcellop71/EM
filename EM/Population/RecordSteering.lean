import EM.Population.SizeResidueDecoupling
import EM.Population.SeedTypes
import EM.Ensemble.Structure
import EM.Population.HittingSetStructure
import EM.Population.CofactorReset

/-!
# Prescribing a finite walk beyond a record

The seed may be varied while retaining all residues at the primes up to the
previous bound. The original seed need not follow the prescribed continuation.

See `docs/analysis/cofactor_reset_2026-12-17.md` for the two results and their limits.
-/

open Finset SeedTypes

namespace RecordSteering

/-- All earlier multipliers are at most y and the next one is larger. -/
structure Ready (m k y : ℕ) : Prop where
  pos : 1 ≤ m
  past : ∀ i < k, genSeq m i ≤ y
  next_gt : y < genSeq m k

def Agree (y m t : ℕ) : Prop := ∀ r : ℕ, r.Prime → r ≤ y → m ≡ t [MOD r]

private def primes (y : ℕ) := (range (y+1)).filter Nat.Prime

private theorem mem_primes {r y : ℕ} : r ∈ primes y ↔ r.Prime ∧ r ≤ y := by
  simp [primes, and_comm]

private theorem crt (y : ℕ) (f : ℕ → ℕ) :
    ∃ t : ℕ, ∀ r : ℕ, r.Prime → r ≤ y → t ≡ f r [MOD r] := by
  have hn : ∀ r ∈ primes y, id r ≠ 0 := fun _ h => (mem_primes.mp h).1.ne_zero
  have hc : Set.Pairwise (primes y : Set ℕ) (Function.onFun Nat.Coprime id) :=
    fun _ h _ h' hne => (Nat.coprime_primes (mem_primes.mp h).1
      (mem_primes.mp h').1).mpr hne
  obtain ⟨t,ht⟩ := Nat.chineseRemainderOfFinset f id (primes y) hn hc
  exact ⟨t, fun r hr hy => ht r (mem_primes.mpr ⟨hr,hy⟩)⟩

theorem prime_crt (y : ℕ) (f : ℕ → ℕ)
    (hu : ∀ r : ℕ, r.Prime → r ≤ y → ¬ r ∣ f r) :
    ∃ p : ℕ, p.Prime ∧ y < p ∧ ∀ r : ℕ, r.Prime → r ≤ y → p ≡ f r [MOD r] := by
  obtain ⟨t,ht⟩ := crt y f
  let M := ∏ r ∈ primes y, r
  have hM : 0 < M := prod_pos fun _ h => (mem_primes.mp h).1.pos
  have hcop : t.Coprime M := by
    apply Nat.coprime_prod_right_iff.mpr
    intro r hr
    obtain ⟨hr,hy⟩ := mem_primes.mp hr
    apply Nat.Coprime.symm
    apply hr.coprime_iff_not_dvd.mpr
    intro hd
    exact hu _ hr hy (((ht r hr hy).dvd_iff (dvd_refl _)).mp hd)
  let : NeZero M := ⟨hM.ne'⟩
  obtain ⟨p,hp,hpr,he⟩ := Nat.forall_exists_prime_gt_and_eq_mod
    ((ZMod.isUnit_iff_coprime _ _).mpr hcop) y
  have hpt (r : ℕ) (hr : r.Prime) (hy : r ≤ y) : p ≡ t [MOD r] :=
    Nat.ModEq.of_dvd (dvd_prod_of_mem _ (mem_primes.mpr ⟨hr,hy⟩))
      ((ZMod.natCast_eq_natCast_iff _ _ _).mp he)
  exact ⟨p,hpr,hp,fun r hr hy => (hpt r hr hy).trans (ht r hr hy)⟩

/-- Choose a record prime with one designated multiplier class and trivial
action on every other old coordinate. -/
private theorem record_prime {q y : ℕ} [Fact q.Prime] (hq : q ≤ y)
    {b : ZMod q} (hb : b ≠ 0) :
    ∃ p : ℕ, p.Prime ∧ y < p ∧ (p : ZMod q) = b ∧
      ∀ r : ℕ, r.Prime → r ≤ y → r ≠ q → p ≡ 1 [MOD r] := by
  let f (r : ℕ) := if r = q then b.val else 1
  have hq' : q.Prime := Fact.out
  have hu (r : ℕ) (hr : r.Prime) (_ : r ≤ y) : ¬ r ∣ f r := by
    by_cases h : r = q
    · subst r
      rw [← ZMod.natCast_eq_zero_iff]
      simpa [f] using hb
    simp [f,h,hr.ne_one]
  obtain ⟨p,hpr,hp,ht⟩ := prime_crt y f hu
  refine ⟨p,hpr,hp,?_,?_⟩
  · rw [(ZMod.natCast_eq_natCast_iff _ _ _).mpr (ht q hq' hq)]
    simp [f]
  · intro r hr hy h
    simpa [f,h] using ht r hr hy

theorem spare (r : ℕ) [Fact r.Prime] (hr : 3 < r) (a b : ZMod r) :
    ∃ u : ℕ, ¬ r ∣ u ∧ (u : ZMod r)*a ≠ -1 ∧ (u : ZMod r)*b ≠ -1 := by
  let S : Finset (ZMod r) := {0,-a⁻¹,-b⁻¹}
  have hh : S.card ≤ 3 := by
    unfold S
    have := card_insert_le (-a⁻¹) ({-b⁻¹} : Finset (ZMod r))
    simp at this
    exact (card_insert_le _ _).trans (by omega)
  obtain ⟨x, _,hx⟩ := exists_mem_notMem_of_card_lt_card
    (show S.card < (univ : Finset (ZMod r)).card by rw [card_univ,ZMod.card]; omega)
  simp [S] at hx
  refine ⟨x.val, ?_⟩
  rw [← ZMod.natCast_eq_zero_iff, ZMod.natCast_zmod_val]
  have aux (c : ZMod r) (h : x ≠ -c⁻¹) : x*c ≠ -1 := by
    intro he
    have hc : c ≠ 0 := by intro hz; simp [hz] at he
    apply h
    rw [← one_div, ← neg_div, eq_div_iff hc, he]
  exact ⟨hx.1,aux a hx.2.1,aux b hx.2.2⟩

private theorem preserve {m k y t : ℕ} (hm : Ready m k y) (ht : 1 ≤ t)
    (ha : Agree y m t) :
    (∀ i < k, genSeq t i = genSeq m i) ∧ Agree y (genProd m k) (genProd t k) := by
  have H (j : ℕ) (hj : j ≤ k) :
      (∀ i < j, genSeq t i = genSeq m i) ∧ Agree y (genProd m j) (genProd t j) := by
    induction j with
    | zero => exact ⟨fun _ h => (Nat.not_lt_zero _ h).elim, ha⟩
    | succ j ih =>
      obtain ⟨hprev,hmod⟩ := ih (by omega)
      have hd (r : ℕ) (hr : r.Prime) (hy : r ≤ y) :
          r ∣ genProd m j + 1 ↔ r ∣ genProd t j + 1 :=
        ((hmod r hr hy).add_right 1).dvd_iff (dvd_refl _)
      have h1 := hm.past j hj
      have h2 := Nat.minFac_le_of_dvd (genSeq_prime hm.pos j).two_le
        ((hd _ (genSeq_prime hm.pos j) h1).mp (Nat.minFac_dvd _))
      have he : genSeq t j = genSeq m j := le_antisymm h2
        (Nat.minFac_le_of_dvd (genSeq_prime ht j).two_le
          ((hd _ (genSeq_prime ht j) (h2.trans h1)).mpr (Nat.minFac_dvd _)))
      constructor
      · intro i hi
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h|rfl
        · exact hprev i h
        · exact he
      · rw [genProd_succ, genProd_succ, he]
        exact fun r hr hy => (hmod r hr hy).mul_right _
  exact H k le_rfl

private theorem no_small {m k y r : ℕ} (hm : Ready m k y) (hr : r.Prime) (hy : r ≤ y) :
    ¬ r ∣ genProd m k + 1 :=
  fun hd => (not_lt_of_ge ((Nat.minFac_le_of_dvd hr.two_le hd).trans hy)) hm.next_gt

/-- Move the target coordinate to any chosen nonzero residue. The next
Euclid number has no small divisor other than possibly the target. -/
theorem move_base {b m d k y q : ℕ} [Fact q.Prime] (hm : Ready m k y) (hq : q ≤ y)
    (hy : 3 ≤ y) (hb : 1 ≤ b) (hby : b ≤ y) (hseed : m = b*d)
    (hu : ∀ r : ℕ, r.Prime → r ≤ y → ¬ r ∣ d)
    (hx : (genProd m k : ZMod q) ≠ 0) {a : ZMod q} (ha : a ≠ 0) :
    ∃ s : ℕ, s.Prime ∧ genSeq (b*s) k < s ∧ Agree y d s ∧ Agree y m (b*s) ∧
      (∀ i < k, genSeq (b*s) i = genSeq m i) ∧
      y < genSeq (b*s) k ∧ (genProd (b*s) (k+1) : ZMod q) = a ∧
      ∀ r : ℕ, r.Prime → r ≤ genSeq (b*s) k → r ≠ q → ¬ r ∣ genProd (b*s) (k+1) + 1 := by
  obtain ⟨p,hp,hpy,hpq,hone⟩ := record_prime hq (div_ne_zero ha hx)
  let : Fact p.Prime := ⟨hp⟩
  let A := seedCofactor m k
  have hA : (A : ZMod p) ≠ 0 := by
    unfold A seedCofactor
    rw [Nat.cast_prod]
    refine Finset.prod_ne_zero_iff.mpr fun i hi => ?_
    exact fun h => Nat.not_dvd_of_pos_of_lt (genSeq_prime hm.pos i).pos
      ((hm.past _ (mem_range.mp hi)).trans_lt hpy) ((ZMod.natCast_eq_zero_iff _ _).mp h)
  have hbase : (b : ZMod p) ≠ 0 :=
    mt (ZMod.natCast_eq_zero_iff b p).mp
      (Nat.not_dvd_of_pos_of_lt hb (hby.trans_lt hpy))
  have hsp (r : ℕ) (hr : r.Prime) (hry : y < r) :=
    @spare r ⟨hr⟩ (by omega) ((b : ZMod r)*A) ((b : ZMod r)*A*p)
  choose g hg using hsp
  let f (r : ℕ) := if h : y < r then
      if r = p then (-((b : ZMod p)*A)⁻¹).val else
      if hr : r.Prime then g r hr h else 1
    else d
  have hf (r : ℕ) (hr : r.Prime) (_ : r ≤ p) : ¬ r ∣ f r := by
    by_cases h : y < r
    · by_cases he : r = p
      · subst r
        rw [← ZMod.natCast_eq_zero_iff]
        simp [f,hpy,hbase,hA]
      simpa [f,h,he,hr] using (hg r hr h).1
    simpa [f,h] using hu r hr (by omega)
  obtain ⟨s,hprime,hbig,ht⟩ := prime_crt p f hf
  let t := b*s
  have htp : (t : ZMod p) * (A : ZMod p) = -1 := by
    unfold t
    rw [Nat.cast_mul, (ZMod.natCast_eq_natCast_iff _ _ _).mpr (ht p hp le_rfl)]
    simp [f,hpy]
    field_simp
  have htpos : 1 ≤ t := Nat.mul_pos hb hprime.pos
  have hag' : Agree y d s := fun r hr hry => by
    simpa [f,not_lt.mpr hry] using (ht r hr (hry.trans hpy.le)).symm
  have hag : Agree y m t := fun r hr hry => by
    rw [hseed]
    exact (hag' r hr hry).mul_left _
  obtain ⟨hs,hmod⟩ := preserve hm htpos hag
  have hprod : genProd t k = t*A := by
    rw [genProd_eq_seed_mul_cofactor]
    exact congrArg (t * ·) (prod_congr rfl fun i hi => hs i (mem_range.mp hi))
  have hd : p ∣ genProd t k + 1 := by
    rw [← ZMod.natCast_eq_zero_iff, hprod]
    push_cast
    rw [htp,neg_add_cancel]
  have hsafe (r : ℕ) (hr : r.Prime) (hry : y < r) (hrp : r < p) :
      ¬ r ∣ genProd t k + 1 ∧ ¬ r ∣ genProd t k * p + 1 := by
    let : Fact r.Prime := ⟨hr⟩
    have hh : (s : ZMod r) = (g r hr hry : ZMod r) := by
      rw [(ZMod.natCast_eq_natCast_iff _ _ _).mpr (ht r hr hrp.le)]
      simp [f,hry,hrp.ne,hr]
    rw [hprod, ← ZMod.natCast_eq_zero_iff, ← ZMod.natCast_eq_zero_iff]
    unfold t
    push_cast
    rw [hh, ← eq_neg_iff_add_eq_zero, ← eq_neg_iff_add_eq_zero]
    constructor
    · convert (hg r hr hry).2.1 using 2
      ring
    · convert (hg r hr hry).2.2 using 2
      ring
  have he : genSeq t k = p := by
    apply le_antisymm (Nat.minFac_le_of_dvd hp.two_le hd)
    by_contra! h
    let r := genSeq t k
    have hr : r.Prime := genSeq_prime htpos k
    have hrd : r ∣ genProd t k + 1 := Nat.minFac_dvd _
    by_cases hry : r ≤ y
    · exact no_small hm hr hry (((hmod r hr hry).add_right 1).dvd_iff (dvd_refl _)|>.mpr hrd)
    exact (hsafe r hr (by omega) h).1 hrd
  refine ⟨s,hprime,he.symm ▸ hbig,hag',hag,hs,show y < genSeq t k by omega,?_,?_⟩
  · change (genProd t (k+1) : ZMod q) = a
    rw [genProd_succ, Nat.cast_mul, he, hpq,
      ← (ZMod.natCast_eq_natCast_iff _ _ _).mpr (hmod q Fact.out hq)]
    field_simp
  change ∀ r : ℕ, r.Prime → r ≤ genSeq t k → r ≠ q → ¬ r ∣ genProd t (k+1) + 1
  intro r hr hrp hrq
  rw [genProd_succ,he]
  by_cases hry : r ≤ y
  · have hh := ((hmod r hr hry).symm.mul (hone r hr hry hrq)).add_right 1
    rw [mul_one] at hh
    exact fun hdv => no_small hm hr hry ((hh.dvd_iff (dvd_refl _)).mp hdv)
  rcases lt_or_eq_of_le (show r ≤ p by omega) with hlt | rfl
  · exact (hsafe r hr (by omega) hlt).2
  exact fun h => hr.ne_one (Nat.dvd_one.mp ((Nat.dvd_add_right (dvd_mul_left r _)).mp h))

/-- Specialization to base 2. -/
theorem move {m d k y q : ℕ} [Fact q.Prime] (hm : Ready m k y) (hq : q ≤ y)
    (hy : 3 ≤ y) (heven : m = 2*d) (hu : ∀ r : ℕ, r.Prime → r ≤ y → ¬ r ∣ d)
    (hx : (genProd m k : ZMod q) ≠ 0) {a : ZMod q} (ha : a ≠ 0) :
    ∃ s : ℕ, s.Prime ∧ genSeq (2*s) k < s ∧ Agree y m (2*s) ∧
      (∀ i < k, genSeq (2*s) i = genSeq m i) ∧
      y < genSeq (2*s) k ∧ (genProd (2*s) (k+1) : ZMod q) = a ∧
      ∀ r : ℕ, r.Prime → r ≤ genSeq (2*s) k → r ≠ q → ¬ r ∣ genProd (2*s) (k+1) + 1 := by
  obtain ⟨s,hp,hb,_,h⟩ := move_base hm hq hy (by decide : 1 ≤ 2) (by omega) heven hu hx ha
  exact ⟨s,hp,hb,h⟩

private theorem agree_prod {y m t q i : ℕ} (hag : Agree y m t)
    (hq : q.Prime) (hqy : q ≤ y) (hs : ∀ j < i, genSeq t j = genSeq m j) :
    (genProd t i : ZMod q) = genProd m i := by
  rw [genProd_eq_seed_mul_cofactor, genProd_eq_seed_mul_cofactor,
    show seedCofactor t i = seedCofactor m i from
      prod_congr rfl fun j hj => hs j (mem_range.mp hj)]
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr ((hag _ hq hqy).symm.mul_right _)

/-- Prescribe L safe states, then force a hit and select q. All intermediate
multipliers exceed the old bound. Only the seed is changed. -/
theorem trace_to_capture {m d k y q : ℕ} [Fact q.Prime] (hm : Ready m k y) (hq : q ≤ y)
    (hy : 3 ≤ y) (heven : m = 2*d) (hu : ∀ r : ℕ, r.Prime → r ≤ y → ¬ r ∣ d)
    (hx : (genProd m k : ZMod q) ≠ 0) (L : ℕ) (a : ℕ → ZMod q)
    (ha : ∀ i < L, a i ≠ 0 ∧ a i ≠ -1) :
    ∃ s : ℕ, s.Prime ∧ y < s ∧ Agree y m (2*s) ∧
      (∀ i < k, genSeq (2*s) i = genSeq m i) ∧
      (∀ i ≤ L, y < genSeq (2*s) (k+i)) ∧
      (∀ i < L, (genProd (2*s) (k+i+1) : ZMod q) = a i) ∧
      genSeq (2*s) (k+L+1) = q := by
  have hp : q.Prime := Fact.out
  induction L generalizing m d k y a with
  | zero =>
    obtain ⟨s,hsp,hbig,hag,hs,hy',hx',hno⟩ :=
      move hm hq hy heven hu hx (neg_ne_zero.mpr one_ne_zero)
    refine ⟨s,hsp,hy'.trans hbig,hag,hs,fun i hi => by obtain rfl : i = 0 := by omega
                                                       exact hy',by simp,?_⟩
    have hd : q ∣ genProd (2*s) (k+1) + 1 := by
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_one, hx',neg_add_cancel]
    have hle : genSeq (2*s) (k+1) ≤ q := Nat.minFac_le_of_dvd hp.two_le hd
    by_contra hne
    exact hno _ (genSeq_prime (by have := hsp.two_le; omega : 1 ≤ 2*s) _)
      (hle.trans (hq.trans hy'.le)) hne (Nat.minFac_dvd _)
  | succ L ih =>
    obtain ⟨ha0,ha1⟩ := ha 0 (by omega)
    obtain ⟨u,hup,hbig,hag,hs,hy',hx',hno⟩ := move hm hq hy heven hu hx ha0
    let B := genSeq (2*u) k
    have hm' : Ready (2*u) (k+1) B := by
      have hpos : 1 ≤ 2*u := by have := hup.two_le; omega
      refine ⟨hpos, ?_, ?_⟩
      · intro i hi
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h|rfl
        · rw [hs i h]; exact (hm.past i h).trans hy'.le
        · exact le_rfl
      · by_contra! hle
        have hne : genSeq (2*u) (k+1) ≠ q := by
          intro he
          have hd : q ∣ genProd (2*u) (k+1) + 1 := he ▸ Nat.minFac_dvd _
          rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_one, hx',
            ← eq_neg_iff_add_eq_zero] at hd
          exact ha1 hd
        exact hno _ (genSeq_prime hpos _) hle hne (Nat.minFac_dvd _)
    have hu' (r : ℕ) (hr : r.Prime) (h : r ≤ B) : ¬ r ∣ u :=
      fun hd => (h.trans_lt hbig).ne ((Nat.prime_dvd_prime_iff_eq hr hup).mp hd)
    have hq' := hq.trans hy'.le
    obtain ⟨s,hsp,hsb,hag',hs',hb,hw,hcap⟩ :=
      ih hm' hq' (hy.trans hy'.le) rfl hu' (hx' ▸ ha0)
        (fun i => a (i+1)) (fun i hi => ha (i+1) (by omega))
    refine ⟨s,hsp,hy'.trans hsb,fun r hr h => (hag r hr h).trans
      (hag' r hr (h.trans hy'.le)),fun i hi => (hs' i (by omega)).trans (hs i hi),?_,?_,?_⟩
    · intro i hi
      cases i with
      | zero => rw [Nat.add_zero,hs' k (by omega)]; exact hy'
      | succ i =>
        rw [show k+(i+1) = k+1+i by omega]
        exact hy'.trans (hb i (by omega))
    · intro i hi
      cases i with
      | zero => exact (agree_prod hag' hp hq' hs').trans hx'
      | succ i =>
        rw [show k+(i+1) = k+1+i by omega]
        exact hw i (by omega)
    · rw [show k+(L+1) = k+1+L by omega]
      exact hcap

/-- The actual orbit has arbitrarily late steps where the next multiplier
exceeds every earlier one, with the old bound chosen above any specified B. -/
theorem late_record (N B : ℕ) : ∃ k y, N ≤ k ∧ B ≤ y ∧ Ready 2 k y := by
  let y := max B ((range N).sup (genSeq 2))
  obtain ⟨j,hj⟩ := genSeq_eventually_gt Nat.prime_two.squarefree y
  have hex : ∃ k, y < genSeq 2 k := ⟨j,hj j le_rfl⟩
  let k := Nat.find hex
  have hk : y < genSeq 2 k := Nat.find_spec hex
  refine ⟨k,y,?_,le_max_left _ _,by decide,?_,hk⟩
  · by_contra! h
    exact (not_le_of_gt hk) ((le_sup (f := genSeq 2) (mem_range.mpr h)).trans
      (le_max_right _ _))
  · intro i hi
    exact le_of_not_gt (Nat.find_min hex hi)

/-- If q is permanently missed, there are arbitrarily late record steps
at which changing the seed to twice one prime realizes any finite safe walk
followed by capture. The record index is chosen before the requested walk. -/
theorem if_missed {q : ℕ} (hmiss : q ∈ MissingPrimes) (N B : ℕ) :
    ∃ k ≥ N, ∀ (L : ℕ) (a : ℕ → ZMod q), (∀ i < L, a i ≠ 0 ∧ a i ≠ -1) →
      ∃ s : ℕ, s.Prime ∧ B < s ∧ q < s ∧ Agree B 2 (2*s) ∧
        (∀ i < k, genSeq (2*s) i = Mullin.seq (i+1)) ∧
        (∀ i ≤ L, q < genSeq (2*s) (k+i)) ∧
        (∀ i < L, (genProd (2*s) (k+i+1) : ZMod q) = a i) ∧
        genSeq (2*s) (k+L+1) = q := by
  let : Fact q.Prime := ⟨hmiss.1⟩
  obtain ⟨k,y,hk,hy,hr⟩ := late_record N (max B (max q 3))
  have hq : q ≤ y := by omega
  have hx : (genProd 2 k : ZMod q) ≠ 0 := by
    rw [genProd_two_eq_prod]
    exact missing_walkZ_ne_zero hmiss k
  refine ⟨k,hk,?_⟩
  intro L a ha
  obtain ⟨s,hsp,hsy,hag,hs,hb,hw,hcap⟩ := trace_to_capture (d := 1) hr hq
    (by omega) rfl (fun _ hp _ hd => hp.ne_one (Nat.dvd_one.mp hd)) hx L a ha
  exact ⟨s,hsp,by omega,by omega,fun r h h' => hag r h (by omega),
    fun i hi => (hs i hi).trans (genSeq_two_eq_seq_succ _),
    fun i hi => hq.trans_lt (hb i hi),hw,hcap⟩


/-- Discarded cofactor of the seeded orbit, reduced modulo q. -/
def letter (q m j : ℕ) : ZMod q := ((genProd m j + 1) / genSeq m j : ℕ)

private theorem next_of_letter {m q j : ℕ} [Fact q.Prime] (hq : q < genSeq m j) :
    letter q m j ≠ 0 ∧
    (genProd m (j+1) : ZMod q) = BackwardLevels.sylvWalk (genProd m j : ZMod q) / letter q m j := by
  have he : (genSeq m j : ZMod q) * letter q m j = (genProd m j : ZMod q) + 1 := by
    unfold letter
    rw [← Nat.cast_mul, Nat.mul_div_cancel' (show genSeq m j ∣ genProd m j + 1 from
      Nat.minFac_dvd _), Nat.cast_add, Nat.cast_one]
  have hn : letter q m j ≠ 0 := by
    intro hz
    rw [hz,mul_zero] at he
    have hd : q ∣ genProd m j + 1 := by
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_one, ← he]
    exact hq.not_ge (Nat.minFac_le_of_dvd (Fact.out : q.Prime).two_le hd)
  refine ⟨hn,(eq_div_iff hn).mpr ?_⟩
  rw [genProd_succ, Nat.cast_mul, mul_assoc, he, BackwardLevels.sylvWalk]
  ring

/-- A fixed starting state and the block determine the entire path. -/
private theorem recover {q m t k L : ℕ} [Fact q.Prime]
    (he : (genProd m k : ZMod q) = genProd t k)
    (hm : ∀ i ≤ L, q < genSeq m (k+i)) (ht : ∀ i ≤ L, q < genSeq t (k+i))
    (hw : ∀ i < L, letter q m (k+i) = letter q t (k+i)) :
    ∀ i ≤ L, (genProd m (k+i) : ZMod q) = genProd t (k+i) := by
  intro i hi
  induction i with
  | zero => exact he
  | succ i ih =>
    rw [← Nat.add_assoc, (next_of_letter (hm i (by omega))).2,
      (next_of_letter (ht i (by omega))).2, hw i hi, ih (by omega)]

/-- At one common record after an arbitrarily long prefix, varying a single
extra prime gives at least (q-2)^L distinct length-L cofactor blocks, all
followed by another nonzero letter. The target is then captured. -/
theorem many_nearby_blocks {q : ℕ} [Fact q.Prime] (hmiss : q ∈ MissingPrimes) (N B : ℕ) :
    ∃ k ≥ N, ∀ L : ℕ, ∃ S : Finset ℕ,
      (∀ s ∈ S, Nat.Prime s ∧ B < s ∧ q < s ∧ Agree B 2 (2*s) ∧
        (∀ i < k, genSeq (2*s) i = Mullin.seq (i+1)) ∧
        (∀ i ≤ L, letter q (2*s) (k+i) ≠ 0) ∧ genSeq (2*s) (k+L+1) = q) ∧
      (S.image (fun s => fun i : Fin L => letter q (2*s) (k+i.val))).card = (q-2)^L := by
  obtain ⟨k,hk,h⟩ := if_missed hmiss N (max q B)
  refine ⟨k,hk,?_⟩
  intro L
  let W := Fin L → ↥(CofactorReset.safe q)
  let a (x : W) (i : ℕ) : ZMod q := if h : i < L then (x ⟨i,h⟩).val else 0
  have ha (x : W) (i : ℕ) (hi : i < L) : a x i ≠ 0 ∧ a x i ≠ -1 := by
    have hmem := mem_erase.mp (x ⟨i,hi⟩).property
    simp only [a,hi,dite_true]
    exact ⟨(mem_erase.mp hmem.2).1,hmem.1⟩
  choose s hs using fun x : W => h L (a x) (ha x)
  let f (s : ℕ) := fun i : Fin L => letter q (2*s) (k+i.val)
  have he (x : W) : (genProd (2*s x) k : ZMod q) = genProd 2 k :=
    agree_prod (hs x).2.2.2.1 Fact.out (le_max_left _ _)
      (fun i hi => ((hs x).2.2.2.2.1 i hi).trans (genSeq_two_eq_seq_succ i).symm)
  have hinj : Function.Injective (f ∘ s) := by
    intro x y heq
    have hr := recover ((he x).trans (he y).symm)
      (hs x).2.2.2.2.2.1 (hs y).2.2.2.2.2.1
      (fun i hi => congrFun heq ⟨i,hi⟩)
    funext i
    apply Subtype.ext
    have hx := (hs x).2.2.2.2.2.2.1 i.val i.isLt
    have hy := (hs y).2.2.2.2.2.2.1 i.val i.isLt
    have hh := hr (i.val+1) i.isLt
    rw [← Nat.add_assoc, hx, hy] at hh
    simpa [a] using hh
  refine ⟨univ.image s,?_,?_⟩
  · intro r hr
    obtain ⟨x, _, rfl⟩ := mem_image.mp hr
    obtain ⟨hp,hb,hq,hag,hseq,hw,_,hcap⟩ := hs x
    exact ⟨hp,by omega,hq,fun r h h' => hag r h (by omega),hseq,
      fun i hi => (next_of_letter (hw i hi)).1,hcap⟩
  · change ((univ.image s).image f).card = _
    rw [image_image, card_image_of_injective _ hinj, card_univ]
    unfold W
    rw [Fintype.card_fun, Fintype.card_coe, CofactorReset.card_safe, Fintype.card_fin]

end RecordSteering
