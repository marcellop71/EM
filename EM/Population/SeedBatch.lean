import EM.Population.RecordSteering

/-!
# Greedy batches following a prescribed walk at finitely many primes

For a finite set of odd primes and any walk of units avoiding `-1` at each of
them, some squarefree seed has an unaltered greedy run whose products follow
the walk for a prescribed number of steps. Every choice exceeds the given primes.

The seed depends on the set and on the length. Nothing is asserted about the seed 2.

See `docs/analysis/return_sum_2026-12-22.md`.
-/

open Finset

namespace SeedBatch

variable {B : Finset ℕ} {v : ℕ → ℕ → ℕ}

/-- A walk of units at each prime of `B`, starting at 1 and never visiting `-1`. -/
structure Walk (B : Finset ℕ) (v : ℕ → ℕ → ℕ) : Prop where
  prime : ∀ p ∈ B, p.Prime
  start : ∀ p ∈ B, v p 0 ≡ 1 [MOD p]
  unit : ∀ p ∈ B, ∀ t, ¬ p ∣ v p t
  miss : ∀ p ∈ B, ∀ t, ¬ p ∣ v p t + 1

private theorem cast_ne (h : Walk B v) {p : ℕ} (hp : p ∈ B) (t : ℕ) :
    (v p t : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact h.unit p hp t

/-- A large prime moving every coordinate of the walk one step. -/
theorem step (h : Walk B v) (t y : ℕ) :
    ∃ q : ℕ, q.Prime ∧ y < q ∧ ∀ p ∈ B, p < q ∧
      (q : ZMod p) * (v p t : ZMod p) = (v p (t+1) : ZMod p) := by
  classical
  let y' := max y (B.sup id)
  let f (r : ℕ) : ℕ :=
    if r ∈ B then ((v r (t+1) : ZMod r) * (v r t : ZMod r)⁻¹).val else 1
  have hu (r : ℕ) (hr : r.Prime) (_ : r ≤ y') : ¬ r ∣ f r := by
    by_cases hb : r ∈ B
    · have := Fact.mk hr
      simp only [f, hb, ↓reduceIte]
      rw [← ZMod.natCast_eq_zero_iff, ZMod.natCast_zmod_val]
      exact mul_ne_zero (cast_ne h hb _) (inv_ne_zero (cast_ne h hb _))
    · simp only [f, hb, ↓reduceIte]
      exact fun hd => hr.one_lt.ne' (Nat.dvd_one.mp hd)
  obtain ⟨q,hq,hyq,hc⟩ := RecordSteering.prime_crt y' f hu
  refine ⟨q,hq,lt_of_le_of_lt (le_max_left _ _) hyq,fun p hp => ?_⟩
  have hpy : p ≤ y' := le_trans (Finset.le_sup (f := id) hp) (le_max_right _ _)
  have := Fact.mk (h.prime p hp)
  refine ⟨lt_of_le_of_lt hpy hyq, ?_⟩
  rw [(ZMod.natCast_eq_natCast_iff q (f p) p).mpr (hc p (h.prime p hp) hpy)]
  simp only [f, hp, ↓reduceIte]
  rw [ZMod.natCast_zmod_val]
  exact inv_mul_cancel_right₀ (cast_ne h hp t) _

/-- Increasing primes above `B` realizing all steps of the walk. -/
theorem choices (h : Walk B v) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∀ t, (s t).Prime ∧ ∀ p ∈ B, p < s t ∧
      (s t : ZMod p) * (v p t : ZMod p) = (v p (t+1) : ZMod p) := by
  choose pick hpick using step h
  let s : ℕ → ℕ := fun t => Nat.rec (pick 0 0) (fun t prev => pick (t+1) prev) t
  have hss (t : ℕ) : s (t+1) = pick (t+1) (s t) := rfl
  refine ⟨s, strictMono_nat_of_lt_succ fun t => ?_, fun t => ?_⟩
  · rw [hss]
    exact (hpick (t+1) (s t)).2.1
  · cases t with
    | zero => exact ⟨(hpick 0 0).1,(hpick 0 0).2.2⟩
    | succ t =>
      rw [hss]
      exact ⟨(hpick _ _).1,(hpick _ _).2.2⟩

private theorem not_dvd_prefix {s : ℕ → ℕ} (hs : StrictMono s) (hp : ∀ t, (s t).Prime)
    (t : ℕ) : ¬ s t ∣ ∏ u ∈ range t, s u := by
  intro hd
  obtain ⟨u,hu,hdu⟩ := (Prime.dvd_finsetProd_iff (hp t).prime _).mp hd
  have he := (Nat.prime_dvd_prime_iff_eq (hp t) (hp u)).mp hdu
  exact (mem_range.mp hu).ne (hs.injective he).symm

/-- The seed. It is one at `B`, makes each chosen prime divide its candidate, and
contains every other prime up to the last choice. -/
theorem seed (hB : ∀ p ∈ B, p.Prime) {s : ℕ → ℕ} (hs : StrictMono s)
    (hp : ∀ t, (s t).Prime) (hbs : ∀ p ∈ B, ∀ t, p < s t) (L : ℕ) :
    ∃ m : ℕ, 1 ≤ m ∧ Squarefree m ∧ (∀ p ∈ B, m ≡ 1 [MOD p]) ∧
      (∀ t < L, s t ∣ m * ∏ u ∈ range t, s u + 1) ∧
      ∀ r : ℕ, r.Prime → r ≤ s L → r ∉ B → (∀ t < L, r ≠ s t) → r ∣ m := by
  classical
  let D := (range (s L + 1)).filter fun r => r.Prime ∧ r ∉ B ∧ ∀ t < L, r ≠ s t
  let R := ∏ r ∈ D, r
  have hD {r : ℕ} : r ∈ D ↔ r ≤ s L ∧ r.Prime ∧ r ∉ B ∧ ∀ t < L, r ≠ s t := by
    simp [D]
  have hR {r : ℕ} (hr : r.Prime) (hn : r ∉ D) : ¬ r ∣ R := by
    intro hd
    obtain ⟨u,hu,hdu⟩ := (Prime.dvd_finsetProd_iff hr.prime _).mp hd
    have he := (Nat.prime_dvd_prime_iff_eq hr (hD.mp hu).2.1).mp hdu
    exact hn (he ▸ hu)
  have hBD {p : ℕ} (hpB : p ∈ B) : p ∉ D := fun hd => (hD.mp hd).2.2.1 hpB
  have hsD {t : ℕ} (ht : t < L) : s t ∉ D := fun hd => (hD.mp hd).2.2.2 t ht rfl
  have hidx {r : ℕ} (hr : ∃ t, t < L ∧ r = s t) {t : ℕ} (ht : r = s t) : hr.choose = t :=
    hs.injective (hr.choose_spec.2.symm.trans ht)
  let f (r : ℕ) : ℕ :=
    if r ∈ B then ((R : ZMod r)⁻¹).val
    else if hr : ∃ t, t < L ∧ r = s t then
      (-(((∏ u ∈ range hr.choose, s u : ℕ) : ZMod r))⁻¹ * (R : ZMod r)⁻¹).val
    else 1
  have hRne {r : ℕ} (hr : r.Prime) (hn : r ∉ D) : (R : ZMod r) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact hR hr hn
  have hNne (t : ℕ) : ((∏ u ∈ range t, s u : ℕ) : ZMod (s t)) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact not_dvd_prefix hs hp t
  have hu (r : ℕ) (hr : r.Prime) (_ : r ≤ s L) : ¬ r ∣ f r := by
    have := Fact.mk hr
    by_cases hb : r ∈ B
    · simp only [f, hb, ↓reduceIte]
      rw [← ZMod.natCast_eq_zero_iff, ZMod.natCast_zmod_val]
      exact inv_ne_zero (hRne hr (hBD hb))
    by_cases ht : ∃ t, t < L ∧ r = s t
    · obtain ⟨t,htL,rfl⟩ := ht
      have hex : ∃ u, u < L ∧ s t = s u := ⟨t,htL,rfl⟩
      simp only [f, hb, ↓reduceIte, hex, ↓reduceDIte]
      rw [← ZMod.natCast_eq_zero_iff, ZMod.natCast_zmod_val, hidx hex rfl]
      exact mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero (hNne t)))
        (inv_ne_zero (hRne hr (hsD htL)))
    · simp only [f, hb, ↓reduceIte, ht, ↓reduceDIte]
      exact fun hd => hr.one_lt.ne' (Nat.dvd_one.mp hd)
  obtain ⟨z,hz,hLz,hc⟩ := RecordSteering.prime_crt (s L) f hu
  have hzD : z ∉ D := fun hd => (not_le.mpr hLz) (hD.mp hd).1
  have hcop : R.Coprime z :=
    (Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hz).mpr (hR hz hzD)))
  refine ⟨R*z, ?_, ?_, ?_, ?_, ?_⟩
  · exact Nat.mul_pos (prod_pos fun r hr => (hD.mp hr).2.1.pos) hz.pos
  · rw [Nat.squarefree_mul hcop]
    refine ⟨?_, hz.squarefree⟩
    apply Finset.squarefree_prod_of_pairwise_isCoprime
    · intro a ha b hb hab
      exact Nat.coprime_iff_isRelPrime.mp
        ((Nat.coprime_primes (hD.mp ha).2.1 (hD.mp hb).2.1).mpr hab)
    · exact fun r hr => (hD.mp hr).2.1.squarefree
  · intro p hpB
    have := Fact.mk (hB p hpB)
    have hpL : p ≤ s L := (hbs p hpB L).le
    rw [← ZMod.natCast_eq_natCast_iff]
    push_cast
    rw [(ZMod.natCast_eq_natCast_iff z (f p) p).mpr (hc p (hB p hpB) hpL)]
    simp only [f, hpB, ↓reduceIte]
    rw [ZMod.natCast_zmod_val]
    exact mul_inv_cancel₀ (hRne (hB p hpB) (hBD hpB))
  · intro t ht
    have := Fact.mk (hp t)
    have hnb : s t ∉ B := fun hb => (hbs _ hb t).false
    have hex : ∃ u, u < L ∧ s t = s u := ⟨t,ht,rfl⟩
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    rw [(ZMod.natCast_eq_natCast_iff z (f (s t)) (s t)).mpr
      (hc (s t) (hp t) (hs.monotone ht.le))]
    simp only [f, hnb, ↓reduceIte, hex, ↓reduceDIte]
    rw [ZMod.natCast_zmod_val, hidx hex rfl]
    have h1 := hRne (hp t) (hsD ht)
    have h2 := hNne t
    push_cast at h2 ⊢
    field_simp
    ring
  · intro r hr hrL hrB hrs
    exact Dvd.dvd.mul_right (dvd_prod_of_mem _ (hD.mpr ⟨hrL,hr,hrB,hrs⟩)) z

/-- If each prescribed prime divides its candidate and no smaller prime does, the
greedy run from `m` makes exactly these choices. -/
theorem run {m L : ℕ} {s : ℕ → ℕ} (hp : ∀ t, (s t).Prime) (hm : 1 ≤ m)
    (hd : ∀ t < L, s t ∣ m * ∏ u ∈ range t, s u + 1)
    (hsmall : ∀ t < L, ∀ r : ℕ, r.Prime → r < s t →
      ¬ r ∣ m * ∏ u ∈ range t, s u + 1) :
    ∀ t ≤ L, genProd m t = m * ∏ u ∈ range t, s u := by
  intro t
  induction t with
  | zero => intro _; simp [genProd]
  | succ t ih =>
    intro ht
    have hlt : t < L := ht
    have hprod := ih hlt.le
    have hpos : 0 < m * ∏ u ∈ range t, s u :=
      Nat.mul_pos hm (prod_pos fun u _ => (hp u).pos)
    have hseq : genSeq m t = s t := by
      rw [genSeq_def, hprod]
      apply le_antisymm (Nat.minFac_le_of_dvd (hp t).two_le (hd t hlt))
      by_contra hc
      exact hsmall t hlt _ (Nat.minFac_prime (by omega)) (not_le.mp hc) (Nat.minFac_dvd _)
    rw [genProd_succ, hseq, hprod, prod_range_succ, mul_assoc]

/-- **Prescribed batch.** Some squarefree seed has a greedy run of length `L`
following the walk at every prime of `B`, with all choices above `B`. -/
theorem batch (h : Walk B v) (L : ℕ) :
    ∃ m : ℕ, 1 ≤ m ∧ Squarefree m ∧
      (∀ t ≤ L, ∀ p ∈ B, (genProd m t : ZMod p) = (v p t : ZMod p)) ∧
      ∀ t < L, ∀ p ∈ B, p < genSeq m t := by
  obtain ⟨s,hs,hsp⟩ := choices h
  have hp (t : ℕ) := (hsp t).1
  obtain ⟨m,hm,hsq,hone,hd,hrest⟩ := seed h.prime hs hp (fun p hpB t => ((hsp t).2 p hpB).1) L
  have hwalk {p : ℕ} (hpB : p ∈ B) (t : ℕ) :
      ((m * ∏ u ∈ range t, s u : ℕ) : ZMod p) = (v p t : ZMod p) := by
    induction t with
    | zero =>
      rw [prod_range_zero, mul_one]
      exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr ((hone p hpB).trans (h.start p hpB).symm)
    | succ t ih =>
      rw [prod_range_succ, ← mul_assoc, Nat.cast_mul, ih, mul_comm]
      exact ((hsp t).2 p hpB).2
  have hsmall (t : ℕ) (ht : t < L) (r : ℕ) (hr : r.Prime) (hrs : r < s t) :
      ¬ r ∣ m * ∏ u ∈ range t, s u + 1 := by
    intro hdv
    by_cases hb : r ∈ B
    · apply h.miss r hb t
      rw [← ZMod.natCast_eq_zero_iff] at hdv ⊢
      rw [Nat.cast_add, hwalk hb t] at hdv
      simpa using hdv
    have hone' : ¬ r ∣ 1 := fun hd1 => hr.one_lt.ne' (Nat.dvd_one.mp hd1)
    by_cases hx : ∃ u, u < L ∧ r = s u
    · obtain ⟨u,_,rfl⟩ := hx
      have hut : u < t := hs.lt_iff_lt.mp hrs
      exact hone' ((Nat.dvd_add_right (Dvd.dvd.mul_left
        (dvd_prod_of_mem _ (mem_range.mpr hut)) m)).mp hdv)
    · have hrm : r ∣ m := hrest r hr (hrs.le.trans (hs.monotone ht.le)) hb
        fun u hu he => hx ⟨u,hu,he⟩
      exact hone' ((Nat.dvd_add_right (Dvd.dvd.mul_right hrm _)).mp hdv)
  have hprod := run hp hm hd hsmall
  refine ⟨m,hm,hsq,fun t ht p hpB => ?_,fun t ht p hpB => ?_⟩
  · rw [hprod t ht]
    exact hwalk hpB t
  · have hseq : genSeq m t = s t := by
      have h1 := hprod (t+1) ht
      rw [genProd_succ, hprod t ht.le, prod_range_succ, ← mul_assoc] at h1
      exact Nat.eq_of_mul_eq_mul_left
        (Nat.mul_pos hm (prod_pos fun u _ => (hp u).pos)) h1
    rw [hseq]
    exact ((hsp t).2 p hpB).1

/-- **No movement.** A greedy batch whose products are all one at every prime of
`B`. Every pair of stages is a return at every one of these primes. -/
theorem frozen (hB : ∀ p ∈ B, p.Prime ∧ p ≠ 2) (L : ℕ) :
    ∃ m : ℕ, 1 ≤ m ∧ Squarefree m ∧ (∀ t ≤ L, ∀ p ∈ B, genProd m t ≡ 1 [MOD p]) ∧
      ∀ t < L, ∀ p ∈ B, p < genSeq m t := by
  have hw : Walk B (fun _ _ => 1) := by
    refine ⟨fun p hp => (hB p hp).1, fun _ _ => rfl, fun p hp _ hd => ?_, fun p hp _ hd => ?_⟩
    · exact (hB p hp).1.one_lt.ne' (Nat.dvd_one.mp hd)
    · exact (hB p hp).2 ((Nat.prime_dvd_prime_iff_eq (hB p hp).1 Nat.prime_two).mp hd)
  obtain ⟨m,hm,hsq,hv,hg⟩ := batch hw L
  refine ⟨m,hm,hsq,fun t ht p hp => ?_,hg⟩
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mp (hv t ht p hp)

/-- **Maximal movement without a hit.** A greedy batch whose products cycle through
every unit other than `-1` at every prime of `B`. Two stages agree at `p` only if
their indices agree modulo `p - 2`. -/
theorem spread (hB : ∀ p ∈ B, p.Prime ∧ p ≠ 2) (L : ℕ) :
    ∃ m : ℕ, 1 ≤ m ∧ Squarefree m ∧
      (∀ t ≤ L, ∀ p ∈ B, genProd m t ≡ 1 + t % (p-2) [MOD p]) ∧
      (∀ t < L, ∀ p ∈ B, p < genSeq m t) ∧
      ∀ a ≤ L, ∀ b ≤ L, ∀ p ∈ B, genProd m a ≡ genProd m b [MOD p] →
        a % (p-2) = b % (p-2) := by
  have h3 {p : ℕ} (hp : p ∈ B) : 3 ≤ p := by
    have h2 := (hB p hp).1.two_le
    have hne := (hB p hp).2
    omega
  have hlt {p : ℕ} (hp : p ∈ B) (t : ℕ) : t % (p-2) < p-2 :=
    Nat.mod_lt _ (by have := h3 hp; omega)
  have hw : Walk B (fun p t => 1 + t % (p-2)) := by
    refine ⟨fun p hp => (hB p hp).1, fun p hp => ?_, fun p hp t hd => ?_, fun p hp t hd => ?_⟩
    · simpa using Nat.ModEq.refl 1
    · have := hlt hp t
      exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) hd
    · have := hlt hp t
      exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) hd
  obtain ⟨m,hm,hsq,hv,hg⟩ := batch hw L
  have hmod (t : ℕ) (ht : t ≤ L) (p : ℕ) (hp : p ∈ B) :
      genProd m t ≡ 1 + t % (p-2) [MOD p] :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mp (hv t ht p hp)
  refine ⟨m,hm,hsq,hmod,hg,fun a ha b hb p hp hab => ?_⟩
  have he := ((hmod a ha p hp).symm.trans (hab.trans (hmod b hb p hp)))
  have h1 := hlt hp a
  have h2 := hlt hp b
  have := Nat.ModEq.eq_of_lt_of_lt he (by omega) (by omega)
  omega

end SeedBatch
