import EM.Population.CubicDescent

/-!
# Counting distinct prime divisors of an autonomous tower

The height cutoff counts primes, including small divisors of terms beyond
the cutoff. Each positive level with a failed cubic test contributes at
least one additional prime once its term is within range. No distribution
of the original starting residues is assumed.
-/

open Finset Mullin AutonomousBranch SylvesterTower BackwardLevels CubicDescent

namespace TowerHits

open scoped Classical

/-- Starting residues that reach -1 at the given level. -/
noncomputable def level (q k : ℕ) [NeZero q] : Finset (ZMod q) :=
  univ.filter (fun x => sylvWalk^[k] x = -1)

/-- The residues where the cubic test certifies distinct factors. -/
noncomputable def rejected (q k : ℕ) [NeZero q] : Finset (ZMod q) :=
  univ.filter (Rejects q k)

/-- All but at most one residue, and at least half the level. This
includes the case where the level has only a single (double) root. -/
theorem level_count (q k : ℕ) [NeZero q] (hq : q.Prime) (hk : 0 < k) :
    #(level q k) ≤ #(rejected q k) + 1 ∧ #(level q k) ≤ 2 * #(rejected q k) := by
  by_cases h : ∃ x, Passes q k x
  · obtain ⟨x,hx⟩ := h
    have hs : level q k ⊆ insert x (rejected q k) := by
      intro y hy
      rcases eq_or_ne y x with h|h
      · exact mem_insert.mpr (.inl h)
      exact mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _,
        (mem_filter.mp hy).2,fun hp => h (hp.unique hq hx)⟩)
    have hle := (card_le_card hs).trans (card_insert_le _ _)
    have hp : (rejected q k).Nonempty := by
      obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
      exact ⟨_,mem_filter.mpr ⟨mem_univ _,hx.reflect⟩⟩
    exact ⟨hle,by have := card_pos.mpr hp; omega⟩
  have hs : level q k ⊆ rejected q k := fun x hx =>
    mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2,fun hp => h ⟨x,hp⟩⟩
  have := card_le_card hs
  omega

/-- All primes through X dividing any iterate, with a fixed accumulator a. -/
noncomputable def hits (a X : ℕ) : Finset ℕ :=
  (range (X+1)).filter fun q => q.Prime ∧ ∃ k : ℕ, sylvWalk^[k] (a:ZMod q) = -1

/-- Levels that have a certificate, counted once even with many witnesses. -/
noncomputable def extra (a K : ℕ) : Finset ℕ :=
  (range K).filter fun k => 0 < k ∧ ∃ q : ℕ, q.Prime ∧ Rejects q k (a:ZMod q)

theorem mem_hits {a X q : ℕ} : q ∈ hits a X ↔
    q ≤ X ∧ q.Prime ∧ ∃ k : ℕ, q ∣ tower (a+1) k := by
  simp only [hits,mem_filter,mem_range,Nat.lt_succ_iff]
  refine and_congr_right fun _ => and_congr_right fun _ => exists_congr fun k => ?_
  rw [tower_eq,← ZMod.natCast_eq_zero_iff,Nat.cast_add,Nat.cast_one,cast_acc,
    eq_neg_iff_add_eq_zero]

theorem tower_strict {a : ℕ} (ha : 0 < a) : StrictMono (tower (a+1)) := by
  apply strictMono_nat_of_lt_succ
  intro k
  have ht := BackwardOrbit.two_le_tower (show 2 ≤ a+1 by omega) k
  rw [tower_succ]
  have := Nat.mul_le_mul_left (tower (a+1) k) (show 1 ≤ tower (a+1) k - 1 by omega)
  omega

theorem hit_unique {a q i j : ℕ} (hq : q.Prime)
    (hi : q ∣ tower (a+1) i) (hj : q ∣ tower (a+1) j) : i = j := by
  let : Fact q.Prime := ⟨hq⟩
  rw [tower_eq,← ZMod.natCast_eq_zero_iff,Nat.cast_add,Nat.cast_one,cast_acc,
    ← eq_neg_iff_add_eq_zero] at hi hj
  exact death_level_unique hi hj

private theorem prefix_count {a K X : ℕ} (hX : ∀ i < K, tower (a+1) i ≤ X) :
    ∑ i ∈ range K, (tower (a+1) i).primeFactors.card ≤ #(hits a X) := by
  let s (i : ℕ) := (tower (a+1) i).primeFactors
  have hdis : (range K : Set ℕ).PairwiseDisjoint s := by
    intro i _ j _ hne
    refine disjoint_left.mpr fun q hi hj => ?_
    obtain ⟨hq,hi,_⟩ := Nat.mem_primeFactors.mp hi
    exact hne (hit_unique hq hi (Nat.mem_primeFactors.mp hj).2.1)
  rw [← card_biUnion hdis]
  apply card_le_card
  intro q hq
  obtain ⟨i,hi,h⟩ := mem_biUnion.mp hq
  obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp h
  exact mem_hits.mpr ⟨(Nat.le_of_mem_primeFactors h).trans (hX i (mem_range.mp hi)),
    hp,i,hd⟩

/-- At height X, each rejected level among the first K terms contributes
a prime above the guaranteed count of K distinct prime divisors. -/
theorem count (hc : CubicInput) {a K X : ℕ} (ha : SingleThree a)
    (hX : ∀ i < K, tower (a+1) i ≤ X) :
    K + #(extra a K) ≤ #(hits a X) := by
  have ha' : 0 < a := by have := ha.2; omega
  let P (i : ℕ) := 0 < i ∧ ∃ q : ℕ, q.Prime ∧ Rejects q i (a:ZMod q)
  have he : K + #(extra a K) = ∑ i ∈ range K, (1 + if P i then 1 else 0 : ℕ) := by
    rw [sum_add_distrib,sum_boole,sum_const,card_range,smul_eq_mul,mul_one,Nat.cast_id]
    rfl
  rw [he]
  refine (sum_le_sum ?_).trans (prefix_count hX)
  intro i _
  split_ifs with h
  · obtain ⟨hi,q,hq,hr⟩ := h
    exact one_lt_card_iff_nontrivial.mpr (hr.two_primes hc ha hq hi)
  rw [add_zero]
  exact card_pos.mpr (Nat.nonempty_primeFactors.mpr
    (BackwardOrbit.two_le_tower (by omega) _))

/-- The lower bound without the extra term does not require reciprocity. -/
theorem baseline {a K X : ℕ} (ha : 0 < a) (hX : ∀ i < K, tower (a+1) i ≤ X) :
    K ≤ #(hits a X) := by
  apply le_trans _ (prefix_count hX)
  simpa only [sum_const,card_range,smul_eq_mul,mul_one] using
    (sum_le_sum (s := range K) (f := fun _ => 1)
      (g := fun i => (tower (a+1) i).primeFactors.card)
      fun i _ => card_pos.mpr (Nat.nonempty_primeFactors.mpr
        (BackwardOrbit.two_le_tower (by omega) i)))

/-- Counting just below the next term is exact for detecting a departure
from perpetual primality. The count includes later primes that hit early
in the height range. -/
theorem excess_iff {a : ℕ} (ha : 0 < a) :
    (∃ k : ℕ, k < #(hits a (tower (a+1) k - 1))) ↔
      ∃ k : ℕ, ¬(tower (a+1) k).Prime := by
  have hm := tower_strict ha
  constructor
  · rintro ⟨k,hk⟩
    by_contra! h
    have hs : hits a (tower (a+1) k-1) ⊆ (range k).image (tower (a+1)) := by
      intro q hq
      obtain ⟨hle,hp,i,hd⟩ := mem_hits.mp hq
      have he := (Nat.prime_dvd_prime_iff_eq hp (h i)).mp hd
      have ht := BackwardOrbit.two_le_tower (show 2 ≤ a+1 by omega) k
      exact mem_image.mpr ⟨i,mem_range.mpr (hm.lt_iff_lt.mp (by omega)),he.symm⟩
    have hle := (card_le_card hs).trans card_image_le
    rw [card_range] at hle
    omega
  rintro ⟨k,hk⟩
  let t := tower (a+1) k
  have ht : 2 ≤ t := BackwardOrbit.two_le_tower (by omega) _
  let q := t.minFac
  have hq : q.Prime := Nat.minFac_prime (by omega : t ≠ 1)
  have hd : q ∣ t := Nat.minFac_dvd _
  have hlt : q < t := lt_of_le_of_ne (Nat.le_of_dvd (by omega) hd)
    (fun he => hk (show t.Prime from he ▸ hq))
  have hX (i : ℕ) (hi : i < k) : tower (a+1) i ≤ t-1 := Nat.le_sub_one_of_lt (hm hi)
  let s := (range k).biUnion fun i => (tower (a+1) i).primeFactors
  have hmem : s ⊆ hits a (t-1) := by
    intro p hp
    obtain ⟨i,hi,hp⟩ := mem_biUnion.mp hp
    obtain ⟨hp',hd',_⟩ := Nat.mem_primeFactors.mp hp
    exact mem_hits.mpr ⟨(Nat.le_of_mem_primeFactors hp).trans (hX i (mem_range.mp hi)),
      hp',i,hd'⟩
  have hnot : q ∉ s := by
    intro hu
    obtain ⟨i,hi,hp⟩ := mem_biUnion.mp hu
    exact (mem_range.mp hi).ne (hit_unique hq (Nat.mem_primeFactors.mp hp).2.1 hd)
  have hle : k ≤ #s := by
    let f (i : ℕ) := (tower (a+1) i).minFac
    have hi : Function.Injective f := by
      intro i j he
      have hu := BackwardOrbit.two_le_tower (show 2 ≤ a+1 by omega) i
      exact hit_unique (Nat.minFac_prime (by omega : tower (a+1) i ≠ 1))
        (Nat.minFac_dvd _) (show f i ∣ tower (a+1) j from he.symm ▸ Nat.minFac_dvd _)
    have hs : (range k).image f ⊆ s := by
      intro r hr
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hr
      have hu := BackwardOrbit.two_le_tower (show 2 ≤ a+1 by omega) i
      exact mem_biUnion.mpr ⟨i,hi,Nat.mem_primeFactors.mpr
        ⟨Nat.minFac_prime (by omega),Nat.minFac_dvd _,by omega⟩⟩
    simpa [card_image_of_injective _ hi] using card_le_card hs
  have hsub : insert q s ⊆ hits a (t-1) := insert_subset
    (mem_hits.mpr ⟨by omega,hq,k,hd⟩) hmem
  have hcard := card_le_card hsub
  rw [card_insert_of_notMem hnot] at hcard
  exact ⟨k,lt_of_lt_of_le (Nat.lt_succ_of_le hle) hcard⟩

/-- The composite floor as a strict improvement over the exact count
on a prime tail. No external input is needed for this equivalence. -/
theorem composite_iff_excess :
    InfinitelyManyComposite ↔
      ∀ n : ℕ, ∃ k : ℕ, k < #(hits (prod n) (tower (prod n+1) k-1)) := by
  rw [infinitelyManyComposite_iff_tower_composite]
  exact forall_congr' fun n => (excess_iff (show 0 < prod n by have := prod_ge_two n; omega)).symm

/-- On a consecutive prime run, any positive R containing the prime
support used by the joint radical inequality already exceeds the
product of the heights, with a factor of the starting accumulator to
spare. This comparison holds before allowing an exceptional polynomial. -/
theorem radical_slack {n K R : ℕ} (hK : 0 < K) (hR : 0 < R)
    (hprime : ∀ i < K, (prod (n+i)+1).Prime)
    (hs : ∀ i < K, ∀ p : ℕ, p.Prime → p ∣ prod (n+i) * (prod (n+i)+1) → p ∣ R) :
    prod n * ∏ i ∈ range K, prod (n+i) < R := by
  have he (i : ℕ) (hi : i < K) : prod (n+i+1) = prod (n+i)*(prod (n+i)+1) := by
    rw [prod_succ,seq_succ,euclid_minFac_self_of_prime (hprime i hi)]
  have hb (j : ℕ) (hj : j ≤ K) :
      prod n * ∏ i ∈ range j, prod (n+i) ≤ prod (n+j) := by
    induction j with
    | zero => simp
    | succ i ih =>
      rw [prod_range_succ,← mul_assoc,← Nat.add_assoc,he i (by omega)]
      exact Nat.mul_le_mul (ih (by omega)) (Nat.le_succ _)
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hK.ne'
  have hl : prod (n+i+1) ∣ R := by
    rw [← Nat.prod_primeFactors_of_squarefree (prod_squarefree (n+i+1))]
    refine (prod_dvd_prod_of_subset _ R.primeFactors id ?_).trans (Nat.prod_primeFactors_dvd R)
    intro p hp
    obtain ⟨hp,hd,-⟩ := Nat.mem_primeFactors.mp hp
    rw [he i (by omega)] at hd
    exact Nat.mem_primeFactors.mpr ⟨hp,hs i (by omega) p hp hd,hR.ne'⟩
  apply lt_of_lt_of_le _ (Nat.le_of_dvd hR hl)
  rw [prod_range_succ,← mul_assoc,he i (by omega)]
  have hpos : 0 < prod (n+i) := by have := prod_ge_two (n+i); omega
  exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (hb i (by omega)))
    (Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) hpos)

end TowerHits
