import EM.Population.EuclidPatterns
import EM.Population.GeometricIndex

/-!
# An additional finite test for geometric lengths

Require all Euclid numbers up to the square root of the candidate prime
to be d-th roots of unity. This preserves the exact test at multiples
of p-1. At every fixed even index it gives a linear bound in the length
cutoff, uniformly in the chosen prefix.
-/

open Finset Mullin EuclidPatterns EuclidRadical QuadraticPattern
open scoped Classical NumberTheorySymbols

namespace GeometricScreen

/-- An early Euclid number in this test is automatically nonzero modulo p. -/
def Pass (d p : ℕ) : Prop :=
  ∀ i ∈ range p, (prod i+1)^2 ≤ p → ((prod i+1 : ℕ) : ZMod p)^d = 1

theorem automatic {p d : ℕ} (hp : p.Prime) (hm : p-1 ∣ d) : Pass d p := by
  have : Fact p.Prime := ⟨hp⟩
  intro i _ hi
  have hn : ((prod i+1 : ℕ) : ZMod p) ≠ 0 := by
    intro hz
    have hu := Nat.le_of_dvd (Nat.succ_pos _) ((ZMod.natCast_eq_zero_iff _ _).mp hz)
    nlinarith [prod_ge_two i]
  obtain ⟨k,rfl⟩ := hm
  rw [pow_mul,ZMod.pow_card_sub_one_eq_one hn,one_pow]

theorem even_signs {p d m : ℕ} (hp : p.Prime)
    (he : 2*m*Nat.gcd d (p-1) = p-1) (hs : Pass d p) : Matches (fun _ => 1) p := by
  have h2 : p ≠ 2 := by rw [mul_assoc] at he; omega
  have hi : Nat.gcd d (p-1) ∣ (p-1)/2 := by
    rw [mul_assoc] at he
    exact ⟨m,by rw [mul_comm]; omega⟩
  refine ⟨hp,h2,fun i h => ?_⟩
  have ht : i < p := by
    have hh : i ≤ prod i := prod_strictMono.id_le i
    exact (Nat.lt_succ_of_le hh).trans_le ((Nat.le_self_pow (by decide : 2 ≠ 0) _).trans h)
  exact GeometricIndex.symbol_one hp h2 (hs i (mem_range.mpr ht) h) hi

/-- For any family of primes passing the test at index 2m, the total
number of occurrences through D is at most K m D with an absolute K. -/
theorem counted (hj : JointBound) (hb : ∃ C B : ℝ, 0 < C ∧ 1 < B ∧ BrunTitchmarsh C B) :
    ∃ K : ℝ, ∀ (m D : ℕ) (F : ℕ → Finset ℕ), 0 < m →
      (∀ d ∈ Ioc 0 D, ∀ p ∈ F d, p.Prime ∧ 2*m*Nat.gcd d (p-1) = p-1 ∧ Pass d p) →
      (∑ d ∈ Ioc 0 D, ((F d).card : ℝ)) ≤ K * m * D := by
  obtain ⟨K,hK⟩ := bounded hj hb
  refine ⟨4*K,?_⟩
  intro m D F hm hf
  let T := (Ioc 0 D).biUnion F
  have ht (p : ℕ) (hp : p ∈ T) : Matches (fun _ => 1) p ∧ 2*m ∣ p-1 := by
    obtain ⟨d,hd,hp'⟩ := mem_biUnion.mp hp
    obtain ⟨hp0,he,hs⟩ := hf d hd p hp'
    exact ⟨even_signs hp0 he hs,_,he.symm⟩
  have hr := hK (fun _ _ => 1) T (fun p hp => (ht p hp).1)
  have heq : ∑ d ∈ Ioc 0 D, ((F d).card : ℝ) =
      ∑ p ∈ T, (((Ioc 0 D).filter (fun d => p ∈ F d)).card : ℝ) := by
    have hsub (d : ℕ) (hd : d ∈ Ioc 0 D) : T.filter (fun p => p ∈ F d) = F d := by
      ext p
      exact mem_filter.trans ⟨And.right,fun h => ⟨mem_biUnion.mpr ⟨d,hd,h⟩,h⟩⟩
    rw [← Nat.cast_sum, ← Nat.cast_sum]
    congr 1
    calc
      _ = ∑ d ∈ Ioc 0 D, (T.filter fun p => p ∈ F d).card :=
        sum_congr rfl fun d hd => by rw [hsub d hd]
      _ = _ := by simp_rw [card_filter]; rw [sum_comm]
  rw [heq]
  calc
    _ ≤ ∑ p ∈ T, (4*(m:ℝ)*D) * (1/p) := by
      apply sum_le_sum
      intro p hp
      obtain ⟨hp0,hdvd⟩ := ht p hp
      have hp2 := hp0.1.two_le
      let g := (p-1)/(2*m)
      have hg : g * (2*m) = p-1 := Nat.div_mul_cancel hdvd
      have hlo : p ≤ g * (4*m) := by nlinarith [show p-1+1 = p by omega]
      have hu : (Ioc 0 D).filter (fun d => p ∈ F d) ⊆ (Ioc 0 D).filter (g ∣ ·) := by
        intro d hd
        obtain ⟨hi,hp'⟩ := mem_filter.mp hd
        have hg' : g = Nat.gcd d (p-1) :=
          Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2*m)
            ((mul_comm _ _).trans (hg.trans (hf d hi p hp').2.1.symm))
        exact mem_filter.mpr ⟨hi,hg' ▸ Nat.gcd_dvd_left _ _⟩
      have hc := card_le_card hu
      rw [Nat.Ioc_filter_dvd_card_eq_div] at hc
      have hv : ((Ioc 0 D).filter (fun d => p ∈ F d)).card * p ≤ 4*m*D := by
        refine (Nat.mul_le_mul hc hlo).trans ?_
        rw [← mul_assoc, mul_comm (4*m)]
        exact Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
      rw [mul_one_div,le_div_iff₀ (by exact_mod_cast hp0.1.pos)]
      exact_mod_cast hv
    _ = (4*(m:ℝ)*D) * ∑ p ∈ T, (1:ℝ)/p := (mul_sum ..).symm
    _ ≤ 4*K*m*D := by
      linarith only [mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ 4*(m:ℝ)*D)]

open HeadDynamics GeometricDivisors MullinGroup

/-- Add the finite test to the original adjacent-pair sieve. -/
noncomputable def screened (d t : ℕ) := (remaining d t).filter (Pass d)

/-- At every forced length the extra test retains exactly the same primes. -/
theorem exact_at_multiples {p d t : ℕ} (hp : p.Prime) (hd : 0 < d) (hm : p-1 ∣ d) :
    p ∈ screened d t ↔ ¬ InBag (t+1) p := by
  rw [screened,mem_filter,GeometricDivisors.exact_at_multiples hp hd hm,
    and_iff_left (automatic hp hm)]

noncomputable def atIndex (e d t : ℕ) :=
  (screened d t).filter (fun p => e * Nat.gcd d (p-1) = p-1)

/-- This includes the index-two case m = 1. No lower bound is
needed on the length s d of the prefix of adjacent pairs. -/
theorem even_cost (hj : JointBound) (hb : ∃ C B : ℝ, 0 < C ∧ 1 < B ∧ BrunTitchmarsh C B) :
    ∃ K : ℝ, ∀ (m D : ℕ) (s : ℕ → ℕ), 0 < m →
      (∑ d ∈ Ioc 0 D, ((atIndex (2*m) d (s d)).card : ℝ)) ≤ K * m * D := by
  obtain ⟨K,hK⟩ := counted hj hb
  refine ⟨K,fun m D s hm => hK m D (fun d => atIndex (2*m) d (s d)) hm ?_⟩
  intro d hd p hp
  obtain ⟨hs,he⟩ := mem_filter.mp hp
  obtain ⟨hr,ht⟩ := mem_filter.mp hs
  exact ⟨((mem_remaining (mem_Ioc.mp hd).1).mp hr).1,he,ht⟩

noncomputable def total (D : ℕ) (s : ℕ → ℕ) :=
  ∑ d ∈ Ioc 0 D, (screened d (s d)).card

theorem missed_lower {F : Finset ℕ} (hm : (↑F : Set ℕ) ⊆ MissingPrimes)
    (D : ℕ) (s : ℕ → ℕ) : budget D F ≤ total D s := by
  unfold budget total
  simp_rw [← Nat.Ioc_filter_dvd_card_eq_div,card_filter]
  rw [sum_comm]
  apply sum_le_sum
  intro d hd
  rw [← card_filter]
  apply card_le_card
  intro p h
  obtain ⟨hf,hh⟩ := mem_filter.mp h
  exact (exact_at_multiples (hm hf).1 (mem_Ioc.mp hd).1 hh).mpr
    (fun ⟨i,_,he⟩ => (hm hf).2 i he)

/-- The screened count still gives an equivalent criterion for Mullin. -/
theorem mullin_iff : MullinConjecture ↔ ∀ C : ℝ, 0 < C → ∀ D₀ : ℕ,
    ∃ D ≥ D₀, ∃ s : ℕ → ℕ, (total D s : ℝ) ≤ C*D := by
  constructor
  · intro hm C hC D₀
    obtain ⟨D,hD,s,hs⟩ := GeometricDivisors.mullin_iff_mean.mp hm C hC D₀
    refine ⟨D,hD,s,le_trans (Nat.cast_le.mpr ?_) hs⟩
    exact sum_le_sum fun _ _ => card_le_card (filter_subset _ _)
  intro h q hq
  have hp := (isPrime_iff_natPrime _).mp hq
  by_contra! hmiss
  have hf : (↑({q} : Finset ℕ) : Set ℕ) ⊆ MissingPrimes := by
    simpa using (show q ∈ MissingPrimes from ⟨hp,hmiss⟩)
  have hp2 := hp.two_le
  have hpos : (0 : ℝ) < ((q-1:ℕ):ℝ) := by exact_mod_cast (show 0 < q-1 by omega)
  obtain ⟨D,hD,s,hs⟩ := h (1/(2*((q-1:ℕ):ℝ))) (by positivity) (q-1)
  have hb := missed_lower hf D s
  rw [budget,sum_singleton] at hb
  have hh : D < 2*(q-1)*total D s := by
    have hu := Nat.lt_mul_div_succ D (show 0 < q-1 by omega)
    have ht : 1 ≤ D/(q-1) := (Nat.le_div_iff_mul_le (by omega)).mpr (by simpa using hD)
    nlinarith [Nat.mul_le_mul_left (q-1) (show D/(q-1)+1 ≤ 2*total D s by omega)]
  have he : (D : ℝ) < 2*((q-1:ℕ):ℝ)*total D s := by exact_mod_cast hh
  rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ (by positivity)] at hs
  linarith

end GeometricScreen
