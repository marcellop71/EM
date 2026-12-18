"""Emit a single Lean file for PF1. Run from the EM root, see pf1_tensor_2026-12-18.md.

The two projects pin different versions of Lean. Use the actual EM definitions
and selected proof blocks in the OpenAI environment, with no imported EM oleans.
"""

from pathlib import Path

HERE = Path(__file__).resolve().parent
EM = HERE.parents[1] / "EM"


def emit(file, start, stop=None):
    text = (EM / (file + ".lean")).read_text()
    i = text.index(start)
    j = text.index(stop, i) if stop else len(text)
    print(f"\n-- EM/{file}.lean")
    print(text[i:j].rstrip())


def population(file, start, stop):
    emit("Population/" + file, start, stop)


pf = (HERE / "PF1SpectralGap.lean").read_text()
imports, body = pf.split("/-!", 1)
print(imports)
print("""import OAI.NumberTheory.ABC.Main
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.NumberTheory.Multiplicity
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.IntervalCases
""")
print("/-!" + body)
print("end")  # noncomputable section in PF1SpectralGap
emit("Core/Euclid", "namespace Euclid")
emit("Core/Defs", "namespace Mullin")
emit("Group/Core", "open Mullin Euclid", "end Mullin\n")
print("end Mullin\nopen MullinGroup")
population("ClassInfinitude", "namespace EuclidClasses", "/-- `E_n ≡ 1")
print("end EuclidClasses\nnamespace QuadraticStep")
population("QuadraticStep", "theorem seq_succ_dvd_euclid", "theorem seq_succ_pos")
print("""end QuadraticStep
theorem seq_succ_coprime_prod (n : ℕ) : Nat.Coprime (seq (n + 1)) (prod n) :=
  (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)).symm.of_dvd_left
    (QuadraticStep.seq_succ_dvd_euclid n)
""")
population("WeakErgodicity", "theorem prod_squarefree", "end SquarefreeAccumulator")
print("namespace HeadDynamics")
population("HeadDynamics", "theorem prod_dvd_prod_of_le", "open AutonomousBranch")
print("end HeadDynamics\nnamespace AutonomousBranch")
population("AutonomousBranch", "theorem euclid_minFac_self_of_prime", "/-- Under")
print("end AutonomousBranch\nnamespace SylvesterTower")
population("SylvesterTower", "theorem prod_one ", "/-- The accumulator took")
print("end SylvesterTower")
population("PowerPredecessor", "open Finset Mullin", "/-- The exponent is an actual")
population("PowerPredecessor", "/-- Every earlier prime-power selection", "/-- A proper power at a large")
emit("Population/PowerPredecessor", "/-- The selected prime is 1 modulo q")
population("GeometricOrders", "open Finset Mullin", "open GeometricCore")
print("end GeometricOrders")
emit("Population/GeometricSieve", "open Finset")
population("GeometricOverlap", "open Finset Mullin", "/-- The surviving primes")
print("end GeometricOverlap")
gap = (HERE / "DihedralGap.lean").read_text()
print(gap[gap.index("open Mullin EuclidClasses"):])
print("""
namespace Joint
open DihedralGap

theorem input : SpectralGap := OAI.NumberTheory.Beal.Cyclic.MullinGap.gap

theorem pair (n : ℕ) : CertifiedPrefix.Low 7 n ∨ CertifiedPrefix.Low 7 (n+1) :=
  every_pair OAI.NumberTheory.Beal.Cyclic.MullinGap.seven_gap n

theorem low_order {n b a : ℕ} (ha : 2 ≤ a) (he : prod n + 1 = b^a) :
    ∃ r : ℕ, r.Prime ∧ r ∣ prod (n+1)+1 ∧ ¬ r^4 ∣ prod (n+1)+1 := by
  obtain ⟨c,ℓ,hl,h⟩ := prime_exponent ha he
  exact low_order_next input hl h

theorem before {n d m : ℕ} (hm : 2 ≤ m) (hf : prod (n+1) + 1 = d^m) :
    (prod n + 1).primeFactors.Nontrivial := by
  obtain ⟨c,ℓ,hl,h⟩ := prime_exponent hm hf
  exact branch_before input hl h

theorem separated {n b d a m : ℕ} (ha : 2 ≤ a) (hm : 2 ≤ m)
    (he : prod n + 1 = b^a) (hf : prod (n+1) + 1 = d^m) : False := by
  obtain ⟨c,ℓ,hl,h⟩ := prime_exponent ha he
  obtain ⟨e,j,hj,h'⟩ := prime_exponent hm hf
  exact no_adjacent input hl hj h h'

open PairRadical CertifiedPrefix

theorem abc_input : ABC := OAI.NumberTheory.ABC.abc

theorem radical_lower (k : ℕ) : ∃ N : ℕ, ∀ n ≥ N,
    (prod n + 1)^k < (rad (prod n + 1) * rad (prod (n+1) + 1))^(k+2) :=
  large_pair abc_input k

theorem adjacent_simple : ∃ N : ℕ, ∀ n ≥ N,
    (¬ Low 3 n → prod n+1 < simplePart (prod (n+1)+1)^7) ∧
    (¬ Low 3 (n+1) → prod n+1 < simplePart (prod n+1)^7) :=
  neighbours abc_input

theorem eventual_pair : ∃ N : ℕ, ∀ n ≥ N, Low 3 n ∨ Low 3 (n+1) :=
  late_pair abc_input

theorem discarded : ∃ N : ℕ, ∀ n ≥ N, ¬ Low 8 (n+1) → prod n+1 < passed n ^ 2 :=
  passed_before abc_input

theorem choice : ∃ N : ℕ, ∀ n ≥ N, ∀ b ℓ : ℕ, ℓ.Prime →
    prod (n+1)+1 = b^ℓ → passed n ^ 5 ≤ (prod n+1)^4 →
    Squarefree (prod n+1) ∧ PowerPredecessor.Choice ℓ n :=
  choice_before abc_input

open GeometricOrders

theorem fresh_mass : ∃ N : ℕ, ∀ n ≥ N, ∀ q : ℕ, 5 ≤ q → ∀ k m : ℕ, 0 < m →
    (prod n + 1)^(m*q^(k+1)) ≤ (∏ r ∈ fresh n q k m, r)^5 :=
  PairRadical.fresh_mass abc_input

theorem layers : ∃ N : ℕ, ∀ n ≥ N, ∀ q : ℕ, 5 ≤ q → q.Prime → (∀ i, ¬ q ∣ prod i) →
    ∀ k m : ℕ, 0 < m → (∃ i > n, seq (i+1) ∈ fresh n q k m ∧
        prod (i+1) ≡ prod i [MOD q^(k+1)] ∧ PowerPredecessor.Choice q i) ∨
      ((prod n + 1)^(m*q^(k+1)) ≤ (∏ r ∈ fresh n q k m, r)^5 ∧
        ∀ r ∈ fresh n q k m, ∀ j, seq j ≠ r) :=
  PairRadical.layers abc_input

theorem many : ∃ N : ℕ, ∀ n ≥ N, ∀ q : ℕ, 5 ≤ q → q.Prime →
    ∀ k D : ℕ, 0 < D → D+1 ≤ 10 * (pool n q k D).card :=
  PairRadical.many abc_input

theorem separated_lengths : ∃ N : ℕ, ∀ n ≥ N, ∀ t : ℕ, 2 ≤ t →
    (GeometricOverlap.exceptions n t).card ≤ 960*t :=
  PairRadical.separated_lengths abc_input

#print axioms separated_lengths
#print axioms GeometricOverlap.shared_bound
#print axioms many
#print axioms GeometricOrders.pool_spec
#print axioms fresh_mass
#print axioms layers
#print axioms GeometricOrders.full_order
#print axioms GeometricOrders.disjoint
#print axioms choice
#print axioms discarded
#print axioms radical_lower
#print axioms adjacent_simple
#print axioms eventual_pair
#print axioms low_order
#print axioms before
#print axioms separated
#print axioms pair
end Joint
""")
