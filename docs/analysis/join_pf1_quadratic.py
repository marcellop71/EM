"""Emit one Lean file for PF1 that discharges the Brun–Titchmarsh input of
EM/Population/QuadraticConfinement.lean against the OpenAI proof.

Run from the EM root, see quadratic_confinement_2026-12-18.md. The two
projects pin different versions of Lean, so the EM sources are compiled
again in the OpenAI environment and no EM oleans are imported.
"""

from pathlib import Path

EM = Path(__file__).resolve().parents[2] / "EM"


def emit(file, start=None, stop=None):
    text = (EM / (file + ".lean")).read_text()
    i = text.index(start) if start else 0
    j = text.index(stop, i) if stop else len(text)
    print(f"\n-- EM/{file}.lean")
    print(text[i:j].rstrip())


print("""import OAI.NumberTheory.Jacobsthal.Sieve.PrimeFibreBrunBound
import Mathlib
""")
emit("Population/QuadraticPattern", "/-!")
emit("Core/Euclid", "namespace Euclid")
emit("Core/Defs", "namespace Mullin")
emit("Group/Core", "open Mullin Euclid", "end Mullin\n")
print("end Mullin\nopen MullinGroup")
emit("Population/ClassInfinitude", "namespace EuclidClasses", "/-- A positive integer `≡ 3 (mod 4)`")
print("end EuclidClasses\nnamespace QuadraticStep\nopen Mullin Euclid")
emit("Population/QuadraticStep", "theorem seq_succ_dvd_euclid", "theorem seq_succ_pos")
print("end QuadraticStep\nnamespace CompositeFloor\nopen Mullin Euclid")
emit("Population/CompositeFloor", "theorem prod_add_one_le_three_pow", "/-- **A sub-tower")
print("end CompositeFloor\nopen Mullin Euclid MullinGroup")
emit("Population/WeakMullin", "/-- **Missing Primes**", "/-- **Reciprocal Divergence**")
emit("Population/QuadraticConfinement", "open Finset Mullin")
emit("Population/SignBalance", "open Finset Mullin")
print("""
namespace Joint
open QuadraticPattern QuadraticConfinement

theorem input : ∃ C B : ℝ, 0 < C ∧ 1 < B ∧ BrunTitchmarsh C B :=
  OAI.Erdos970.ErdosPrimeInputs.BrunTitchmarshUpper.finite_prime_set_upper

/-- The reciprocals of the confined primes have a bounded sum. -/
theorem confined_summable :
    ∃ K : ℝ, ∀ F : Finset ℕ, (∀ q ∈ F, Confined q) → ∑ q ∈ F, (1 : ℝ) / q ≤ K :=
  summable_of_exists input

/-- Weak Mullin only concerns the missed primes that are not confined. -/
theorem weakMullin_iff :
    WeakMullin ↔ Summable
      (Set.indicator (MissingPrimes \\ {q | Confined q}) (fun n : ℕ => (1 : ℝ) / n)) :=
  QuadraticConfinement.weakMullin_iff input

/-- Lopsided primes, for either sign, have a bounded reciprocal sum. -/
theorem lopsided_bounded :
    ∃ K : ℝ, ∀ F : Finset ℕ, (∀ q ∈ F, SignBalance.Lopsided 1 q ∨ SignBalance.Lopsided (-1) q) →
      ∑ q ∈ F, (1 : ℝ) / q ≤ K :=
  SignBalance.lopsided_bounded input

end Joint

#print axioms Joint.confined_summable
#print axioms Joint.weakMullin_iff
#print axioms Joint.lopsided_bounded
#print axioms QuadraticPattern.family_card
#print axioms QuadraticConfinement.pattern_sum
#print axioms QuadraticConfinement.block
#print axioms QuadraticConfinement.even_card
#print axioms QuadraticConfinement.even_valuation
#print axioms QuadraticConfinement.missed
#print axioms QuadraticConfinement.trichotomy
""")
