"""Recheck the EM proof with the Vojta joint radical theorem in the PF1 checkout."""
from pathlib import Path

HERE = Path(__file__).resolve().parent
EM = HERE.parents[1] / "EM"


def emit(file, start, stop=None):
    text = (EM / (file + ".lean")).read_text()
    i = text.index(start)
    j = text.index(stop, i) if stop else len(text)
    print(f"\n-- EM/{file}.lean")
    print(text[i:j].rstrip())


imports, body = (HERE / "PF1JointRadical.lean").read_text().split("/-!", 1)
print(imports)
print("import OAI.NumberTheory.Jacobsthal.Sieve.PrimeFibreBrunBound")
emit("Population/QuadraticPattern", "/-!")
emit("Core/Euclid", "namespace Euclid")
emit("Core/Defs", "namespace Mullin")
emit("Group/Core", "open Mullin Euclid", "end Mullin\n")
print("end Mullin\nopen MullinGroup")
emit("Population/ClassInfinitude", "namespace EuclidClasses", "/-- A positive integer `≡ 3 (mod 4)`")
print("end EuclidClasses\nopen Mullin")
emit("Equidist/SelfAvoidance", "private theorem prod_lt_succ", "/-- **Walk telescoping")
print("namespace HeadDynamics")
emit("Population/HeadDynamics", "theorem prod_dvd_prod_of_le", "open AutonomousBranch")
print("end HeadDynamics")
emit("Population/JointRadical", "open Finset MvPolynomial Mullin")
emit("Population/EuclidSquareClasses", "open Finset Mullin EuclidRadical")
emit("Population/EuclidPatterns", "open Finset Mullin EuclidRadical")
print("open scoped NumberTheorySymbols")
emit("Population/GeometricIndex", "namespace GeometricIndex", "/-- **Even index.")
print("end GeometricIndex")
emit("Population/GeometricScreen", "open Finset Mullin EuclidPatterns", "open HeadDynamics GeometricDivisors")
print("end GeometricScreen")
print("/-!" + body)
print("""
open EuclidRadical Mullin Real

theorem PF1Joint.retained (A δ : ℝ) (hA : 0 < A) (hδ : 0 < δ) :
    ∃ B : ℕ, ∀ N : ℕ, ∀ S : Finset ℕ,
      (∀ i ∈ S, i ≤ N ∧ log (prod N) ≤ A * log (prod i) ∧
        log (simple (prod N) (prod i+1)) ≤ (1-δ) * log (prod i)) → S.card ≤ B :=
  few_depleted PF1Joint.input hA hδ

#print axioms PF1Joint.retained
#print axioms EuclidRadical.unselected
#print axioms EuclidRadical.growth_or_simple
""")
print("""
open EuclidSquareClasses Finset

theorem PF1Joint.large_kernel :
    ∃ L : ℕ, 2 ≤ L ∧ ∀ n : ℕ, ∃ i ∈ Ico n (n+L), prod n < kernel i ^ L :=
  EuclidSquareClasses.large_kernel PF1Joint.input

theorem PF1Joint.every_block (r : ℕ) :
    ∃ L : ℕ, ∀ n : ℕ, ∃ S : Finset ℕ, S ⊆ Ico n (n+L) ∧ S.card = r ∧ Independent S :=
  EuclidSquareClasses.every_block PF1Joint.input r

theorem PF1Joint.height_rank :
    ∃ D : ℕ, 2 ≤ D ∧ ∀ r : ℕ, ∃ S : Finset ℕ, S.card = r ∧ Independent S ∧
      2 * (∏ i ∈ S, (prod i+1)) ≤ 2 ^ (D ^ r) :=
  EuclidSquareClasses.height_rank PF1Joint.input

#print axioms PF1Joint.large_kernel
#print axioms PF1Joint.every_block
#print axioms PF1Joint.height_rank
""")
print("""
theorem PF1Joint.bt :
    ∃ C B : ℝ, 0 < C ∧ 1 < B ∧ QuadraticPattern.BrunTitchmarsh C B :=
  OAI.Erdos970.ErdosPrimeInputs.BrunTitchmarshUpper.finite_prime_set_upper

theorem PF1Joint.signs (τ : ℕ → ℕ → ℤ) :
    Summable (Set.indicator {q | EuclidPatterns.Matches (τ (Nat.log 2 q)) q}
      (fun q : ℕ => (1 : ℝ) / q)) :=
  EuclidPatterns.summable PF1Joint.input PF1Joint.bt τ

theorem PF1Joint.even_bound :
    ∃ K : ℝ, ∀ (m D : ℕ) (F : ℕ → Finset ℕ), 0 < m →
      (∀ d ∈ Ioc 0 D, ∀ p ∈ F d, p.Prime ∧ 2*m*Nat.gcd d (p-1) = p-1 ∧
        GeometricScreen.Pass d p) →
      (∑ d ∈ Ioc 0 D, ((F d).card : ℝ)) ≤ K * m * D :=
  GeometricScreen.counted PF1Joint.input PF1Joint.bt

#print axioms PF1Joint.signs
#print axioms PF1Joint.even_bound
""")
