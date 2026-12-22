"""Emit a single Lean file with the PF1 Brun–Titchmarsh proof as input.

Run at the EM root and pipe the result to lake env lean --stdin in the
OpenAI Lean project. Only source text crosses the version boundary.
"""
from pathlib import Path

src = Path(__file__).resolve().parents[2] / "EM" / "Population"
pattern = (src / "QuadraticPattern.lean").read_text()
harmonic = (src / "HarmonicBrun.lean").read_text()

print("""import OAI.NumberTheory.Jacobsthal.Sieve.PrimeFibreBrunBound
import Mathlib
""")
print(pattern[pattern.index("open Finset"):pattern.index("/-! ### Half")])
print("end QuadraticPattern")
print(harmonic[harmonic.index("/-!"):])
print("""
theorem Joint.harmonic : HarmonicBrun.Uniform :=
  HarmonicBrun.uniform
    OAI.Erdos970.ErdosPrimeInputs.BrunTitchmarshUpper.finite_prime_set_upper

#print axioms Joint.harmonic
""")
