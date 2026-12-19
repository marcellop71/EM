"""Check the prime-run proof against OpenAI's compiled abc theorem on PF1."""
from pathlib import Path

EM = Path(__file__).resolve().parents[2] / "EM"


def emit(file, start, stop=None):
    text = (EM / (file + ".lean")).read_text()
    i = text.index(start)
    j = text.index(stop, i) if stop else len(text)
    print(f"\n-- EM/{file}.lean")
    print(text[i:j].rstrip())


print("import OAI.NumberTheory.ABC.Main\nimport Mathlib")
emit("Core/Euclid", "namespace Euclid")
emit("Core/Defs", "namespace Mullin")
print("open Mullin Euclid\nnamespace AutonomousBranch")
emit("Population/AutonomousBranch", "theorem euclid_minFac_self_of_prime", "/-- Under (ω1)")
print("end AutonomousBranch")
print("namespace EuclidClasses")
emit("Population/ClassInfinitude", "theorem seq_nat_prime", "theorem seq_zero")
print("end EuclidClasses")
emit("Equidist/SelfAvoidance", "private theorem prod_lt_succ", "/-- **Walk telescoping")
print("open Finset\nnamespace EuclidRadical")
emit("Population/JointRadical", "/-- Product of the distinct primes", "open Real")
print("end EuclidRadical")
emit("Population/TowerMarks", "open Finset Polynomial")
emit("Population/TowerRadical", "open Filter Finset Polynomial Real EuclidRadical")
print("""
theorem PF1Tower.input : TowerMarks.ABC :=
  OAI.NumberTheory.ABC.abc.variants.lt_constant_mul

#print axioms PF1Tower.input
#print axioms TowerMarks.TwoMarks.log_radical
#print axioms TowerMarks.tower_two
""")
emit("Population/PrimeRun", "open Filter Finset Mullin EuclidRadical TowerMarks Real")
print("""
namespace PF1Tower
open PrimeRun TowerMarks Real

theorem simple_part {k : ℕ} (hk : 0 < k) {t : ℝ} (ht : 0 ≤ t) (ht' : t * 2^k < 2^k-2) :
    ∀ᶠ n : ℕ in atTop, Run n k →
      t * log (prod (n+k)+1 : ℕ) < log (simple 1 (prod (n+k)+1)) :=
  PrimeRun.simple_part input hk ht ht'

theorem after_two {t : ℝ} (ht : 0 ≤ t) (ht' : t < 1/4) :
    ∀ᶠ n : ℕ in atTop, Run n 2 → ¬Nat.Prime (prod (n+2)+1) →
      t * log (prod (n+2)+1 : ℕ) < log (skipped (n+2)) :=
  PrimeRun.after_two input ht ht'

theorem after_three :
    ∀ᶠ n : ℕ in atTop, Run n 3 → ¬Nat.Prime (prod (n+3)+1) →
      prod (n+3)+1 ≤ skipped (n+3) ^ 2 :=
  PrimeRun.after_three input

theorem repeated_small {k : ℕ} (hk : 0 < k) {u : ℝ} (hu : 1 < u * 2^k) :
    ∀ᶠ n : ℕ in atTop, Run n k → ∀ r : ℕ, r.Prime → r^2 ∣ prod (n+k)+1 →
      log r < u * log (prod (n+k)+1 : ℕ) :=
  PrimeRun.repeated_small input hk hu

theorem no_power_cofactor :
    ∀ᶠ n : ℕ in atTop, Run n 2 → ¬Nat.Prime (prod (n+2)+1) →
      ∀ a d : ℕ, 2 ≤ d → prod (n+2)+1 ≠ Mullin.seq (n+2+1) * a^d :=
  PrimeRun.no_power_cofactor input

#print axioms PF1Tower.repeated_small
#print axioms PF1Tower.no_power_cofactor
#print axioms PF1Tower.simple_part
#print axioms PF1Tower.after_two
#print axioms PF1Tower.after_three
end PF1Tower
""")
