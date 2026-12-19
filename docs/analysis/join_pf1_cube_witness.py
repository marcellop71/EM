"""Check the cubic cofactor obstruction and the return condition in the PF1 checkout."""
from pathlib import Path

HERE = Path(__file__).resolve().parent
EM = HERE.parents[1] / 'EM'


def emit(file, start, stop=None):
    text = (EM / (file + ".lean")).read_text()
    i = text.index(start)
    j = text.index(stop, i) if stop else len(text)
    print(f"\n-- EM/{file}.lean")
    print(text[i:j].rstrip())


print((HERE / "PF1CubeWitness.lean").read_text())
emit("Core/Euclid", "namespace Euclid")
emit("Core/Defs", "namespace Mullin")
print("open Mullin Euclid\nnamespace Mullin")
emit("Core/ResidueWalk", "theorem seq_dvd_succ_prod", "/-- **The auto-hit")
emit("Core/Conjectures", "def MullinConjecture", "-- ===")
emit("Core/Conjectures", "theorem coprime_of_prime_not_dvd")
print("namespace MullinGroup")
emit("Group/Core", "theorem isPrime_iff_natPrime", "/-- Convert from our")
print("end MullinGroup\nopen MullinGroup")
emit("Equidist/OrbitAnalysis", "theorem aux_coprime_prod", "-- ---")
emit("LargeSieve/Structural", "theorem seq_succ_coprime_prod", "/-- Sequence terms")
emit("Population/WeakErgodicity", "theorem prod_squarefree", "end SquarefreeAccumulator")
print("namespace EuclidClasses")
emit("Population/ClassInfinitude", "theorem seq_nat_prime", "/-- `E_n ≡ 1")
print("end EuclidClasses\nnamespace CubicDescent")
emit("Population/CubicDescent", "def SingleThree", "theorem SingleThree.acc")
emit("Population/CubicDescent", "theorem single_prod", "/-- The cubic residue test")
print("end CubicDescent\nnamespace QuadraticStep")
emit("Population/QuadraticStep", "def cofactor", "theorem cofactor_pos")
print("end QuadraticStep\nopen scoped Classical\nnamespace HeadDynamics")
emit("Population/HeadDynamics", "def InBag", "/-- **Head capture is a hit")
emit("Population/HeadDynamics", "theorem head_gt_of_all_appear", "/-- **MC ⟺ the least prime")
emit("Population/HeadDynamics", "theorem prod_eq_prod_mul_prod_Ioc", "/-- **Consecutive Euclid")
print("end HeadDynamics\nopen EuclidClasses")
emit("Population/HittingSetStructure", "def HittingSet", "/-- ShieldedHitting")
print("namespace SecondChances")
emit("Population/SecondChance", "theorem not_dvd_euclid_of_captured", "/-- The hitting set")
print("end SecondChances")
emit("Population/CubeWitness", "namespace CubeWitness")
emit("Population/CubeCofactor", "open Finset Mullin")
print("""
namespace PF1CubeWitness
open CubeCofactor

theorem input : Input := witness

theorem gap {n : ℕ} (hs : Thin n) (hn : 1 ≤ n)
    (hp : (300*300^2)^2 ≤ seq (n+1)) :
    1200 * head n < 1199 * seq (n+1) := hs.gap input hn hp

theorem capture {n : ℕ} (hn : 1 ≤ n)
    (hp : (300*300^2)^2 ≤ seq (n+1)) (hc : seq (n+1) = head n) :
    ∃ r, Passed n r := capture_passed input hn hp hc

theorem skipped (k : ℕ) :
    ∃ N, ∀ n ≥ N, Thin n → ∃ S : Finset ℕ, k ≤ S.card ∧ ∀ r ∈ S,
      Missing n r ∧ k < r ∧ r < seq (n+1) ∧ r % 3 = 1 ∧ Detects (seq (n+1)) r :=
  skipped_eventually input k

theorem earlier (k : ℕ) :
    ∃ N, ∀ n ≥ N, seq (n+1) = head n → ¬9 ∣ seq (n+1)^2-1 →
      ∃ S : Finset ℕ, k ≤ S.card ∧ ∀ r ∈ S, InBag n r ∧ k < r ∧ r < seq (n+1) ∧
        r % 3 = 1 ∧ ∀ x : ℕ, ¬ Nat.ModEq r (cofactor n) (x^3) :=
  capture_local input k

theorem returns :
    MullinConjecture ↔ ∀ N, ∃ n r m, N ≤ n ∧ seq (n+1) = head n ∧
      Passed n r ∧ n < m ∧ seq (m+1) = r ∧ ((∏ k ∈ Ioc n m, seq k : ℕ) : ZMod r) = 1 :=
  mullin_iff_returns input

#print axioms PF1CubeWitness.gap
#print axioms PF1CubeWitness.capture
#print axioms PF1CubeWitness.skipped
#print axioms PF1CubeWitness.earlier
#print axioms PF1CubeWitness.returns
end PF1CubeWitness
""")
