"""Check the cubic character argument and its EM application in the PF1 checkout."""
from pathlib import Path

HERE = Path(__file__).resolve().parent
EM = HERE.parents[1] / 'EM'


def emit(file, start, stop=None):
    text = (EM / (file + ".lean")).read_text()
    i = text.index(start)
    j = text.index(stop, i) if stop else len(text)
    print(f"\n-- EM/{file}.lean")
    print(text[i:j].rstrip())


print((HERE / "PF1Cubic.lean").read_text())
emit("Core/Euclid", "namespace Euclid")
emit("Core/Defs", "namespace Mullin")
print("open Mullin Euclid\nnamespace Mullin")
emit("Core/ResidueWalk", "theorem seq_dvd_succ_prod", "/-- **The auto-hit")
emit("Core/Conjectures", "theorem coprime_of_prime_not_dvd")
print("namespace MullinGroup")
emit("Group/Core", "theorem isPrime_iff_natPrime", "/-- Convert from our")
print("end MullinGroup\nopen MullinGroup")
emit("Equidist/OrbitAnalysis", "theorem aux_coprime_prod", "-- ---")
emit("LargeSieve/Structural", "theorem seq_succ_coprime_prod", "/-- Sequence terms")
emit("Population/WeakErgodicity", "theorem prod_squarefree", "end SquarefreeAccumulator")
print("namespace EuclidClasses")
emit("Population/ClassInfinitude", "theorem three_dvd_prod", "/-- `E_n ≡ 1")
print("end EuclidClasses\nnamespace AutonomousBranch")
emit("Population/AutonomousBranch", "def PerpetualPrimality", "/-! ## Part 3: The autonomous walk")
emit("Population/AutonomousBranch", "theorem infinitelyManyComposite_implies_no_perpetual_primality",
     "/-- Consequently, Mullin")
print("end AutonomousBranch\nopen AutonomousBranch\nnamespace SylvesterTower")
emit("Population/SylvesterTower", "def tower (s", "/-! ## Part 3:")
print("end SylvesterTower\nopen SylvesterTower\nnamespace BackwardOrbit")
emit("Population/BackwardOrbit", "theorem two_le_tower", "theorem self_le_tower")
print("end BackwardOrbit\nnamespace BackwardLevels")
emit("Population/BackwardLevels", "def sylvWalk {R", "/-- `Φ₃(y)")
emit("Population/BackwardLevels", "theorem sylvWalk_neg_one ", "/-- **The conjugacy.")
emit("Population/BackwardLevels", "theorem sylvWalk_iterate_eq_zero_of_death", "/-- `Φ₆` and `Φ₃`")
print("end BackwardLevels")
emit("Population/CubicDescent", "open Mullin AutonomousBranch")
emit("Population/TowerHits", "open Finset Mullin AutonomousBranch")
print("""
namespace PF1Cubic
open CubicDescent

theorem input : CubicInput := criterion

theorem endpoint {a k : ℕ} (ha : SingleThree a) (hk : 0 < k)
    (hp : (tower (a+1) k).Prime) :
    Passes (tower (a+1) k) k (a : ZMod (tower (a+1) k)) :=
  prime_passes input ha hk hp

theorem two_primes {a k q : ℕ} (ha : SingleThree a) (hq : q.Prime) (hk : 0 < k)
    (h : Rejects q k (a:ZMod q)) : (tower (a+1) k).primeFactors.Nontrivial :=
  h.two_primes input ha hq hk

theorem window {n k q : ℕ} (hn : 1 ≤ n) (hq : q.Prime) (hk : 0 < k)
    (h : Rejects q k (prod n:ZMod q)) : ∃ i ≤ k, ¬(prod (n+i)+1).Prime :=
  composite_in_window input hn hq hk h

theorem composite_floor
    (h : ∀ N : ℕ, ∃ n k q : ℕ, N ≤ n ∧ q.Prime ∧ 0 < k ∧ Rejects q k (prod n:ZMod q)) :
    InfinitelyManyComposite :=
  infinitelyManyComposite_of_rejected_hits input h

theorem earlier_cubes {n : ℕ} (hn : 1 ≤ n)
    (hp : (prod n+1).Prime) (hq : (prod (n+1)+1).Prime) {d : ℕ} (hd : d ∣ prod n) :
    (∃ y : ZMod (prod (n+1)+1), y^3 = d) ↔ ¬3 ∣ d :=
  cubes_at_pair input hn hp hq hd

theorem divisor_count {a K X : ℕ} (ha : SingleThree a)
    (hX : ∀ i < K, tower (a+1) i ≤ X) :
    K + (TowerHits.extra a K).card ≤ (TowerHits.hits a X).card :=
  TowerHits.count input ha hX

#print axioms PF1Cubic.earlier_cubes
#print axioms PF1Cubic.divisor_count
#print axioms TowerHits.level_count
#print axioms TowerHits.radical_slack
#print axioms CubicDescent.reject_of_modulus
#print axioms CubicDescent.prime_power_passes
#print axioms TowerHits.composite_iff_excess
#print axioms PF1Cubic.input
#print axioms PF1Cubic.endpoint
#print axioms PF1Cubic.two_primes
#print axioms CubicDescent.Passes.unique
#print axioms PF1Cubic.window
#print axioms PF1Cubic.composite_floor
end PF1Cubic
""")
