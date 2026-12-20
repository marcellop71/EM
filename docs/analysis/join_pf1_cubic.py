"""Check the cubic and abc arguments for returns and new factors in the PF1 checkout."""
from pathlib import Path

HERE = Path(__file__).resolve().parent
EM = HERE.parents[1] / 'EM'


def emit(file, start, stop=None):
    text = (EM / (file + ".lean")).read_text()
    i = text.index(start)
    j = text.index(stop, i) if stop else len(text)
    print(f"\n-- EM/{file}.lean")
    print(text[i:j].rstrip())


print("import OAI.NumberTheory.ABC.Main")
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
print("end SylvesterTower\nsection\nopen SylvesterTower\nnamespace BackwardOrbit")
emit("Population/BackwardOrbit", "theorem two_le_tower", "theorem self_le_tower")
print("end BackwardOrbit\nnamespace BackwardLevels")
emit("Population/BackwardLevels", "def sylvWalk {R", "/-- `Φ₃(y)")
emit("Population/BackwardLevels", "theorem sylvWalk_neg_one ", "/-- **The conjugacy.")
emit("Population/BackwardLevels", "theorem sylvWalk_iterate_eq_zero_of_death", "/-- `Φ₆` and `Φ₃`")
print("end BackwardLevels")
emit("Population/CubicDescent", "open Mullin AutonomousBranch")
emit("Population/TowerHits", "open Finset Mullin AutonomousBranch")
print("namespace HeadDynamics")
emit("Population/HeadDynamics", "theorem prod_dvd_prod_of_le", "open AutonomousBranch")
print("end HeadDynamics")
emit("Population/CubicReturns", "open Finset Mullin SylvesterTower")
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

theorem composite_input : CubicReturns.Input := witness

theorem returns_count {a b K X : ℕ} (ha : SingleThree a) (hb : SingleThree b)
    (hd : b ∣ a) (hbx : b+1 ≤ X) (hX : ∀ i < K, tower (a+1) i ≤ X) :
    K + (CubicReturns.returns a b).card +
      (CubicReturns.remaining a K (CubicReturns.returns a b)).card ≤ (TowerHits.hits a X).card :=
  CubicReturns.count input composite_input ha hb hd hbx hX

theorem connected {a k : ℕ} (ha : SingleThree a) (hk : 0 < k) :
    ∃ S, CubicReturns.Connected a (tower (a+1) k) S :=
  CubicReturns.connected composite_input ha hk

#print axioms PF1Cubic.composite_input
#print axioms PF1Cubic.returns_count
#print axioms PF1Cubic.connected
#print axioms CubicReturns.shared_of_returns
#print axioms CubicReturns.outside_source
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

print("end\nsection")
emit("Population/ClassInfinitude", "namespace EuclidClasses", "theorem three_dvd_prod")
emit("Population/ClassInfinitude", "theorem seq_odd ", "/-- `E_n ≡ 3")
print("end EuclidClasses")
emit("Equidist/SelfAvoidance", "private theorem prod_lt_succ", "/-- **Walk telescoping")
print("open Finset\nnamespace EuclidRadical")
emit("Population/JointRadical", "/-- Product of the distinct primes", "open Real")
print("end EuclidRadical")
emit("Population/TowerMarks", "open Finset Polynomial")
emit("Population/TowerRadical", "open Filter Finset Polynomial Real EuclidRadical")
emit("Population/PrimeRun", "open Filter Finset Mullin EuclidRadical TowerMarks Real")
print("end")
emit("Population/TowerOverlap", "open Filter Finset Mullin SylvesterTower")
print("""
namespace PF1Cubic
open Filter Finset TowerOverlap PrimeRun

theorem abc : TowerMarks.ABC := OAI.NumberTheory.ABC.abc.variants.lt_constant_mul

theorem fixed_escape {k : ℕ} (hk : 0 < k) :
    ∀ᶠ n : ℕ in atTop, ∀ S : Finset ℕ, (∀ i ∈ S, i < n) →
      S.card < 2^k → Escape (SylvesterTower.tower (prod n+1) k) S :=
  TowerOverlap.fixed_escape abc composite_input hk

theorem fresh :
    ∀ᶠ n : ℕ in atTop, ∀ k ≥ 2, 5*n ≤ 3*(2^k+1) → Run n k →
      Escape (prod (n+k)+1) (range (n+k)) :=
  TowerOverlap.fresh abc

theorem fresh_skipped :
    ∀ᶠ n : ℕ in atTop, ∀ k ≥ 3, 2*n ≤ 2^k → Run n k → ¬Nat.Prime (prod (n+k)+1) →
      ∃ q : ℕ, q.Prime ∧ Mullin.seq (n+k+1) < q ∧ q ∣ prod (n+k)+1 ∧
        ¬q^2 ∣ prod (n+k)+1 ∧ ∀ i < n+k, ¬q ∣ prod i+1 :=
  TowerOverlap.fresh_skipped abc

#print axioms PF1Cubic.fresh_skipped
#print axioms TowerOverlap.skipped_mass
#print axioms PF1Cubic.abc
#print axioms PF1Cubic.fixed_escape
#print axioms PF1Cubic.fresh
#print axioms TowerOverlap.gcd_bound
#print axioms TowerOverlap.uniform_escape
#print axioms PrimeRun.radical
end PF1Cubic
""")

emit("Population/CriticalSigns", "open Mullin AutonomousBranch")
print("""
namespace PF1Cubic
open CriticalSigns

theorem excluded {n k q : ℕ} [Fact q.Prime] (hn : 4 ≤ n)
    (hd : q ∣ tower (prod n+1) (k+2)) (h : ¬ Compatible q) :
    (tower (prod n+1) (k+2)).primeFactors.Nontrivial :=
  incompatible_hit input hn hd h

theorem incompatible_floor
    (h : ∀ N : ℕ, ∃ n k q : ℕ, ∃ _ : Fact q.Prime,
      N ≤ n ∧ q ∣ tower (prod n+1) (k+2) ∧ ¬ Compatible q) : InfinitelyManyComposite :=
  infinitelyManyComposite_of_incompatible input h

#print axioms CriticalSigns.Path.unique
#print axioms CriticalSigns.recover
#print axioms PF1Cubic.excluded
#print axioms PF1Cubic.incompatible_floor
end PF1Cubic
""")
