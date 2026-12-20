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
emit("Core/Conjectures", "def MullinConjecture", "-- ===")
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

print("namespace UniformFreezing")
emit("Population/UniformFreezing", "theorem jacobiSym_neg_one_mod_four", "/-! ## 3.")
emit("Population/UniformFreezing", "theorem two_not_square_zmod_three", "/-- **Theorem A.")
print("end UniformFreezing\nnamespace EuclidClasses")
emit("Population/ClassInfinitude", "theorem euclid_mod_three", "theorem seq_odd ")
print("end EuclidClasses")
emit("Population/PeriodicSigns", "open Mullin AutonomousBranch")
emit("Population/IncompatiblePrimes", "open Finset BackwardLevels", "/-- Keep any finite prefix")
print("""
end IncompatiblePrimes
namespace PF1Cubic
open IncompatiblePrimes

theorem suffix_test {a k d q : ℕ} [Fact q.Prime] (ha : a%4 = 2)
    (h3 : CubicDescent.SingleThree a) (ht : tower (a+1) k = q)
    (hd : d ≤ k) (hdeep : PeriodicSigns.Deep k d) : PeriodicSigns.Test q d :=
  PeriodicSigns.test_prime input ha h3 ht hd hdeep

theorem shared_floor
    (h : ∀ N : ℕ, ∃ n p i : ℕ, N ≤ n ∧ Excluded p ∧
      p ∣ value ((parameter n)^3) ∧ p ∣ prod i+1) : InfinitelyManyComposite :=
  floor_of_shared input h

theorem occurrence_of_hit {p n : ℕ} (hn : 4 ≤ n) (hp : Excluded p)
    (hd : p ∣ prod (n+2)+1) (h₀ : (prod n+1).Prime) (h₁ : (prod (n+1)+1).Prime) :
    (prod (n+2)+1).primeFactors.Nontrivial := occurrence input hn hp hd h₀ h₁

theorem negative_floor
    (h : ∀ B : ℕ, ∃ N m : ℕ, B ≤ N ∧ partialSign N m = -1) : InfinitelyManyComposite :=
  floor_of_negative input h

#print axioms PF1Cubic.negative_floor
#print axioms IncompatiblePrimes.eventually_negative
#print axioms PeriodicSigns.recover_suffix
#print axioms PF1Cubic.suffix_test
#print axioms IncompatiblePrimes.supply
#print axioms IncompatiblePrimes.fresh
#print axioms IncompatiblePrimes.simultaneous
#print axioms PF1Cubic.occurrence_of_hit
#print axioms PF1Cubic.shared_floor
end PF1Cubic
""")

emit("Population/AuxiliaryOverlap", "open Polynomial Mullin", "/-- After the first discarded")
print("""
#print axioms AuxiliaryOverlap.fixed
#print axioms AuxiliaryOverlap.finite_bound
#print axioms AuxiliaryOverlap.floor_of_overlap
#print axioms AuxiliaryOverlap.run_bound
#print axioms AuxiliaryOverlap.selected_window
end AuxiliaryOverlap
end

namespace PF1Cubic
open AuxiliaryOverlap Polynomial

theorem skipped_outside {F : ℤ[X]} (hF : (F.leadingCoeff : ZMod 3) ≠ 0) :
    ∃ B, ∀ n ≥ B, ∀ k ≥ 2, PrimeRun.Run n k → ¬(prod (n+k)+1).Prime →
      (∀ j ≤ k, F.eval (↑(prod (n+j)/3) : ℤ) ≠ 0) →
      ∃ p : ℕ, p.Prime ∧ Mullin.seq (n+k+1) < p ∧ p ∣ prod (n+k)+1 ∧
        ¬p^2 ∣ prod (n+k)+1 ∧ ∀ j ≤ k, ¬p ∣ (F.eval (↑(prod (n+j)/3) : ℤ)).natAbs :=
  AuxiliaryOverlap.skipped_outside abc hF

theorem after_run :
    ∃ B, ∀ n ≥ B, ∀ k ≥ 2, PrimeRun.Run n k → ¬(prod (n+k)+1).Prime →
      ∃ p : ℕ, p.Prime ∧ Mullin.seq (n+k+1) < p ∧ p ∣ prod (n+k)+1 ∧
        ¬p^2 ∣ prod (n+k)+1 ∧ ∀ j ≤ k, ¬p ∣ selectedValue (n+j) :=
  AuxiliaryOverlap.after_run abc

#print axioms PF1Cubic.skipped_outside
#print axioms PF1Cubic.after_run
end PF1Cubic
""")
