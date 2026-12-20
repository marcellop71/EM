"""Generate Lean for family 386. See breakthrough_2026-12-20.md for both modes."""
import argparse
from pathlib import Path

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--statement", action="store_true",
                    help="expect EllipticRank.Statement in the input prelude, keep Upper explicit")
args = parser.parse_args()
EM = Path(__file__).resolve().parents[2] / "EM"


def emit(file, start, stop=None):
    text = (EM / (file + ".lean")).read_text()
    i = text.index(start)
    j = text.index(stop, i) if stop else len(text)
    print(f"\n-- EM/{file}.lean")
    print(text[i:j].rstrip())


if not args.statement:
    print("import Mathlib\nimport OAI.NumberTheory.EllipticRank")
emit("Core/Euclid", "namespace Euclid")
emit("Core/Defs", "namespace Mullin")
print("open Mullin Euclid\nnamespace AutonomousBranch")
emit("Population/AutonomousBranch", "def InfinitelyManyComposite", "/-- Under (ω1), the sequence term")
print("end AutonomousBranch\nnamespace SylvesterTower")
emit("Population/SylvesterTower", "def tower (s", "/-! ## Part 2:")
print("end SylvesterTower\nopen SylvesterTower\nnamespace BackwardOrbit")
emit("Population/BackwardOrbit", "theorem two_le_tower", "theorem self_le_tower")
print("end BackwardOrbit\nnamespace CubicDescent")
emit("Population/CubicDescent", "def acc (a", "theorem cast_acc")
print("end CubicDescent")
emit("Population/TowerTwist", "open WeierstrassCurve", "open QuadraticStep")
print("end TowerTwist")
print("""
namespace PF1Twist
open OAI.NumberTheory.EllipticRank TowerTwist AutonomousBranch

theorem twist_rank_zero (H : Upper) {F : Form} {d : ℕ} (hd : 0 < d)
    {L : ℂ → ℂ} (hL : IsLFunction (twist F d) L) (hne : L 1 ≠ 0) :
    Module.rank ℤ (twist F d).Point = 0 := by
  obtain ⟨a,ha,hr⟩ := ((H (twist F d) (twist_elliptic F hd)).2 L hL).2
  have he : analyticOrderAt L 1 = 0 := analyticOrderAt_eq_zero.mpr (.inr hne)
  rw [he,eq_comm] at ha
  have hz : a = 0 := by simpa using ha
  subst a
  simpa [pointRank] using hr

theorem rank_zero (H : Upper) {d : ℕ} (hd : 0 < d)
    {L : ℂ → ℂ} (hL : IsLFunction (curve d) L) (hne : L 1 ≠ 0) :
    Module.rank ℤ (curve d).Point = 0 := twist_rank_zero H hd hL hne

theorem greedy_zero (H : Upper) {n c b d e : ℕ} (hc : Odd c) (hb : 0 < b) (hd : 0 < d)
    (h₁ : seq (n+1)*c = prod n+1) (h₂ : seq (n+2)*b = prod (n+1)+1)
    (h₃ : prod (n+2)+1 = d*e^2) :
    ∃ L : ℂ → ℂ, IsLFunction (twist (pairForm c b hc hb) (b*d)) L ∧ L 1 = 0 := by
  obtain ⟨L,hL,_⟩ := (H _ (twist_elliptic (pairForm c b hc hb) (Nat.mul_pos hb hd))).1
  refine ⟨L,hL,?_⟩
  by_contra hne
  have hr := greedy_rank hc hb hd h₁ h₂ h₃
  rw [twist_rank_zero H (Nat.mul_pos hb hd) hL hne] at hr
  exact one_ne_zero (le_antisymm hr zero_le)

theorem central_zero (H : Upper) {a k d e : ℕ} (hd : 0 < d)
    (ht : tower (a+1) (k+2) = d*e^2) :
    ∃ L : ℂ → ℂ, IsLFunction (curve d) L ∧ L 1 = 0 := by
  obtain ⟨L,hL,_⟩ := (H (curve d) (elliptic hd)).1
  refine ⟨L,hL,?_⟩
  by_contra hne
  have hr := tower_rank hd ht
  rw [rank_zero H hd hL hne] at hr
  exact one_ne_zero (le_antisymm hr zero_le)

def Hits : Prop :=
  ∀ N : ℕ, ∃ n k p : ℕ, N ≤ n ∧ p.Prime ∧ p ∣ tower (prod n+1) (k+2) ∧
    ∃ L : ℂ → ℂ, IsLFunction (curve p) L ∧ L 1 ≠ 0

theorem conditional_floor (H : Upper) (h : Hits) : InfinitelyManyComposite := by
  apply infinitelyManyComposite_of_rank_zero
  intro N
  obtain ⟨n,k,p,hn,hp,hd,L,hL,hne⟩ := h N
  exact ⟨n,k,p,hn,hp,hd,rank_zero H hp.pos hL hne⟩

#print axioms TowerTwist.tower_rank
#print axioms TowerTwist.two_primes
#print axioms PF1Twist.greedy_zero
#print axioms PF1Twist.central_zero
#print axioms PF1Twist.conditional_floor
""")
if not args.statement:
    print("""
theorem floor_of_hits : Hits → InfinitelyManyComposite := conditional_floor upper

theorem unconditional_zero {a k d e : ℕ} (hd : 0 < d)
    (ht : tower (a+1) (k+2) = d*e^2) :
    ∃ L : ℂ → ℂ, IsLFunction (curve d) L ∧ L 1 = 0 := central_zero upper hd ht

#print axioms PF1Twist.unconditional_zero
#print axioms PF1Twist.floor_of_hits
""")
print("end PF1Twist")
