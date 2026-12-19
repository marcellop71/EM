import EM.Population.TowerMarks
import EM.Population.JointRadical
import Mathlib.Analysis.Polynomial.Basic

/-!
# Radical estimate from two marked values

The only external input is the ordinary abc inequality in the form of
OAI.NumberTheory.ABC.abc.variants.lt_constant_mul. First remove a bounded
gcd, then absorb the auxiliary polynomial by the degree bound.
-/

open Filter Finset Polynomial Real EuclidRadical

namespace TowerMarks

/-- The version of abc used here. -/
def ABC : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c →
    ({a,b,c} : Set ℕ).Pairwise Nat.Coprime → a + b = c →
    (c : ℝ) < K * (((a*b*c).primeFactors.prod id : ℕ) : ℝ) ^ (1+ε)

theorem radical_dvd_of_support {m r : ℕ} (hr : 0 < r)
    (h : ∀ p : ℕ, p.Prime → p ∣ m → p ∣ r) : m.primeFactors.prod id ∣ r := by
  refine (prod_dvd_prod_of_subset _ r.primeFactors id ?_).trans (Nat.prod_primeFactors_dvd r)
  intro p hp
  obtain ⟨hp,hd,-⟩ := Nat.mem_primeFactors.mp hp
  exact Nat.mem_primeFactors.mpr ⟨hp,h p hp hd,hr.ne'⟩

theorem ABC.gap (abc : ABC) {η : ℝ} (hη : 0 < η) {A : ℕ} (hA : 0 < A) :
    ∃ B : ℝ, ∀ X Y R : ℕ, 0 < Y → X = Y+A → 0 < R →
      (∀ p : ℕ, p.Prime → p ∣ X*Y → p ∣ R) →
      (1-η)*log X ≤ B + log R := by
  obtain ⟨K,hK⟩ := abc η hη
  refine ⟨(log A + log K) / (1+η) + log A,?_⟩
  intro X Y R hY he hR hc
  let d := Y.gcd A
  let y := Y/d
  let a := A/d
  let x := y+a
  have hd : 0 < d := Nat.gcd_pos_of_pos_left _ hY
  have hy : y*d = Y := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have ha : a*d = A := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  have hx : x*d = X := by rw [show x = y+a from rfl,add_mul,hy,ha,he]
  have hX : 0 < X := by omega
  have h1 : 0 < a := Nat.pos_of_ne_zero fun hz => by rw [hz,zero_mul] at ha; omega
  have h2 : 0 < y := Nat.pos_of_ne_zero fun hz => by rw [hz,zero_mul] at hy; omega
  have h3 : 0 < x := by unfold x; omega
  have hya : y.Coprime a := Nat.coprime_div_gcd_div_gcd hd
  have hax : a.Coprime x := Nat.coprime_add_self_right.mpr hya.symm
  have hyx : y.Coprime x := Nat.coprime_self_add_right.mpr hya
  have hp : ({y,a,x} : Set ℕ).Pairwise Nat.Coprime := by
    intro u hu v hv hne
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hu hv
    rcases hu with rfl|rfl|rfl <;> rcases hv with rfl|rfl|rfl <;>
      first | exact (hne rfl).elim | assumption | exact hya.symm | exact hax.symm | exact hyx.symm
  have hk := hK y a x h2 h1 h3 hp rfl
  let r := (y*a*x).primeFactors.prod id
  have hr : 0 < r := prod_pos fun _ hm => (Nat.mem_primeFactors.mp hm).1.pos
  have hr' : r ≤ A*R := by
    apply Nat.le_of_dvd (by positivity)
    apply radical_dvd_of_support (by positivity)
    intro p hp hdv
    have ax : x ∣ X := ⟨_,hx.symm⟩
    have ay : y ∣ Y := ⟨_,hy.symm⟩
    rcases hp.dvd_mul.mp hdv with h|h
    · rcases hp.dvd_mul.mp h with h|h
      · exact dvd_mul_of_dvd_right (hc p hp (dvd_mul_of_dvd_right (h.trans ay) _)) _
      exact dvd_mul_of_dvd_left (h.trans ⟨d,ha.symm⟩) _
    exact dvd_mul_of_dvd_right (hc p hp (dvd_mul_of_dvd_left (h.trans ax) _)) _
  change (x : ℝ) < K * (r : ℝ) ^ (1+η) at hk
  have hkp : 0 < K := pos_of_mul_pos_left (lt_trans (by positivity) hk) (by positivity)
  have hl := log_le_log (by positivity) hk.le
  rw [log_mul hkp.ne' (by positivity),log_rpow (by positivity)] at hl
  have hlr := log_le_log (by positivity : 0 < (r : ℝ))
    (show (r:ℝ) ≤ (A:ℝ) * R by exact_mod_cast hr')
  rw [log_mul (by positivity) (by positivity)] at hlr
  have hxd : X ≤ x*A := hx ▸ Nat.mul_le_mul_left x
    (Nat.le_of_dvd hA (Nat.gcd_dvd_right _ _))
  have hlx := log_le_log (by positivity : 0 < (X:ℝ))
    (show (X:ℝ) ≤ (x:ℝ)*A by exact_mod_cast hxd)
  rw [log_mul (by positivity) (by positivity)] at hlx
  have hl0 := log_nonneg (show (1:ℝ) ≤ X by exact_mod_cast hX)
  rw [add_assoc, ← sub_le_iff_le_add, le_div_iff₀ (by positivity)]
  linarith only [hlx,hl,mul_le_mul_of_nonneg_left hlr (by positivity : 0 ≤ 1+η),
    mul_nonneg (sq_nonneg η) hl0]

/-- A uniform additive error in the logarithm, eventually for each fixed polynomial. -/
theorem log_eval {f : ℤ[X]} (hf : f.Monic) :
    ∀ᶠ x : ℕ in atTop, 0 < x ∧ 0 < f.eval (x:ℤ) ∧
      (f.natDegree:ℝ) * log x - log 2 ≤ log (f.eval (x:ℤ)).toNat ∧
      log (f.eval (x:ℤ)).toNat ≤ (f.natDegree:ℝ) * log x + log 2 := by
  let j := Int.castRingHom ℝ
  have hj : Function.Injective j := Int.cast_injective
  have he := (f.map j).isEquivalent_atTop_lead
  rw [(hf.map j).leadingCoeff,natDegree_map_eq_of_injective hj] at he
  have ht := (Asymptotics.isEquivalent_iff_tendsto_one (by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    dsimp
    positivity)).mp he
  have hn := ht.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hn.eventually (lt_mem_nhds (by norm_num : (1:ℝ)/2 < 1)),
    hn.eventually (gt_mem_nhds (by norm_num : (1:ℝ) < 2)),eventually_gt_atTop 0] with x hlo hhi hx
  have hcast : eval (x:ℝ) (f.map j) = ((f.eval (x:ℤ) : ℤ) : ℝ) := by
    simp [eval_map,j]
  simp only [Function.comp_apply,Pi.div_apply,hcast,one_mul] at hlo hhi
  have h₁ := (lt_div_iff₀ (by positivity)).mp hlo
  have h₂ := (div_lt_iff₀ (by positivity)).mp hhi
  have hp : 0 < f.eval (x:ℤ) := by exact_mod_cast lt_trans (by positivity : (0:ℝ) < _) h₁
  have hc : ((f.eval (x:ℤ)).toNat : ℝ) = ((f.eval (x:ℤ) : ℤ) : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hp.le
  rw [hc]
  have l := log_le_log (by positivity) h₁.le
  have u := log_le_log (by positivity) h₂.le
  rw [log_mul (by norm_num) (by positivity),log_pow,log_div (by norm_num) (by norm_num),log_one] at l
  rw [log_mul (by norm_num) (by positivity),log_pow] at u
  exact ⟨hx,hp,by linarith,by linarith⟩

private theorem nat_support {X Y F Q : ℤ} (hx : 0 < X) (hy : 0 < Y) (hf : 0 < F)
    (hq : 0 < Q) (hc : ∀ p : ℤ, Prime p → p ∣ X*Y → p ∣ F*Q) :
    ∀ p : ℕ, p.Prime → p ∣ X.toNat*Y.toNat → p ∣ outside 1 F.toNat * Q.toNat := by
  intro p hp hxy
  have hd : (p : ℤ) ∣ X*Y := by
    have := (Int.natCast_dvd_natCast.mpr hxy)
    rwa [Nat.cast_mul,Int.toNat_of_nonneg hx.le,Int.toNat_of_nonneg hy.le] at this
  have hpi : Prime (p:ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
  have he : p ∣ F.toNat * Q.toNat := by
    apply Int.natCast_dvd_natCast.mp
    rw [Nat.cast_mul,Int.toNat_of_nonneg hf.le,Int.toNat_of_nonneg hq.le]
    exact hc p hpi hd
  rcases hp.dvd_mul.mp he with h|h
  · exact dvd_mul_of_dvd_left ((cover (M := 1) (by omega) hp h).resolve_left hp.not_dvd_one) _
  exact dvd_mul_of_dvd_right h _

/-- All sufficiently large inputs, with an arbitrary fixed additive margin.
The threshold can depend on the polynomial and both error parameters. -/
theorem TwoMarks.log_radical {f : ℤ[X]} (hm : TwoMarks f) (hf : f.Monic) (abc : ABC)
    {ε : ℝ} (hε : 0 < ε) (L : ℝ) :
    ∀ᶠ x : ℕ in atTop, ((f.natDegree:ℝ)-1-ε)*log x + L <
      log (outside 1 (f.eval (x:ℤ)).toNat) := by
  obtain ⟨g,q,a,b,hab,hg,hd,hq,hdeg,hc⟩ := hm
  let η := min (1/2:ℝ) (ε/(2*g.natDegree))
  have hη : 0 < η := by unfold η; positivity
  have hη' : 0 ≤ 1-η := by linarith [show η ≤ 1/2 from min_le_left _ _]
  have hηd : η*g.natDegree < ε := by
    have h := (le_div_iff₀ (by positivity : 0 < (2:ℝ)*g.natDegree)).mp
      (show η ≤ ε/(2*g.natDegree) from min_le_right _ _)
    linarith
  obtain ⟨B,hB⟩ := abc.gap hη (show 0 < (b-a).toNat by omega)
  let D := ε - η*g.natDegree
  have hD : 0 < D := sub_pos.mpr hηd
  have ht := (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually
    (eventually_gt_atTop ((L + B + log 2 + (1-η)*log 2)/D))
  filter_upwards [log_eval (monic_sub g hg hd a),log_eval (monic_sub g hg hd b),
    log_eval hf,log_eval hq,ht] with x hga hgb hfx hqx ht'
  simp only [eval_sub,eval_C,natDegree_sub_C] at hga hgb
  obtain ⟨hx,hx',hlo,-⟩ := hga
  have hy := hgb.2.1
  have hq' := hqx.2.1
  have hQ : 0 < (q.eval (x:ℤ)).toNat := by omega
  have hr := outside_pos 1 (f.eval (x:ℤ)).toNat
  have h := hB _ _ _ (by omega : 0 < (g.eval (x:ℤ)-b).toNat)
    (by omega : (g.eval (x:ℤ)-a).toNat = _) (Nat.mul_pos hr hQ)
    (nat_support hx' hy hfx.2.1 hq' (hc x))
  rw [Nat.cast_mul,log_mul (by positivity) (by positivity)] at h
  have hh := (div_lt_iff₀ hD).mp ht'
  have hdeg' : (f.natDegree:ℝ) + q.natDegree ≤ g.natDegree + (1:ℝ) := by exact_mod_cast hdeg
  have hl := log_nonneg (show (1:ℝ) ≤ x by exact_mod_cast hx)
  dsimp only [D,Function.comp_apply] at hh
  linarith only [mul_le_mul_of_nonneg_left hlo hη',h,hqx.2.2.2,hh,
    mul_le_mul_of_nonneg_right hdeg' hl]

end TowerMarks
