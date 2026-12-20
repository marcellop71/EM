import EM.Population.IncompatiblePrimes
import EM.Population.TowerOverlap
import Mathlib.RingTheory.Polynomial.Resultant.Basic

/-!
# Auxiliary polynomials and a putative prime tail

A resultant modulo 3 controls fixed lags. For larger lags the growth
of the tower controls the whole product of common divisors. No
reciprocity hypothesis is needed. The last application to simple
skipped prime factors uses an explicit abc hypothesis.
-/

open Polynomial Mullin AutonomousBranch SylvesterTower CubicDescent IncompatiblePrimes

noncomputable section
namespace AuxiliaryOverlap

/-- If b*t = c*a, evaluation at t gives c^(2^k) times the k-th
accumulator of the tower from a. -/
def scaled (b c : ℕ) : ℕ → ℤ[X]
  | 0 => C (b:ℤ)*X
  | k+1 => scaled b c k * (scaled b c k + C ((c:ℤ)^(2^k)))

def endpoint (b c k : ℕ) : ℤ[X] := scaled b c k + C ((c:ℤ)^(2^k))

theorem eval_scaled {a b c t : ℕ} (ht : b*t = c*a) (k : ℕ) :
    (scaled b c k).eval (t:ℤ) = (c:ℤ)^(2^k) * acc a k := by
  induction k with
  | zero =>
    simp only [scaled,eval_mul,eval_C,eval_X,pow_zero,pow_one]
    exact_mod_cast ht
  | succ k ih =>
    rw [scaled,eval_mul,eval_add,eval_C,ih,acc,pow_succ,pow_mul]
    push_cast
    ring

theorem eval_endpoint {a b c t : ℕ} (ht : b*t = c*a) (k : ℕ) :
    (endpoint b c k).eval (t:ℤ) = (c:ℤ)^(2^k) * tower (a+1) k := by
  rw [endpoint,eval_add,eval_C,eval_scaled ht,tower_eq,Nat.cast_add,Nat.cast_one]
  ring

private theorem reduces {b c : ℕ} (hb : 3 ∣ b) (k : ℕ) :
    (scaled b c k).map (Int.castRingHom (ZMod 3)) = 0 := by
  induction k with
  | zero =>
    rw [scaled,Polynomial.map_mul,Polynomial.map_C]
    have he : Int.castRingHom (ZMod 3) (b:ℤ) = 0 := by
      simpa using (ZMod.natCast_eq_zero_iff b 3).mpr hb
    rw [he,map_zero,zero_mul]
  | succ k ih => simp [scaled,ih]

/-- Every common divisor of the two integer values divides a single
nonzero integer independent of the starting point. -/
theorem fixed {b c : ℕ} (hb : 3 ∣ b) (hc : ¬3 ∣ c)
    {F : ℤ[X]} (hF : (F.leadingCoeff : ZMod 3) ≠ 0) (k : ℕ) :
    ∃ R : ℕ, 0 < R ∧ ∀ a t r : ℕ, b*t = c*a →
      r ∣ (F.eval (t:ℤ)).natAbs → r ∣ tower (a+1) k → r ∣ R := by
  let G := endpoint b c k
  let R := resultant F G F.natDegree (G.natDegree+1)
  let φ := Int.castRingHom (ZMod 3)
  have he : G.map φ = C (φ ((c:ℤ)^(2^k))) := by
    unfold G
    rw [endpoint,Polynomial.map_add,Polynomial.map_C,reduces hb,zero_add]
  have hn : φ R ≠ 0 := by
    unfold R
    rw [← resultant_map_map,he,resultant_C_right,coeff_map,map_pow]
    have hv : φ (c:ℤ) ≠ 0 := by
      simpa [φ] using (ZMod.natCast_eq_zero_iff c 3).not.mpr hc
    exact mul_ne_zero (pow_ne_zero _ hF) (pow_ne_zero _ (pow_ne_zero _ hv))
  refine ⟨R.natAbs,Int.natAbs_pos.mpr (fun h => hn (by rw [h,map_zero])),?_⟩
  intro a t r ht hd hv
  obtain ⟨u,v,_,_,hu⟩ := exists_mul_add_mul_eq_C_resultant F G le_rfl
    (Nat.le_succ _) (Or.inr (Nat.succ_ne_zero _))
  have hz := congrArg (Polynomial.eval (t:ℤ)) hu
  rw [eval_add,eval_mul,eval_mul,eval_C] at hz
  change _ + G.eval (t:ℤ)*v.eval (t:ℤ) = R at hz
  rw [← Int.natCast_dvd,← hz,show G = endpoint b c k from rfl,eval_endpoint ht]
  exact dvd_add (dvd_mul_of_dvd_left (Int.natCast_dvd.mpr hd) _)
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hv) _) _)

private theorem growth (F : ℤ[X]) :
    ∃ B d : ℕ, ∀ t : ℕ, 1 ≤ t → (F.eval (t:ℤ)).natAbs ≤ B*t^d := by
  induction F using Polynomial.induction_on' with
  | monomial n a =>
    exact ⟨a.natAbs,n,fun t _ => by simp [eval_monomial,Int.natAbs_mul,Int.natAbs_pow]⟩
  | add f g hf hg =>
    obtain ⟨B,d,hf⟩ := hf
    obtain ⟨A,e,hg⟩ := hg
    refine ⟨B+A,d+e,fun t ht => ?_⟩
    rw [eval_add,add_mul]
    exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add
      ((hf t ht).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right ht (by omega))))
      ((hg t ht).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right ht (by omega)))))

/-- For any fixed exponent the gcd raised to that power is smaller
than the term. The lower bound on a is uniform in the lag. -/
theorem small_gcd (e : ℕ) {b c : ℕ} (hb : 3 ∣ b) (hb' : 0 < b) (hc : ¬3 ∣ c)
    {F : ℤ[X]} (hF : (F.leadingCoeff : ZMod 3) ≠ 0) :
    ∃ B : ℕ, ∀ a t : ℕ, B ≤ a → 0 < t → b*t = c*a →
      F.eval (t:ℤ) ≠ 0 → ∀ k : ℕ,
        Nat.gcd (F.eval (t:ℤ)).natAbs (tower (a+1) k) ^ e < tower (a+1) k := by
  choose R hr hr' using fixed hb hc hF
  obtain ⟨A,d,hA⟩ := growth (F^e)
  refine ⟨max (A*c^d+1) ((Finset.range d).sup (fun k => R k ^ e)),?_⟩
  intro a t ha ht he hn k
  have ha' : 0 < a := by omega
  have hlt := TowerOverlap.lower a k
  rcases lt_or_ge k d with hk|hk
  · have hh := Nat.le_of_dvd (hr k)
      (hr' k a t _ he (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _))
    have hu := Finset.le_sup (f := fun i => R i ^ e) (Finset.mem_range.mpr hk)
    exact lt_of_le_of_lt (Nat.pow_le_pow_left hh e) (lt_of_le_of_lt
      (hu.trans ((le_max_right _ _).trans ha))
      ((Nat.le_self_pow (by positivity : 2^k ≠ 0) a).trans_lt hlt))
  · have hh := Nat.le_of_dvd (Int.natAbs_pos.mpr hn)
      (Nat.gcd_dvd_left _ (tower (a+1) k))
    have hu : t ≤ c*a := he ▸ Nat.le_mul_of_pos_left t hb'
    have hbound : A*t^d ≤ a^(2^k) := calc
      _ ≤ A*(c*a)^d := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hu _)
      _ = a^d*(A*c^d) := by rw [mul_pow]; ring
      _ ≤ a^d*a := Nat.mul_le_mul_left _ (by omega)
      _ = a^(d+1) := (pow_succ _ _).symm
      _ ≤ a^(2^k) := Nat.pow_le_pow_right ha' (by have : k < 2^k := Nat.lt_two_pow_self; omega)
    have hv := hA t ht
    rw [eval_pow,Int.natAbs_pow] at hv
    exact ((Nat.pow_le_pow_left hh e).trans (hv.trans hbound)).trans_lt hlt

/-- The extra factor in the product of all candidates divided by the
selected product stays constant throughout a prime run. -/
theorem ratio {N n : ℕ} (hn : N ≤ n)
    (h : ∀ i, N < i → i ≤ n → (prod i+1).Prime) :
    prod (N+1)*parameter n = parameter N*prod (n+1) := by
  induction n, hn using Nat.le_induction with
  | base => exact mul_comm _ _
  | succ n hn ih =>
    have he : parameter (n+1) = parameter n * (prod (n+1)+1) := by
      rw [parameter,parameter,Finset.prod_range_succ,mul_assoc]
    rw [he,← mul_assoc,ih (fun i hi hi' => h i hi (by omega)),prod_succ (n+1),seq_succ,
      euclid_minFac_self_of_prime (h (n+1) (by omega) le_rfl),mul_assoc]

/-- The estimate includes the first composite endpoint of a finite run.
There are no conditions on the rest of the sequence. -/
theorem finite_bound (N e : ℕ) {F : ℤ[X]} (hF : (F.leadingCoeff : ZMod 3) ≠ 0) :
    ∃ B, ∀ n ≥ B, F.eval (parameter n : ℤ) ≠ 0 → ∀ i > n,
      (∀ j, N < j → j < i → (prod j+1).Prime) →
      Nat.gcd (F.eval (parameter n : ℤ)).natAbs (prod i+1) ^ e < prod i+1 := by
  have hb : 0 < prod (N+1) := by have := prod_ge_two (N+1); omega
  obtain ⟨B,hB⟩ := small_gcd e (EuclidClasses.three_dvd_prod (by omega : 1 ≤ N+1))
    hb (no_three N) hF
  refine ⟨max N B,?_⟩
  intro n hn hne i hi h
  obtain ⟨k,rfl⟩ : ∃ k, i = n+1+k := ⟨i-(n+1),by omega⟩
  rw [TowerOverlap.agrees (show PrimeRun.Run (n+1) k from fun j hj => h _ (by omega) (by omega))]
  exact hB _ _ ((show B ≤ n+1 by omega).trans (prod_strictMono.id_le (n+1)))
    (Nat.pos_of_ne_zero (by intro hz; have := no_three n; simp [hz] at this))
    (ratio (by omega : N ≤ n) (fun j hj hj' => h j hj (by omega))) hne k

/-- On a prime tail, for any fixed polynomial whose leading coefficient
survives mod 3, all sufficiently late nonzero auxiliary values are
coprime to every strictly later candidate. -/
theorem separation {N : ℕ} (h : PerpetualPrimality N) {F : ℤ[X]}
    (hF : (F.leadingCoeff : ZMod 3) ≠ 0) :
    ∃ B, ∀ n ≥ B, F.eval (parameter n : ℤ) ≠ 0 → ∀ i > n,
      (prod i+1).Coprime (F.eval (parameter n : ℤ)).natAbs := by
  obtain ⟨B,hB⟩ := finite_bound N 1 hF
  refine ⟨max N B,?_⟩
  intro n hn hne i hi
  apply (h i (by omega)).coprime_iff_not_dvd.mpr
  intro hd
  have hh := hB n (by omega) hne i hi (fun j hj _ => h j hj.le)
  rw [Nat.gcd_eq_right hd,pow_one] at hh
  exact lt_irrefl _ hh

def W (n : ℕ) := value ((parameter n)^3)

private def aux : ℤ[X] :=
  X^12 + (Polynomial.C 3*X^9 + Polynomial.C 5*X^6 + Polynomial.C 3*X^3 + Polynomial.C 1)

private theorem monic : aux.Monic := by
  unfold aux
  apply monic_X_pow_add
  apply (degree_lt_iff_coeff_zero _ _).mpr
  intro m hm
  simp only [coeff_add,coeff_C_mul,coeff_X_pow,coeff_C]
  simp [show m ≠ 9 by omega,show m ≠ 6 by omega,show m ≠ 3 by omega,show m ≠ 0 by omega]

private theorem eval_aux (n : ℕ) : aux.eval (parameter n : ℤ) = ↑(W n) := by
  simp only [aux,W,value,eval_add,eval_mul,eval_C,eval_pow,eval_X]
  push_cast
  ring

/-- On the all-prime branch the disjointness for W extends to the
entire sequence, including all earlier skipped factors. -/
theorem all_coprime {N : ℕ} (h : PerpetualPrimality N) :
    ∃ B, ∀ n ≥ B, ∀ i, (prod i+1).Coprime (W n) := by
  obtain ⟨B,hB⟩ := separation (F := aux) h (by rw [monic.leadingCoeff]; norm_num)
  refine ⟨B,fun n hn i => ?_⟩
  rcases le_or_gt i n with hi|hi
  · apply Nat.coprime_of_dvd
    intro p hp hpd hW
    exact fresh_of_dvd hp hW i hi hpd
  · have hh := hB n hn (by rw [eval_aux]; unfold W value; positivity) i hi
    rwa [eval_aux,Int.natAbs_natCast] at hh

/-- A common factor suffices. There is no character condition or
requirement that the factor be selected. -/
theorem floor_of_overlap
    (h : ∀ B, ∃ n ≥ B, ∃ i, 1 < Nat.gcd (W n) (prod i+1)) :
    InfinitelyManyComposite := by
  rw [infinitelyManyComposite_iff_no_perpetual_primality]
  intro N hpp
  obtain ⟨B,hB⟩ := all_coprime hpp
  obtain ⟨n,hn,i,hi⟩ := h B
  exact hi.ne ((hB n hn i).symm.gcd_eq_one.symm)

open Finset

/-- Bound each early factor by a different prime candidate in the run.
The initial product is still available for the remaining factors. -/
private theorem initial {n k d : ℕ} (hr : PrimeRun.Run n k) (v : ℕ → ℕ)
    (hv : ∀ j, j+d < k → v j ≤ prod (n+(j+d))+1) :
    (∏ j ∈ range (k-d), v j) * prod n ≤ prod (n+k) := by
  by_cases hk : d ≤ k
  · have hh (l : ℕ) (hl : d+l ≤ k) :
        (∏ j ∈ range l, v j) * prod n ≤ prod (n+(d+l)) := by
      induction l with
      | zero => simpa using prod_strictMono.monotone (Nat.le_add_right n d)
      | succ l ih =>
        rw [prod_range_succ,mul_right_comm,← Nat.add_assoc d l 1,← Nat.add_assoc n (d+l) 1,
          prod_succ,seq_succ,euclid_minFac_self_of_prime (hr (d+l) (by omega))]
        apply Nat.mul_le_mul (ih (by omega))
        rw [add_comm d l]
        exact hv _ (by omega)
    simpa [Nat.add_sub_of_le hk] using hh (k-d) (by omega)
  rw [Nat.sub_eq_zero_of_le (by omega : k ≤ d),prod_range_zero,one_mul]
  exact prod_strictMono.monotone (Nat.le_add_right _ _)

/-- Uniformly over arbitrarily long prime runs, the product of all
the gcds with the endpoint, raised to any prescribed fixed power, is
smaller than the endpoint. The endpoint itself may be composite. -/
theorem run_bound (e : ℕ) {b c : ℕ} (hb : 3 ∣ b) (hb' : 0 < b) (hc : ¬3 ∣ c)
    {F : ℤ[X]} (hF : (F.leadingCoeff : ZMod 3) ≠ 0) :
    ∃ B, ∀ n ≥ B, ∀ k, PrimeRun.Run n k → ∀ t : ℕ → ℕ,
      (∀ j ≤ k, b*t j = c*prod (n+j)) →
      (∀ j ≤ k, F.eval (t j : ℤ) ≠ 0) →
      (∏ j ∈ range (k+1), Nat.gcd (F.eval (t j : ℤ)).natAbs (prod (n+k)+1)) ^ e <
        prod (n+k)+1 := by
  choose R hR hfix using fixed hb hc hF
  obtain ⟨A,d,hA⟩ := growth (F^e)
  let M := (range (d+1)).sup R + 1
  refine ⟨max (A*c^d+1) (M^(e*(d+1))),?_⟩
  intro n hn k hr t ht hz
  let v (j : ℕ) := Nat.gcd (F.eval (t j : ℤ)).natAbs (prod (n+k)+1) ^ e
  have he (j l : ℕ) (hj : j+l ≤ k) :
      prod (n+(j+l))+1 = tower (prod (n+j)+1) l := by
    rw [← Nat.add_assoc]
    exact TowerOverlap.agrees (fun i hi => by rw [Nat.add_assoc]; exact hr _ (by omega))
  have hi (j : ℕ) (hj : j+d < k) : v j ≤ prod (n+(j+d))+1 := by
    let a := prod (n+j)
    have ha : A*c^d+1 ≤ a := (le_max_left _ _).trans
      (hn.trans ((Nat.le_add_right _ _).trans (prod_strictMono.id_le (n+j))))
    have hu : t j ≤ c*a := (ht j (by omega)) ▸ Nat.le_mul_of_pos_left _ hb'
    have hpos : 0 < t j := by
      by_contra! h
      have hh := ht j (by omega)
      rw [show t j = 0 by omega,mul_zero] at hh
      have hc0 := (mul_eq_zero.mp hh.symm).resolve_right (by have := prod_ge_two (n+j); omega)
      exact hc (by rw [hc0]; exact dvd_zero _)
    have hf := hA (t j) hpos
    rw [eval_pow,Int.natAbs_pow] at hf
    rw [he j d hj.le]
    apply le_trans _ (TowerOverlap.lower _ _).le
    calc
      _ ≤ (F.eval (t j : ℤ)).natAbs ^ e := Nat.pow_le_pow_left
        (Nat.le_of_dvd (Int.natAbs_pos.mpr (hz j (by omega))) (Nat.gcd_dvd_left _ _)) _
      _ ≤ A*(c*a)^d := hf.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hu _))
      _ = a^d*(A*c^d) := by rw [mul_pow]; ring
      _ ≤ a^d*a := Nat.mul_le_mul_left _ (by omega)
      _ = a^(d+1) := (pow_succ _ _).symm
      _ ≤ a^(2^d) := Nat.pow_le_pow_right (by omega) Nat.lt_two_pow_self
  let L := k-d
  let r := k+1-L
  have hL : L+r = k+1 := by unfold r L; omega
  have hv (j : ℕ) (hj : j ∈ range r) : v (L+j) ≤ M^e := by
    have hu : j < r := mem_range.mp hj
    let l := k-(L+j)
    have hl : L+j+l = k := by unfold l; omega
    have hd : l ≤ d := by unfold l L; omega
    apply Nat.pow_le_pow_left
    apply le_trans _ (Nat.le_succ_of_le (Finset.le_sup (f := R)
      (mem_range.mpr (show l < d+1 by omega))))
    apply Nat.le_of_dvd (hR l)
    apply hfix l _ _ _ (ht _ (by omega)) (Nat.gcd_dvd_left _ _)
    rw [← he (L+j) l hl.le,hl]
    exact Nat.gcd_dvd_right _ _
  have hw : (∏ j ∈ range r, v (L+j)) ≤ prod n := calc
    _ ≤ ∏ _j ∈ range r, M^e := Finset.prod_le_prod hv
    _ = M^(e*r) := by rw [prod_const,card_range,pow_mul]
    _ ≤ M^(e*(d+1)) := Nat.pow_le_pow_right (Nat.succ_pos _)
      (Nat.mul_le_mul_left _ (by unfold r L; omega))
    _ ≤ prod n := (le_max_right _ _).trans (hn.trans (prod_strictMono.id_le n))
  rw [← Finset.prod_pow]
  change (∏ j ∈ range (k+1), v j) < _
  rw [← hL,prod_range_add]
  exact Nat.lt_succ_of_le ((Nat.mul_le_mul_left _ hw).trans (initial hr v hi))

private theorem outside {u : ℕ → ℕ} {m k : ℕ}
    (hu : (∏ j ∈ range (k+1), Nat.gcd (u j) (prod m+1)) < PrimeRun.skipped m) :
    ∃ p : ℕ, p.Prime ∧ Mullin.seq (m+1) < p ∧ p ∣ prod m+1 ∧
      ¬p^2 ∣ prod m+1 ∧ ∀ j ≤ k, ¬p ∣ u j := by
  let G := ∏ j ∈ range (k+1), Nat.gcd (u j) (prod m+1)
  have hg : G ≠ 0 := (Finset.prod_pos fun _ _ =>
    Nat.gcd_pos_of_pos_right _ (Nat.succ_pos _)).ne'
  by_contra! h
  apply hu.not_ge
  apply Nat.le_of_dvd (show 0 < G from Nat.pos_of_ne_zero hg)
  unfold PrimeRun.skipped EuclidRadical.simple
  refine (prod_dvd_prod_of_subset _ G.primeFactors id ?_).trans (Nat.prod_primeFactors_dvd _)
  intro p hp
  obtain ⟨hp,hs,h2⟩ := mem_filter.mp hp
  obtain ⟨hp,hd,-⟩ := Nat.mem_primeFactors.mp hp
  have hl : Mullin.seq (m+1) < p := by
    refine lt_of_le_of_ne ?_ (fun he => hs (he ▸ dvd_rfl))
    rw [seq_succ]
    exact Euclid.minFac_min' _ p (by have := prod_ge_two m; omega) hp.two_le hd
  obtain ⟨j,hj,hv⟩ := h p hp hl hd h2
  exact Nat.mem_primeFactors.mpr ⟨hp,(Nat.dvd_gcd hv hd).trans
    (dvd_prod_of_mem _ (mem_range.mpr (by omega : j < k+1))),hg⟩

/-- At the first composite after at least two prime candidates, one
simple skipped prime avoids all the auxiliary values in the run. The
threshold depends on F alone. The abc input is checked on PF1. -/
theorem skipped_outside (abc : TowerMarks.ABC) {F : ℤ[X]} (hF : (F.leadingCoeff : ZMod 3) ≠ 0) :
    ∃ B, ∀ n ≥ B, ∀ k ≥ 2, PrimeRun.Run n k → ¬(prod (n+k)+1).Prime →
      (∀ j ≤ k, F.eval (↑(prod (n+j)/3) : ℤ) ≠ 0) →
      ∃ p : ℕ, p.Prime ∧ Mullin.seq (n+k+1) < p ∧ p ∣ prod (n+k)+1 ∧
        ¬p^2 ∣ prod (n+k)+1 ∧ ∀ j ≤ k, ¬p ∣ (F.eval (↑(prod (n+j)/3) : ℤ)).natAbs := by
  obtain ⟨B,hB⟩ := run_bound 5 (dvd_refl 3) (by decide) (by decide : ¬3 ∣ 1) hF
  obtain ⟨A,hA⟩ := Filter.eventually_atTop.1
    (PrimeRun.after_two abc (by norm_num : (0:ℝ) ≤ 1/5) (by norm_num))
  refine ⟨A+B+1,?_⟩
  intro n hn k hk hr hc hz
  have hs : prod (n+k)+1 ≤ PrimeRun.skipped (n+k)^5 := by
    have hu : PrimeRun.Run (n+(k-2)) 2 := by
      intro i hi
      rw [Nat.add_assoc]
      exact hr _ (by omega)
    have hv := hA _ (by omega : A ≤ n+(k-2)) hu
    rw [show n+(k-2)+2 = n+k by omega] at hv
    have hp := PrimeRun.skipped_pos (n+k)
    by_contra! h
    have hl := Real.log_le_log (by positivity : 0 < (PrimeRun.skipped (n+k):ℝ)^5)
      (show (PrimeRun.skipped (n+k):ℝ)^5 ≤ (↑(prod (n+k)+1:ℕ) : ℝ) by exact_mod_cast h.le)
    rw [Real.log_pow,Nat.cast_ofNat] at hl
    linarith only [hl,hv hc]
  apply outside (u := fun j => (F.eval (↑(prod (n+j)/3) : ℤ)).natAbs)
  have hg := hB n (by omega) k hr (fun j => prod (n+j)/3) (fun j _ => by
    rw [one_mul,Nat.mul_div_cancel' (EuclidClasses.three_dvd_prod (by omega : 1 ≤ n+j))]) hz
  by_contra! h
  exact hg.not_ge (hs.trans (Nat.pow_le_pow_left h 5))

/-- The excluded-prime construction applied to the selected product
with its single factor 3 removed. -/
def selectedValue (n : ℕ) := value ((prod n/3)^3)

private theorem eval_selected (i : ℕ) :
    aux.eval (↑(prod i/3) : ℤ) = ↑(selectedValue i) := by
  simp only [aux,selectedValue,value,eval_add,eval_mul,eval_C,eval_pow,eval_X]
  push_cast
  ring

/-- A common factor with this version of the auxiliary value localizes
a composite to the interval beginning at the very same index. -/
theorem selected_window :
    ∃ B, ∀ n ≥ B, ∀ i ≥ n, 1 < Nat.gcd (selectedValue n) (prod i+1) →
      ∃ j, n ≤ j ∧ j ≤ i ∧ ¬(prod j+1).Prime := by
  obtain ⟨B,hB⟩ := small_gcd 1 (dvd_refl 3) (by decide) (by decide : ¬3 ∣ 1)
    (F := aux) (by rw [monic.leadingCoeff]; norm_num)
  refine ⟨B+3,?_⟩
  intro n hn i hi hg
  by_contra! h
  have hp := h i hi le_rfl
  have hd : prod i+1 ∣ selectedValue n := by
    by_contra hh
    exact hg.ne (hp.coprime_iff_not_dvd.mpr hh).symm.gcd_eq_one.symm
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hi
  have hr : PrimeRun.Run n k := fun j hj => h _ (by omega) (by omega)
  have hn' : B+3 ≤ prod n := hn.trans (prod_strictMono.id_le n)
  have hv := hB (prod n) (prod n/3) (by omega) (by omega)
    (by rw [one_mul,Nat.mul_div_cancel' (EuclidClasses.three_dvd_prod (by omega : 1 ≤ n))])
    (by rw [eval_selected]; unfold selectedValue value; positivity) k
  rw [eval_selected,Int.natAbs_natCast,← TowerOverlap.agrees hr,Nat.gcd_eq_right hd,pow_one] at hv
  exact lt_irrefl _ hv

theorem after_run (abc : TowerMarks.ABC) :
    ∃ B, ∀ n ≥ B, ∀ k ≥ 2, PrimeRun.Run n k → ¬(prod (n+k)+1).Prime →
      ∃ p : ℕ, p.Prime ∧ Mullin.seq (n+k+1) < p ∧ p ∣ prod (n+k)+1 ∧
        ¬p^2 ∣ prod (n+k)+1 ∧ ∀ j ≤ k, ¬p ∣ selectedValue (n+j) := by
  obtain ⟨B,hB⟩ := skipped_outside abc (F := aux) (by rw [monic.leadingCoeff]; norm_num)
  refine ⟨B,fun n hn k hk hr hc => ?_⟩
  have h := hB n hn k hk hr hc (by
    intro j _
    rw [eval_selected]
    unfold selectedValue value
    positivity)
  simpa only [eval_selected,Int.natAbs_natCast] using h

/-- After the first discarded cofactor, the rational factor relating
the products has a nontrivial denominator in this direction. -/
theorem parameter_large (N : ℕ) (hN : 3 ≤ N) : prod (N+1) < parameter N := by
  induction N, hN using Nat.le_induction with
  | base =>
    have h₁ : prod 1 = 6 := by rw [prod_succ,prod_zero,seq_one]
    have h₂ : prod 2 = 42 := by rw [prod_succ,h₁,seq_two]
    have h₃ : prod 3 = 1806 := by rw [prod_succ,h₂,seq_three]
    rw [prod_succ,h₃,seq_four,parameter,Finset.prod_range_succ,Finset.prod_range_succ,
      Finset.prod_range_succ,Finset.prod_range_zero,h₁,h₂,h₃]
    norm_num
  | succ n _ ih =>
    have he : parameter (n+1) = parameter n * (prod (n+1)+1) := by
      rw [parameter,parameter,Finset.prod_range_succ,mul_assoc]
    rw [he,prod_succ (n+1)]
    exact Nat.mul_lt_mul_of_lt_of_le ih
      (Nat.le_of_dvd (Nat.succ_pos _) (seq_dvd_succ_prod _))
      (by have := (seq_isPrime (n+2)).1; omega)

/-- On the prime tail the ratio can be written with coprime terms
b,c and with c strictly larger than b. -/
private theorem reduced_ratio {N : ℕ} (h : PerpetualPrimality N) (hN : 3 ≤ N) :
    ∃ b c : ℕ, b.Coprime c ∧ 1 < c ∧
      ∀ n ≥ N, b*parameter n = c*prod (n+1) := by
  let a := prod (N+1)
  let t := parameter N
  let d := a.gcd t
  have ha : 0 < a := by have := prod_ge_two (N+1); unfold a; omega
  have hd : 0 < d := Nat.gcd_pos_of_pos_left _ ha
  have he : a/d < t/d :=
    (Nat.div_lt_div_right hd.ne' (Nat.gcd_dvd_right _ _)).mpr (parameter_large N hN)
  have he' : 0 < a/d := Nat.div_pos (Nat.le_of_dvd ha (Nat.gcd_dvd_left _ _)) hd
  refine ⟨a/d,t/d,Nat.coprime_div_gcd_div_gcd hd,by omega,?_⟩
  intro n hn
  apply Nat.eq_of_mul_eq_mul_left hd
  rw [← mul_assoc,← mul_assoc d,Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _),
    Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)]
  exact ratio hn (fun i hi _ => h i hi.le)

private def scale (c : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => c * scale c k ^ 2

/-- On the prime branch, t ↦ t(1+bt/c). Clear all denominators. -/
private def shift (b c : ℕ) : ℕ → ℤ[X]
  | 0 => X
  | k+1 => shift b c k * (C (b:ℤ)*shift b c k + C (↑(c * scale c k) : ℤ))

private theorem shift_eval {N b c : ℕ}
    (hr : ∀ i ≥ N, b*parameter i = c*prod (i+1)) {n : ℕ} (hn : N ≤ n) (k : ℕ) :
    (shift b c k).eval (parameter n : ℤ) = ↑(scale c k * parameter (n+k)) := by
  induction k with
  | zero => simp [shift,scale]
  | succ k ih =>
    have hu : parameter (n+(k+1)) = parameter (n+k) * (prod (n+k+1)+1) := by
      rw [← Nat.add_assoc,parameter,parameter,Finset.prod_range_succ,mul_assoc]
    rw [shift,eval_mul,eval_add,eval_C,eval_mul,eval_C,ih,hu,scale]
    push_cast
    have he : (b:ℤ)*parameter (n+k) = c*(prod (n+k+1):ℤ) := by
      exact_mod_cast hr (n+k) (by omega)
    linear_combination ↑(parameter (n+k)) * (scale c k : ℤ)^2 * he

private def shifted (b c k : ℕ) : ℤ[X] :=
  let Z := shift b c k
  let S := C (scale c k : ℤ)
  Z^12 + (C 3*Z^9*S^3 + C 5*Z^6*S^6 + C 3*Z^3*S^9 + S^12)

private theorem shifted_eval {N b c : ℕ}
    (hr : ∀ i ≥ N, b*parameter i = c*prod (i+1)) {n : ℕ} (hn : N ≤ n) (k : ℕ) :
    (shifted b c k).eval (parameter n : ℤ) = (scale c k : ℤ)^12 * W (n+k) := by
  simp only [shifted,W,value,eval_add,eval_mul,eval_pow,eval_C,shift_eval hr hn]
  push_cast
  ring

private theorem reduces_shift {b c p : ℕ} [Fact p.Prime] (hp : p ∣ c) (hb : ¬p ∣ b)
    (k : ℕ) : ∃ u : ZMod p, u ≠ 0 ∧
      (shift b c k).map (Int.castRingHom (ZMod p)) = C u * X^(2^k) := by
  let φ := Int.castRingHom (ZMod p)
  induction k with
  | zero => exact ⟨1,one_ne_zero,by simp [shift]⟩
  | succ k ih =>
    obtain ⟨u,hu,he⟩ := ih
    have hv : φ (b:ℤ) ≠ 0 := by simpa [φ] using (ZMod.natCast_eq_zero_iff b p).not.mpr hb
    have hz : φ (↑(c * scale c k) : ℤ) = 0 := by
      rw [Nat.cast_mul,map_mul,show φ (c:ℤ) = 0 by
        simpa [φ] using (ZMod.natCast_eq_zero_iff c p).mpr hp,zero_mul]
    refine ⟨φ (b:ℤ)*u^2,mul_ne_zero hv (pow_ne_zero _ hu),?_⟩
    rw [shift,Polynomial.map_mul,Polynomial.map_add,Polynomial.map_mul,
      Polynomial.map_C,Polynomial.map_C,he,hz,map_zero,add_zero,map_mul,map_pow,
      pow_succ 2 k,pow_mul]
    unfold φ
    ring

private theorem reduces_shifted {b c p k : ℕ} [Fact p.Prime] (hp : p ∣ c)
    (hb : ¬p ∣ b) (hk : 0 < k) : ∃ v : ZMod p, v ≠ 0 ∧
      (shifted b c k).map (Int.castRingHom (ZMod p)) = C v * X^(2^k*12) := by
  obtain ⟨u,hu,he⟩ := reduces_shift hp hb k
  have hd : p ∣ scale c k := by
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    rw [scale]
    exact dvd_mul_of_dvd_left hp _
  have hz : Int.castRingHom (ZMod p) (scale c k:ℤ) = 0 := by
    simpa using (ZMod.natCast_eq_zero_iff (scale c k) p).mpr hd
  refine ⟨u^12,pow_ne_zero _ hu,?_⟩
  simp only [shifted, Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,
    Polynomial.map_C,he,hz,map_zero,zero_pow (by decide : 3 ≠ 0),
    zero_pow (by decide : 6 ≠ 0),zero_pow (by decide : 9 ≠ 0),zero_pow (by decide : 12 ≠ 0),
    mul_zero,add_zero,mul_pow,← pow_mul,map_pow]

private theorem separation_resultant {b c p k : ℕ} [Fact p.Prime] (hp : p ∣ c)
    (hb : ¬p ∣ b) (hk : 0 < k) :
    ∃ R : ℕ, 0 < R ∧ ∀ x : ℤ, ∀ r : ℕ, r ∣ (aux.eval x).natAbs →
      (r:ℤ) ∣ (shifted b c k).eval x → r ∣ R := by
  let G := shifted b c k
  let j := 2^k*12
  let R := resultant aux G aux.natDegree (j+(G.natDegree+1))
  let φ := Int.castRingHom (ZMod p)
  obtain ⟨v,hv,he⟩ := reduces_shifted hp hb hk
  have hn : φ R ≠ 0 := by
    have hu : aux.coeff 0 = 1 := by simp [aux]
    have hh : aux.coeff aux.natDegree = 1 := monic.leadingCoeff
    have he' : G.map φ = C v*X^j := he
    unfold R
    rw [← resultant_map_map,he',resultant_C_mul_right,
      resultant_add_right_deg _ _ _ _ _ (by rw [natDegree_X_pow]),
      resultant_X_pow_right _ _ _ natDegree_map_le,
      coeff_map,coeff_map,hh,hu,map_one]
    exact mul_ne_zero (pow_ne_zero _ hv) (mul_ne_zero (by simp)
      (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (by simp)))
  refine ⟨R.natAbs,Int.natAbs_pos.mpr (fun h => hn (by rw [h,map_zero])),?_⟩
  intro x r hu hv
  obtain ⟨u,w,_,_,hh⟩ := exists_mul_add_mul_eq_C_resultant aux G le_rfl
    (show G.natDegree ≤ j+(G.natDegree+1) by omega) (Or.inr (by omega))
  have hz := congrArg (Polynomial.eval x) hh
  rw [eval_add,eval_mul,eval_mul,eval_C] at hz
  change _ + G.eval x*w.eval x = R at hz
  rw [← Int.natCast_dvd,← hz]
  exact dvd_add (dvd_mul_of_dvd_left (Int.natCast_dvd.mpr hu) _)
    (dvd_mul_of_dvd_left hv _)

/-- Along an eventual prime run, the gcd at each fixed nonzero lag
between auxiliary values is bounded by a constant depending on the lag
and the start. In particular every prime power above the bound has
to wait longer to occur again. -/
theorem lag {N : ℕ} (h : PerpetualPrimality N) (hN : 3 ≤ N) {k : ℕ} (hk : 0 < k) :
    ∃ R : ℕ, 0 < R ∧ ∀ n ≥ N, Nat.gcd (W n) (W (n+k)) ∣ R := by
  obtain ⟨b,c,hbc,hc,hr⟩ := reduced_ratio h hN
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd hc.ne'
  let : Fact p.Prime := ⟨hp⟩
  have hb : ¬p ∣ b := fun hv => hp.not_dvd_one
    ((Nat.dvd_gcd hv hd).trans (by rw [hbc.gcd_eq_one]))
  obtain ⟨R,hR,ht⟩ := separation_resultant hd hb hk
  refine ⟨R,hR,fun n hn => ht (parameter n) _ ?_ ?_⟩
  · rw [eval_aux,Int.natAbs_natCast]
    exact Nat.gcd_dvd_left _ _
  · rw [shifted_eval hr hn]
    exact dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)) _

private theorem big_power {u R : ℕ} (hR : 0 < R) (hu : R^(R+1) < u) :
    ∃ p : ℕ, p.Prime ∧ p ∣ u ∧ R < p^u.factorization p := by
  by_contra! h
  have hn : u ≠ 0 := by omega
  have he (p : ℕ) (hp : p ∈ u.primeFactors) : p^u.factorization p ≤ R :=
    h p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)
  have hc : u.primeFactors.card ≤ R+1 := by
    rw [← Finset.card_range (R+1)]
    apply Finset.card_le_card
    intro p hp
    have hh := (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hn
      (Nat.dvd_of_mem_primeFactors hp)
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le ((Nat.le_self_pow hh.ne' p).trans (he p hp)))
  have hb : u ≤ R^(R+1) := calc
    u = ∏ p ∈ u.primeFactors, p^u.factorization p := Nat.prod_primeFactors_pow_factorization hn
    _ ≤ ∏ _p ∈ u.primeFactors, R := Finset.prod_le_prod he
    _ = R^u.primeFactors.card := Finset.prod_const _
    _ ≤ _ := Nat.pow_le_pow_right hR hc
  exact hu.not_ge hb

/-- In every sufficiently late block of any prescribed length, choose a
different prime for each auxiliary value. Each prime misses the entire
candidate sequence and admits a two-step hit failing the cubic test. -/
theorem block {N : ℕ} (h : PerpetualPrimality N) (hN : 3 ≤ N) (L : ℕ) :
    ∃ B, ∀ n ≥ B, ∃ f : Fin L → ℕ, Function.Injective f ∧
      ∀ j, (f j).Prime ∧ f j ∣ W (n+j.val) ∧ (∀ i, ¬ f j ∣ prod i+1) ∧
        ∃ x : ZMod (f j), Rejects (f j) 2 x := by
  obtain ⟨B,hB⟩ := all_coprime h
  choose C' hC' hbound using fun k => lag h hN (Nat.succ_pos k)
  let R := (Finset.range L).sup C' + 1
  refine ⟨N+B+R^(R+1),?_⟩
  intro n hn
  have H (j : Fin L) : ∃ p : ℕ, p.Prime ∧ p ∣ W (n+j.val) ∧
      R < p^(W (n+j.val)).factorization p := by
    apply big_power (R := R) (Nat.succ_pos _)
    have h1 := parameter_large (n+j.val) (by omega)
    have h2 : n+j.val+1 ≤ prod (n+j.val+1) := prod_strictMono.id_le _
    have h3 := Nat.le_self_pow (by decide : 3 ≠ 0) (parameter (n+j.val))
    unfold W value
    omega
  choose f hf hd ht using H
  have diff (i j : Fin L) (hij : i < j) : f i ≠ f j := by
    intro he
    obtain ⟨k,hk⟩ : ∃ k, j.val = i.val+(k+1) := ⟨j.val-i.val-1, by omega⟩
    have hb := hbound k (n+i.val) (by omega)
    rw [Nat.add_assoc n i.val (k+1),← hk] at hb
    have hu : C' k < R := Nat.lt_succ_of_le
      (Finset.le_sup (f := C') (Finset.mem_range.mpr (show k<L by omega)))
    have hi := Nat.ordProj_dvd (W (n+i.val)) (f i)
    have hj := Nat.ordProj_dvd (W (n+j.val)) (f j)
    have hj' := ht j
    rw [← he] at hj hj'
    rcases le_total ((W (n+i.val)).factorization (f i))
        ((W (n+j.val)).factorization (f i)) with hl|hl
    · have hdg := Nat.dvd_gcd hi ((pow_dvd_pow (f i) hl).trans hj)
      exact (ht i).not_ge ((Nat.le_of_dvd (hC' k) (hdg.trans hb)).trans hu.le)
    · have hdg := Nat.dvd_gcd ((pow_dvd_pow (f i) hl).trans hi) hj
      exact hj'.not_ge ((Nat.le_of_dvd (hC' k) (hdg.trans hb)).trans hu.le)
  refine ⟨f,?_,?_⟩
  · intro i j he
    rcases lt_trichotomy i j with hh|hh|hh
    · exact (diff i j hh he).elim
    · exact hh
    · exact (diff j i hh he.symm).elim
  intro j
  let : Fact (f j).Prime := ⟨hf j⟩
  refine ⟨hf j,hd j,?_,IncompatiblePrimes.rejected (t := parameter (n+j.val)) (hd j)⟩
  intro i hi
  exact (hf j).not_dvd_one ((Nat.dvd_gcd hi (hd j)).trans
    (by rw [(hB (n+j.val) (by omega) i).gcd_eq_one]))

end AuxiliaryOverlap
