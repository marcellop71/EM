import EM.Population.CubicReturns
import EM.Population.PrimeRun

/-!
# How many earlier Euclid numbers can account for a tower term?

The full gcd with any one earlier candidate is bounded by the
(2^k+1)-st root of the term at positive depth k. This bound is
elementary. Combining it with the PF1 inputs bounds the number of
earlier stages needed to cover the primes surviving modulo three.
-/

open Filter Finset Mullin SylvesterTower CubicDescent HeadDynamics BackwardLevels
  EuclidRadical Real PrimeRun

namespace TowerOverlap

/-- Modulo every divisor of b+1, the positive levels agree with
those of the tower starting at the complementary factor w. -/
theorem reflect {b w k g : ℕ} (hw : 0 < w) (hk : 0 < k) (hg : g ∣ b+1) :
    g ∣ tower (b*w+1) k ↔ g ∣ tower w k := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  obtain ⟨v,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hw.ne'
  rw [← ZMod.natCast_eq_zero_iff,Nat.cast_add,Nat.cast_one,← eq_neg_iff_add_eq_zero] at hg
  rw [tower_eq,tower_eq,← ZMod.natCast_eq_zero_iff,← ZMod.natCast_eq_zero_iff]
  simp only [cast_acc,Function.iterate_succ_apply,Nat.cast_mul,Nat.cast_succ,hg]
  rw [show sylvWalk (-(1:ZMod g) * ((v:ZMod g)+1)) = sylvWalk (v:ZMod g) by
    unfold sylvWalk; ring]

private theorem upper {w : ℕ} (hw : 2 ≤ w) (k : ℕ) : tower w k ≤ w^(2^k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have ht := BackwardOrbit.two_le_tower hw k
    rw [tower_succ,pow_succ,pow_mul]
    apply le_trans _ (Nat.pow_le_pow_left ih 2)
    have h := Nat.sub_add_cancel (show 1 ≤ tower w k by omega)
    rw [sq]
    nlinarith

private theorem lower (a k : ℕ) : a^(2^k) < tower (a+1) k := by
  rw [tower_eq,Nat.lt_succ_iff]
  induction k with
  | zero => simp [acc]
  | succ k ih =>
    rw [acc,pow_succ,pow_mul,sq]
    exact Nat.mul_le_mul ih (ih.trans (Nat.le_succ _))

/-- The selected factor of the source cannot be in the gcd. -/
theorem gcd_bound {i n k : ℕ} (hi : i < n) (hk : 0 < k) :
    (Nat.gcd (prod i+1) (tower (prod n+1) k))^(2^k+1) < tower (prod n+1) k := by
  let T := tower (prod n+1) k
  let g := Nat.gcd (prod i+1) T
  have hb : g ∣ prod i+1 := Nat.gcd_dvd_left _ _
  have ht : g ∣ T := Nat.gcd_dvd_right _ _
  have ha : prod n ∣ acc (prod n) k := acc_dvd (prod n) (Nat.zero_le k)
  have hg : g ≤ prod i := by
    have hu := Nat.le_of_dvd (Nat.succ_pos _) hb
    by_contra! h
    have he : g = prod i+1 := by omega
    have hp : Mullin.seq (i+1) ∣ g := by
      rw [he,seq_succ]
      exact Euclid.minFac_dvd _ (by have := prod_ge_two i; omega)
    have hd := (seq_dvd_prod (i+1) n hi).trans ha
    have hv := hp.trans ht
    unfold T at hv
    rw [tower_eq] at hv
    exact (EuclidClasses.seq_nat_prime (i+1)).one_lt.ne' (Nat.dvd_one.mp ((Nat.dvd_add_right hd).mp hv))
  obtain ⟨w,hw⟩ := prod_dvd_prod_of_le hi.le
  have hw2 : 2 ≤ w := by
    have hs := prod_strictMono hi
    rw [hw] at hs
    nlinarith
  have hg' : g ≤ w^(2^k) := by
    apply le_trans _ (upper hw2 k)
    apply Nat.le_of_dvd (by have := BackwardOrbit.two_le_tower hw2 k; omega)
    apply (reflect (by omega : 0 < w) hk hb).mp
    rw [← hw]
    exact ht
  apply lt_of_le_of_lt _ (lower (prod n) k)
  change g^(2^k+1) ≤ _
  rw [pow_succ,hw,mul_pow]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left hg _) hg'

private theorem eval_tower (a k : ℕ) :
    (TowerMarks.tower k).eval ((2*(a+1):ℕ):ℤ) = ↑(2*TowerMarks.scale k*(acc a k+1)) := by
  induction k with
  | zero => simp [TowerMarks.tower,TowerMarks.scale,acc]
  | succ k ih =>
    rw [TowerMarks.tower,Polynomial.eval_comp,ih,TowerMarks.quad,Polynomial.eval_add,
      Polynomial.eval_pow,Polynomial.eval_sub,Polynomial.eval_C,Polynomial.eval_C,
      Polynomial.eval_X,TowerMarks.scale,acc]
    push_cast
    ring

private theorem restart (a j l : ℕ) : acc a (j+l) = acc (acc a j) l := by
  induction l with
  | zero => rfl
  | succ l ih => rw [← Nat.add_assoc,acc,ih,acc]

/-- A fixed final segment gives a uniform estimate for all larger depths. -/
theorem uniform_radical (abc : TowerMarks.ABC) {l : ℕ} (hl : 0 < l) {t : ℝ} (ht : 0 ≤ t)
    (ht' : t * 2^l < 2^l-1) :
    ∀ᶠ n : ℕ in atTop, ∀ k ≥ l, t * log (tower (prod n+1) k) <
      log (outside 1 (tower (prod n+1) k)) := by
  obtain ⟨A,hA⟩ := eventually_atTop.1 (radical_of_eval abc hl ht ht')
  filter_upwards [prod_strictMono.tendsto_atTop.eventually (eventually_ge_atTop A)] with n hn
  intro k hk
  let j := k-l
  have ha : prod n ≤ acc (prod n) j := by
    have hu := lower (prod n) j
    rw [tower_eq] at hu
    exact (Nat.le_self_pow (by positivity : 2^j ≠ 0) _).trans (Nat.le_of_lt_succ hu)
  rw [tower_eq,show k = j+l from (Nat.sub_add_cancel hk).symm,restart]
  exact hA _ (le_trans hn ha) _ (Nat.succ_pos _) (eval_tower _ _)

/-- If R covers the primes of multiplicity nonzero modulo three,
the other primes already occur at least three times. -/
theorem cube_cost {T R : ℕ} (ht : 0 < T) (hr : 0 < R)
    (h : ∀ q : ℕ, q.Prime → q ∣ T → ¬3 ∣ T.factorization q → q ∣ R) :
    outside 1 T ^ 3 ≤ T * R^2 := by
  unfold outside
  rw [← prod_pow]
  apply Nat.le_of_dvd (by positivity)
  refine prod_dvd_of_isRelPrime ?_ ?_
  · intro p hp q hq hne
    exact Nat.coprime_iff_isRelPrime.mp (((Nat.coprime_primes
      (Nat.mem_primeFactors.mp (mem_filter.mp hp).1).1
      (Nat.mem_primeFactors.mp (mem_filter.mp hq).1).1).mpr hne).pow 3 3)
  intro q hq
  obtain ⟨hp,hd,-⟩ := Nat.mem_primeFactors.mp (mem_filter.mp hq).1
  by_cases h3 : 3 ∣ T.factorization q
  · exact dvd_mul_of_dvd_left ((hp.pow_dvd_iff_le_factorization ht.ne').mpr
      (Nat.le_of_dvd (hp.factorization_pos_of_dvd ht.ne' hd) h3)) _
  rw [show (3:ℕ) = 2+1 by rfl,pow_succ']
  exact mul_dvd_mul hd (pow_dvd_pow_of_dvd (h q hp hd h3) 2)

private theorem log_gcds {n k : ℕ} (hk : 0 < k) {S : Finset ℕ} (hs : ∀ i ∈ S, i < n) :
    let T := tower (prod n+1) k
    (2^k + 1 : ℝ) * log (∏ i ∈ S, Nat.gcd (prod i+1) T : ℕ) ≤ S.card * log T := by
  intro T
  have hg (i : ℕ) : 0 < Nat.gcd (prod i+1) T := Nat.gcd_pos_of_pos_left _ (Nat.succ_pos _)
  rw [Nat.cast_prod,log_prod (fun i _ => by exact_mod_cast (hg i).ne'),mul_sum]
  have h (i : ℕ) (hi : i ∈ S) :
      (2^k+1:ℝ) * log (Nat.gcd (prod i+1) T) ≤ log T := by
    have := hg i
    have hu := log_le_log (by positivity : 0 < (Nat.gcd (prod i+1) T:ℝ)^(2^k+1))
      (show (Nat.gcd (prod i+1) T:ℝ)^(2^k+1) ≤ T by exact_mod_cast (gcd_bound (hs i hi) hk).le)
    rwa [log_pow,Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat] at hu
  simpa only [sum_const,nsmul_eq_mul] using sum_le_sum h

/-- A prime of multiplicity nonzero modulo three escaping a prescribed
list of earlier Euclid numbers. -/
def Escape (T : ℕ) (S : Finset ℕ) : Prop :=
  ∃ q : ℕ, q.Prime ∧ q ∣ T ∧ ¬3 ∣ T.factorization q ∧ ∀ i ∈ S, ¬q ∣ prod i+1

private theorem cover_cost {T R : ℕ} (ht : 0 < T) (hr : 0 < R)
    {D t : ℝ} (hd : 0 < D+1) (he : 3*t*(D+1) = 3*D-1)
    (hu : t * log T < log (outside 1 T))
    (h : ∀ q : ℕ, q.Prime → q ∣ T → ¬3 ∣ T.factorization q → q ∣ R) :
    (D-1) * log T < (D+1) * log R := by
  have hp := outside_pos 1 T
  have hb := log_le_log (by positivity : 0 < (outside 1 T:ℝ)^3)
    (show (outside 1 T:ℝ)^3 ≤ (T:ℝ)*R^2 by exact_mod_cast cube_cost ht hr h)
  rw [log_pow,log_mul (by positivity) (by positivity),log_pow,Nat.cast_ofNat,Nat.cast_ofNat] at hb
  have hx : 3*(t*log T) < log T + 2*log R := by linarith
  linarith only [mul_lt_mul_of_pos_left hx hd,congrArg (· * log T) he]

/-- For fixed l ≥ 2 the depth k can grow arbitrarily with n. The list
of earlier stages is also allowed to depend on n and k. -/
theorem uniform_escape (abc : TowerMarks.ABC) {l : ℕ} (hl : 2 ≤ l) :
    ∀ᶠ n : ℕ in atTop, ∀ k ≥ l, ∀ S : Finset ℕ, (∀ i ∈ S, i < n) →
      S.card * (2^l+1) ≤ (2^l-1)*(2^k+1) → Escape (tower (prod n+1) k) S := by
  let D := (2:ℝ)^l
  have hd : 4 ≤ D := by
    calc (4:ℝ) = 2^2 := by norm_num
      _ ≤ D := pow_le_pow_right₀ (by norm_num) hl
  let t := (3*D-1)/(3*(D+1))
  have ht : 0 ≤ t := div_nonneg (by linarith) (by linarith)
  have he : 3*t*(D+1) = 3*D-1 := by
    unfold t
    field_simp
  have hu : t*D < D-1 := by
    unfold t
    rw [div_mul_eq_mul_div,div_lt_iff₀ (by linarith)]
    linarith
  filter_upwards [uniform_radical abc (show 0 < l by omega) ht hu] with n hn
  intro k hk S hs hsize
  let T := tower (prod n+1) k
  let R := ∏ i ∈ S, Nat.gcd (prod i+1) T
  have ht' : 0 < T := by unfold T; rw [tower_eq]; omega
  have hr : 0 < R := prod_pos fun _ _ => Nat.gcd_pos_of_pos_left _ (Nat.succ_pos _)
  by_contra hm
  unfold Escape at hm
  push Not at hm
  have hcov (q : ℕ) (hp : q.Prime) (hq : q ∣ T) (h3 : ¬3 ∣ T.factorization q) : q ∣ R := by
    obtain ⟨i,hi,hb⟩ := hm q hp hq h3
    exact (Nat.dvd_gcd hb hq).trans (dvd_prod_of_mem (fun j => Nat.gcd (prod j+1) T) hi)
  have hb := cover_cost ht' hr (by linarith : 0 < D+1) he (hn k hk) hcov
  have hc : (S.card:ℝ)*(D+1) ≤ (D-1)*(2^k+1) := by
    have h1 : 1 ≤ (2:ℕ)^l := Nat.pos_of_ne_zero (by positivity)
    have hh := Nat.cast_le (α := ℝ) |>.mpr hsize
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub h1] at hh
    push_cast at hh
    exact hh
  have hg : (2^k+1:ℝ)*log R ≤ S.card*log T := log_gcds (by omega) hs
  linarith only [mul_lt_mul_of_pos_left hb (by positivity : 0 < (2:ℝ)^k+1),
    mul_le_mul_of_nonneg_left hg (by linarith : 0 ≤ D+1),
    mul_le_mul_of_nonneg_right hc (log_natCast_nonneg T)]

/-- For any fixed positive k, fewer than 2^k earlier stages cannot
cover these primes. Depth one uses the character calculation alone. -/
theorem fixed_escape (abc : TowerMarks.ABC) (hw : CubicReturns.Input) {k : ℕ} (hk : 0 < k) :
    ∀ᶠ n : ℕ in atTop, ∀ S : Finset ℕ, (∀ i ∈ S, i < n) →
      S.card < 2^k → Escape (tower (prod n+1) k) S := by
  by_cases hk' : 2 ≤ k
  · filter_upwards [uniform_escape abc hk'] with n hn
    intro S hs hc
    exact hn k le_rfl S hs (Nat.mul_le_mul_right _ (Nat.le_sub_one_of_lt hc))
  filter_upwards [eventually_ge_atTop 1] with n hn
  intro S hs hc
  have hc' : S.card ≤ 1 := by rw [show k = 1 by omega,pow_one] at hc; omega
  obtain ⟨i,hi,hin,hS⟩ : ∃ i, 1 ≤ i ∧ i ≤ n ∧ ∀ j ∈ S, j = 0 ∨ j = i := by
    by_cases h : ∃ i ∈ S, 1 ≤ i
    · obtain ⟨i,hi,hi'⟩ := h
      exact ⟨i,hi',(hs i hi).le,fun j hj => .inr (card_le_one.mp hc' j hj i hi)⟩
    push Not at h
    exact ⟨n,hn,le_rfl,fun j hj => .inl (by have := h j hj; omega)⟩
  obtain ⟨q,hq,-,hqi⟩ := CubicReturns.outside_source hw hi hin hk
  obtain ⟨hp,hd,h3,hq3⟩ := CubicReturns.spec hq
  refine ⟨q,hp,hd,h3,fun j hj => ?_⟩
  rcases hS j hj with rfl|rfl
  · intro hd'
    have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp hd'
    omega
  exact hqi

private theorem agrees {n k : ℕ} (hr : Run n k) :
    prod (n+k)+1 = tower (prod n+1) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [tower_succ,← ih (fun i hi => hr i (by omega)),← Nat.add_assoc n k 1,
      Nat.add_sub_cancel,prod_succ,seq_succ,
      AutonomousBranch.euclid_minFac_self_of_prime (hr k (Nat.lt_succ_self _)),mul_comm]

/-- Every intervening prime stage can also be excluded. -/
theorem on_run {n k : ℕ} (hr : Run n k) {S : Finset ℕ}
    (h : Escape (tower (prod n+1) k) S) :
    Escape (prod (n+k)+1) (S ∪ Ico n (n+k)) := by
  rw [← agrees hr] at h
  obtain ⟨q,hp,hd,h3,hq⟩ := h
  refine ⟨q,hp,hd,h3,fun i hi => ?_⟩
  rcases mem_union.mp hi with hi|hi
  · exact hq i hi
  obtain ⟨hni,hik⟩ := mem_Ico.mp hi
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hni
  have hj : Run n j := fun i hi => hr i (by omega)
  rw [agrees hr] at hd
  rw [agrees hj]
  intro hu
  have := TowerHits.hit_unique hp hu hd
  omega

/-- Uniformly in the run length, a sufficiently long prime run forces
a prime absent from the entire earlier list, of exponent nonzero mod 3. -/
theorem fresh (abc : TowerMarks.ABC) :
    ∀ᶠ n : ℕ in atTop, ∀ k ≥ 2, 5*n ≤ 3*(2^k+1) → Run n k →
      Escape (prod (n+k)+1) (range (n+k)) := by
  filter_upwards [uniform_escape abc (show 2 ≤ 2 by decide)] with n hn
  intro k hk hsize hr
  have h := on_run hr (hn k hk (range n) (fun _ hi => mem_range.mp hi)
    (by rw [card_range]; norm_num; omega))
  rwa [show range n ∪ Ico n (n+k) = range (n+k) by
    ext i; rw [mem_union,mem_range,mem_Ico,mem_range]; omega] at h

/-- Simple factors skipped by the greedy choice whose first appearance
as a divisor of a candidate is at this very stage. -/
noncomputable def newSkipped (j : ℕ) : Finset ℕ :=
  (prod j+1).primeFactors.filter fun q =>
    ¬q ∣ Mullin.seq (j+1) ∧ ¬q^2 ∣ prod j+1 ∧ ∀ i < j, ¬q ∣ prod i+1

private theorem skipped_le {n k : ℕ} (hr : Run n k) :
    skipped (n+k) ≤ (newSkipped (n+k)).prod id *
      ∏ i ∈ range n, Nat.gcd (prod i+1) (tower (prod n+1) k) := by
  let V := (newSkipped (n+k)).prod id
  let W := ∏ i ∈ range n, Nat.gcd (prod i+1) (tower (prod n+1) k)
  have hv : 0 < V := prod_pos fun _ h => (Nat.mem_primeFactors.mp (mem_filter.mp h).1).1.pos
  have hw : 0 < W := prod_pos fun _ _ => Nat.gcd_pos_of_pos_left _ (Nat.succ_pos _)
  apply Nat.le_of_dvd (Nat.mul_pos hv hw)
  unfold skipped simple
  refine (prod_dvd_prod_of_subset _ (V*W).primeFactors id ?_).trans (Nat.prod_primeFactors_dvd _)
  intro q hq
  obtain ⟨hu,hp,h2⟩ := mem_filter.mp hq
  obtain ⟨hpr,hd,-⟩ := Nat.mem_primeFactors.mp hu
  refine Nat.mem_primeFactors.mpr ⟨hpr,?_,(Nat.mul_pos hv hw).ne'⟩
  by_cases hh : ∀ i < n+k, ¬q ∣ prod i+1
  · exact dvd_mul_of_dvd_left (dvd_prod_of_mem id
      (show q ∈ newSkipped (n+k) from mem_filter.mpr ⟨hu,hp,h2,hh⟩)) W
  push Not at hh
  obtain ⟨i,hi,hold⟩ := hh
  rw [agrees hr] at hd
  have hin : i < n := by
    by_contra! h
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le h
    have hj : Run n j := fun i hi => hr i (by omega)
    rw [agrees hj] at hold
    have := TowerHits.hit_unique hpr hold hd
    omega
  exact dvd_mul_of_dvd_right ((Nat.dvd_gcd hold hd).trans
    (dvd_prod_of_mem (fun j => Nat.gcd (prod j+1) (tower (prod n+1) k)) (mem_range.mpr hin))) V

/-- After a long prime run even the first appearances among the skipped
simple factors have large product. The threshold is independent of k. -/
theorem skipped_mass (abc : TowerMarks.ABC) :
    ∀ᶠ n : ℕ in atTop, ∀ k ≥ 3, Run n k → ¬Nat.Prime (prod (n+k)+1) →
      ((2:ℝ)^k+1-2*n) * log (prod (n+k)+1:ℕ) ≤
        2*(2^k+1)*log ((newSkipped (n+k)).prod id : ℕ) := by
  obtain ⟨B,hB⟩ := eventually_atTop.1 (after_three abc)
  filter_upwards [eventually_ge_atTop B] with n hn
  intro k hk hr hc
  let j := n + (k-3)
  have he : j+3 = n+k := by unfold j; omega
  have hj : Run j 3 := by
    intro i hi
    rw [show j+i = n+(k-3+i) by unfold j; omega]
    exact hr _ (by omega)
  have hs := hB j (by unfold j; omega) hj
  rw [he] at hs
  let T := prod (n+k)+1
  let V := (newSkipped (n+k)).prod id
  let W := ∏ i ∈ range n, Nat.gcd (prod i+1) (tower (prod n+1) k)
  have hv : 0 < V := prod_pos fun _ h => (Nat.mem_primeFactors.mp (mem_filter.mp h).1).1.pos
  have hw : 0 < W := prod_pos fun _ _ => Nat.gcd_pos_of_pos_left _ (Nat.succ_pos _)
  have ht : 1 < T := by unfold T; have := prod_ge_two (n+k); omega
  have hl : T ≤ (V*W)^2 := (hs hc).trans (Nat.pow_le_pow_left (skipped_le hr) _)
  have hu := log_le_log (by positivity : 0 < (T:ℝ))
    (show (T:ℝ) ≤ ((V:ℝ)*W)^2 by exact_mod_cast hl)
  rw [log_pow,log_mul (by positivity) (by positivity),Nat.cast_ofNat] at hu
  have hg := log_gcds (n := n) (k := k) (S := range n) (by omega)
    (fun _ hi => mem_range.mp hi)
  dsimp only at hg
  rw [card_range] at hg
  conv_rhs at hg => rw [← agrees hr]
  change (2^k+1:ℝ) * log W ≤ n * log T at hg
  change ((2:ℝ)^k+1-2*n) * log T ≤ 2*(2^k+1)*log V
  linarith only [mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ (2:ℝ)^k+1),hg]

theorem fresh_skipped (abc : TowerMarks.ABC) :
    ∀ᶠ n : ℕ in atTop, ∀ k ≥ 3, 2*n ≤ 2^k → Run n k → ¬Nat.Prime (prod (n+k)+1) →
      ∃ q : ℕ, q.Prime ∧ Mullin.seq (n+k+1) < q ∧ q ∣ prod (n+k)+1 ∧
        ¬q^2 ∣ prod (n+k)+1 ∧ ∀ i < n+k, ¬q ∣ prod i+1 := by
  filter_upwards [skipped_mass abc] with n hn
  intro k hk hsize hr hc
  have hne : (newSkipped (n+k)).Nonempty := by
    by_contra h
    have hu := hn k hk hr hc
    rw [not_nonempty_iff_eq_empty.mp h,prod_empty,Nat.cast_one,log_one,mul_zero] at hu
    have ht : 1 < prod (n+k)+1 := by have := prod_ge_two (n+k); omega
    have hbound : 2*(n:ℝ) ≤ 2^k := by exact_mod_cast hsize
    exact hu.not_gt (mul_pos (by linarith) (log_pos (by exact_mod_cast ht)))
  obtain ⟨q,hq⟩ := hne
  obtain ⟨hm,hp,h2,hnew⟩ := mem_filter.mp hq
  obtain ⟨hpr,hd,-⟩ := Nat.mem_primeFactors.mp hm
  refine ⟨q,hpr,lt_of_le_of_ne ?_ (fun he => hp (he ▸ dvd_rfl)),hd,h2,hnew⟩
  rw [seq_succ]
  exact Euclid.minFac_min' _ _ (by have := prod_ge_two (n+k); omega) hpr.two_le hd

end TowerOverlap
