import EM.Population.TowerRadical

/-!
# Simple prime factors after a run of prime Euclid numbers

After k prime steps the next candidate is the value of a degree 2^k polynomial
in the starting candidate. Bounds here are eventual for each fixed k. No
assumption is made about how often prime runs or composite stages occur.
-/

open Filter Finset Mullin EuclidRadical TowerMarks Real

namespace PrimeRun

/-- All k candidates, beginning with the candidate at n, are prime. -/
def Run (n k : ℕ) : Prop := ∀ j < k, Nat.Prime (prod (n+j)+1)

theorem eval_run {n k : ℕ} (h : Run n k) :
    (tower k).eval ((2*(prod n+1):ℕ):ℤ) = ↑(2*scale k*(prod (n+k)+1)) := by
  induction k with
  | zero => simp [tower,scale]
  | succ k ih =>
    have hp := h k (Nat.lt_succ_self _)
    have he := ih fun i hi => h i (by omega)
    rw [tower,Polynomial.eval_comp,he,quad,Polynomial.eval_add,Polynomial.eval_pow,
      Polynomial.eval_sub,Polynomial.eval_C,Polynomial.eval_C,Polynomial.eval_X,
      scale,← Nat.add_assoc n k 1,prod_succ,seq_succ,
      AutonomousBranch.euclid_minFac_self_of_prime hp]
    push_cast
    ring

private theorem scale_rad {c m : ℕ} (hc : 0 < c) (hm : 0 < m) :
    outside 1 (c*m) ≤ c * outside 1 m := by
  have hp := outside_pos 1 m
  apply Nat.le_of_dvd (by positivity)
  have he : outside 1 (c*m) ∣ (c*m).primeFactors.prod id :=
    prod_dvd_prod_of_subset _ _ id (filter_subset _ _)
  apply he.trans
  apply radical_dvd_of_support (by positivity)
  intro p hpr hd
  rcases hpr.dvd_mul.mp hd with h|h
  · exact dvd_mul_of_dvd_left h _
  exact dvd_mul_of_dvd_right ((cover (M := 1) hm hpr h).resolve_left hpr.not_dvd_one) _

/-- The estimate concerns the polynomial value at any sufficiently
large starting accumulator, including after a composite step. -/
theorem radical_of_eval (abc : ABC) {k : ℕ} (hk : 0 < k) {t : ℝ} (ht : 0 ≤ t)
    (ht' : t * 2^k < 2^k-1) :
    ∀ᶠ a : ℕ in atTop, ∀ m : ℕ, 0 < m →
      (tower k).eval ((2*(a+1):ℕ):ℤ) = ↑(2*scale k*m) →
      t * log m < log (outside 1 m) := by
  let c := 2*scale k
  have hc : 0 < c := Nat.mul_pos (by decide) (scale_pos _)
  have hε := sub_pos.mpr ht'
  have ha := (tower_two hk).log_radical (tower_monic k) abc hε (log c + t*log 2)
  have hb := log_eval (tower_monic k)
  have hn : Tendsto (fun n => 2*(n+1)) atTop atTop :=
    tendsto_atTop_mono (fun n => show n ≤ 2*(n+1) by omega) tendsto_id
  filter_upwards [hn.eventually ha,hn.eventually hb] with n hl hu
  intro m hm heval
  have he := congrArg Int.toNat heval
  rw [Int.toNat_natCast] at he
  simp only [tower_degree,he,Nat.cast_pow,Nat.cast_ofNat] at hl hu
  have hx := hu.2.2.2
  change log ((c*m:ℕ) : ℝ) ≤ _ at hx
  rw [Nat.cast_mul,log_mul (by positivity) (by positivity)] at hx
  have ho := outside_pos 1 (c*m)
  have hr := outside_pos 1 m
  have hr' := log_le_log (by positivity : 0 < (outside 1 (c*m):ℝ))
    (show (outside 1 (c*m):ℝ) ≤ (c:ℝ) * outside 1 m by exact_mod_cast scale_rad hc hm)
  rw [log_mul (by positivity) (by positivity)] at hr'
  have hlog := log_natCast_nonneg c
  change t * log m < log (outside 1 m)
  change _ < log (outside 1 (c*m)) at hl
  linarith only [hl,mul_le_mul_of_nonneg_left hx ht,hr',mul_nonneg ht hlog]

/-- Retain any exponent strictly below 1 - 1/2^k. -/
theorem radical (abc : ABC) {k : ℕ} (hk : 0 < k) {t : ℝ} (ht : 0 ≤ t)
    (ht' : t * 2^k < 2^k-1) :
    ∀ᶠ n : ℕ in atTop, Run n k →
      t * log (prod (n+k)+1 : ℕ) < log (outside 1 (prod (n+k)+1)) := by
  filter_upwards [prod_strictMono.tendsto_atTop.eventually
    (radical_of_eval abc hk ht ht')] with n hn
  exact fun hr => hn _ (Nat.succ_pos _) (eval_run hr)

/-- Retain any exponent strictly below 1 - 2/2^k using just simple factors. -/
theorem simple_part (abc : ABC) {k : ℕ} (hk : 0 < k) {t : ℝ} (ht : 0 ≤ t)
    (ht' : t * 2^k < 2^k-2) :
    ∀ᶠ n : ℕ in atTop, Run n k →
      t * log (prod (n+k)+1 : ℕ) < log (simple 1 (prod (n+k)+1)) := by
  filter_upwards [radical abc hk (show 0 ≤ (1+t)/2 by positivity) (by linarith)]
    with n hn
  intro hrun
  let m := prod (n+k)+1
  have hm : 0 < m := Nat.succ_pos _
  have ho := outside_pos 1 m
  have hs := simple_pos 1 m
  have h := log_le_log (by positivity : 0 < (outside 1 m:ℝ)^2)
    (show (outside 1 m:ℝ)^2 ≤ (m:ℝ) * simple 1 m by exact_mod_cast square_outside 1 m hm)
  rw [log_pow,log_mul (by positivity) (by positivity),Nat.cast_ofNat] at h
  have h1 : (1+t)/2 * log m < log (outside 1 m) := hn hrun
  change t * log m < log (simple 1 m)
  linarith

/-- Product of primes occurring exactly once in the candidate and skipped at n. -/
def skipped (n : ℕ) : ℕ := simple (Mullin.seq (n+1)) (prod n+1)

theorem skipped_pos (n : ℕ) : 0 < skipped n := simple_pos _ _

theorem simple_le (n : ℕ) : simple 1 (prod n+1) ≤ Mullin.seq (n+1) * skipped n := by
  let p := Mullin.seq (n+1)
  let m := prod n+1
  let T := m.primeFactors.filter (fun r => ¬r ∣ p ∧ ¬r^2 ∣ m)
  have hp : p.Prime := EuclidClasses.seq_nat_prime _
  have hn : p ∉ T := by simp [T]
  have hs : m.primeFactors.filter (fun r => ¬r ∣ 1 ∧ ¬r^2 ∣ m) ⊆ insert p T := by
    intro r hr
    obtain ⟨hr,hr1,hr2⟩ := mem_filter.mp hr
    by_cases he : r=p
    · exact mem_insert.mpr (.inl he)
    have hnd : ¬r ∣ p := fun hd => ((Nat.dvd_prime hp).mp hd).elim
      (fun h => hr1 (h ▸ dvd_rfl)) he
    exact mem_insert_of_mem (mem_filter.mpr ⟨hr,hnd,hr2⟩)
  have h := prod_dvd_prod_of_subset _ _ id hs
  rw [prod_insert hn] at h
  have := skipped_pos n
  exact Nat.le_of_dvd (Nat.mul_pos hp.pos this) h

private theorem repeated {m p : ℕ} (hm : 0 < m) (hp : p.Prime) (hd : p^2 ∣ m) :
    p^2 * simple 1 m ≤ m := by
  have hc : p.Coprime (simple 1 m) := by
    apply Nat.coprime_prod_right_iff.mpr
    intro r hr
    obtain ⟨hr,_,h2⟩ := mem_filter.mp hr
    exact (Nat.coprime_primes hp (Nat.mem_primeFactors.mp hr).1).mpr
      (fun he => h2 (he ▸ hd))
  have hs : simple 1 m ∣ m := (prod_dvd_prod_of_subset _ m.primeFactors id
    (filter_subset _ _)).trans (Nat.prod_primeFactors_dvd m)
  exact Nat.le_of_dvd hm ((hc.pow_left 2).mul_dvd_of_dvd_of_dvd hd hs)

private theorem full {m : ℕ} (hm : Squarefree m) : simple 1 m = m := by
  unfold simple
  have h : m.primeFactors.filter (fun r => ¬r ∣ 1 ∧ ¬r^2 ∣ m) = m.primeFactors := by
    apply filter_true_of_mem
    intro r hr
    have hp := (Nat.mem_primeFactors.mp hr).1
    exact ⟨hp.not_dvd_one,by rw [sq]; exact Nat.squarefree_iff_prime_squarefree.mp hm r hp⟩
  rw [h,Nat.prod_primeFactors_of_squarefree hm]

/-- At a composite stage either the skipped product reaches the square root
or the repeated part accounts for at least two copies of the least prime. -/
theorem skipped_or_repeated {n : ℕ} (h : ¬Nat.Prime (prod n+1)) :
    prod n+1 ≤ skipped n ^ 2 ∨ simple 1 (prod n+1) ^ 3 ≤ (prod n+1) * skipped n ^ 2 := by
  let m := prod n+1
  let p := Mullin.seq (n+1)
  have hm : 2 ≤ m := by unfold m; have := prod_ge_two n; omega
  have hp : Nat.Prime p := EuclidClasses.seq_nat_prime _
  have hpm : p = Euclid.minFac m := seq_succ n
  have hs : simple 1 m ≤ p * skipped n := simple_le n
  by_cases hf : Squarefree m
  · left
    have hl : p < m := lt_of_le_of_ne (Nat.le_of_dvd (by omega : 0 < m)
      (hpm.symm ▸ Euclid.minFac_dvd m hm)) (fun he => h (show Nat.Prime m from he ▸ hp))
    have hsq : p^2 ≤ m := by
      rw [sq,hpm]
      exact Euclid.minFac_sq_le m hm (hpm ▸ hl)
    rw [full hf] at hs
    apply le_of_mul_le_mul_left _ (show 0 < m by omega)
    rw [← sq]
    exact (Nat.pow_le_pow_left hs 2).trans (by rw [mul_pow]; exact Nat.mul_le_mul_right _ hsq)
  right
  rw [Nat.squarefree_iff_prime_squarefree] at hf
  push Not at hf
  obtain ⟨r,hr,hd⟩ := hf
  have hpr : p ≤ r := hpm ▸ Euclid.minFac_min' m r hm hr.two_le
    ((dvd_mul_right r r).trans hd)
  have hl := repeated (by omega : 0 < m) hr (by rw [sq]; exact hd)
  calc
    simple 1 m ^ 3 = simple 1 m ^ 2 * simple 1 m := pow_succ _ _
    _ ≤ (r * skipped n)^2 * simple 1 m := Nat.mul_le_mul_right _
      (Nat.pow_le_pow_left (hs.trans (Nat.mul_le_mul_right _ hpr)) _)
    _ = r^2 * simple 1 m * skipped n^2 := by ring
    _ ≤ m * skipped n ^ 2 := Nat.mul_le_mul_right _ hl

/-- After two primes, a composite has skipped simple factors of combined
size greater than E^t for any fixed t below 1/4. -/
theorem after_two (abc : ABC) {t : ℝ} (ht : 0 ≤ t) (ht' : t < 1/4) :
    ∀ᶠ n : ℕ in atTop, Run n 2 → ¬Nat.Prime (prod (n+2)+1) →
      t * log (prod (n+2)+1 : ℕ) < log (skipped (n+2)) := by
  filter_upwards [simple_part abc (by decide : 0 < 2)
    (show 0 ≤ (1+2*t)/3 by positivity) (by linarith)] with n hn
  intro hr hc
  let m := prod (n+2)+1
  have hm : 1 < m := by unfold m; have := prod_ge_two (n+2); omega
  have hu := skipped_pos (n+2)
  have hL := log_pos (show (1:ℝ) < m by exact_mod_cast hm)
  change t * log m < log (skipped (n+2))
  rcases skipped_or_repeated hc with h|h
  · have hl := log_le_log (by positivity : 0 < (m:ℝ))
      (show (m:ℝ) ≤ (skipped (n+2):ℝ)^2 by exact_mod_cast h)
    rw [log_pow,Nat.cast_ofNat] at hl
    linarith [mul_lt_mul_of_pos_right ht' hL]
  have hs := simple_pos 1 m
  have hl := log_le_log (by positivity : 0 < (simple 1 m:ℝ)^3)
    (show (simple 1 m:ℝ)^3 ≤ (m:ℝ) * (skipped (n+2):ℝ)^2 by exact_mod_cast h)
  rw [log_mul (by positivity) (by positivity),log_pow,log_pow,Nat.cast_ofNat,Nat.cast_ofNat] at hl
  have hn' : (1+2*t)/3 * log m < log (simple 1 m) := hn hr
  linarith

/-- Three primes suffice for the square-root bound at a composite. -/
theorem after_three (abc : ABC) :
    ∀ᶠ n : ℕ in atTop, Run n 3 → ¬Nat.Prime (prod (n+3)+1) →
      prod (n+3)+1 ≤ skipped (n+3) ^ 2 := by
  filter_upwards [simple_part abc (by decide : 0 < 3)
    (show (0:ℝ) ≤ 2/3 by norm_num) (by norm_num)] with n hn
  intro hr hc
  rcases skipped_or_repeated hc with h|h
  · exact h
  let m := prod (n+3)+1
  have hs := simple_pos 1 m
  have hm : 0 < m := Nat.succ_pos _
  have hu := skipped_pos (n+3)
  have hl := log_le_log (by positivity : 0 < (simple 1 m:ℝ)^3)
    (show (simple 1 m:ℝ)^3 ≤ (m:ℝ) * (skipped (n+3):ℝ)^2 by exact_mod_cast h)
  rw [log_mul (by positivity) (by positivity),log_pow,Nat.cast_ofNat] at hl
  have hn' : 2/3 * log m < log (simple 1 m) := hn hr
  by_contra! hlt
  have hle := log_le_log (by positivity : 0 < (skipped (n+3):ℝ)^2)
    (show (skipped (n+3):ℝ)^2 ≤ (m:ℝ) by exact_mod_cast hlt.le)
  linarith

/-- If any prime occurs repeatedly after the run, its exponent in the
height scale is at most 1/2^k plus an arbitrary fixed positive error. -/
theorem repeated_small (abc : ABC) {k : ℕ} (hk : 0 < k) {u : ℝ} (hu : 1 < u * 2^k) :
    ∀ᶠ n : ℕ in atTop, Run n k → ∀ r : ℕ, r.Prime → r^2 ∣ prod (n+k)+1 →
      log r < u * log (prod (n+k)+1 : ℕ) := by
  let t := max (1-u) 0
  have ht : t * 2^k < 2^k-1 := by
    unfold t
    rw [max_mul_of_nonneg _ _ (by positivity : 0 ≤ (2:ℝ)^k),max_lt_iff]
    constructor
    · linarith
    linarith [one_lt_pow₀ (by norm_num : (1:ℝ) < 2) hk.ne']
  filter_upwards [radical abc hk (le_max_right _ _) ht] with n hn
  intro hr r hp hd
  let m := prod (n+k)+1
  have hm : 0 < m := Nat.succ_pos _
  have hs := simple_pos 1 m
  have ho := outside_pos 1 m
  have h := log_le_log (by positivity : 0 < (outside 1 m:ℝ)^2)
    (show (outside 1 m:ℝ)^2 ≤ (m:ℝ) * simple 1 m by exact_mod_cast square_outside 1 m hm)
  rw [log_pow,log_mul (by positivity) (by positivity),Nat.cast_ofNat] at h
  have hp' := hp.pos
  have h' := log_le_log (by positivity : 0 < (r:ℝ)^2 * simple 1 m)
    (show (r:ℝ)^2 * simple 1 m ≤ (m:ℝ) by exact_mod_cast repeated hm hp hd)
  rw [log_mul (by positivity) (by positivity),log_pow,Nat.cast_ofNat] at h'
  have hn' : t * log m < log (outside 1 m) := hn hr
  change log r < u * log m
  linarith [mul_le_mul_of_nonneg_right (show 1-u ≤ t from le_max_left _ _) (log_natCast_nonneg m)]

/-- After two prime steps the first composite has a simple prime strictly
above the greedy choice. In particular its discarded cofactor cannot be a
square or any higher power. -/
theorem simple_witness (abc : ABC) :
    ∀ᶠ n : ℕ in atTop, Run n 2 → ¬Nat.Prime (prod (n+2)+1) →
      ∃ r : ℕ, r.Prime ∧ Mullin.seq (n+2+1) < r ∧ r ∣ prod (n+2)+1 ∧ ¬r^2 ∣ prod (n+2)+1 := by
  filter_upwards [after_two abc le_rfl (by norm_num)] with n hn
  intro hr hc
  have h := hn hr hc
  let p := Mullin.seq (n+2+1)
  let m := prod (n+2)+1
  let T := m.primeFactors.filter (fun r => ¬r ∣ p ∧ ¬r^2 ∣ m)
  have ht : T.Nonempty := by
    by_contra ht
    have hu : skipped (n+2) = 1 := by
      change ∏ r ∈ T, r = 1
      rw [not_nonempty_iff_eq_empty.mp ht,prod_empty]
    simp [hu] at h
  obtain ⟨r,hr⟩ := ht
  obtain ⟨hr,hrp,hr2⟩ := mem_filter.mp hr
  obtain ⟨hp,hd,-⟩ := Nat.mem_primeFactors.mp hr
  refine ⟨r,hp,lt_of_le_of_ne ?_ (fun he => hrp (show r ∣ p from he ▸ dvd_rfl)),hd,hr2⟩
  rw [seq_succ]
  exact Euclid.minFac_min' _ r (by have := prod_ge_two (n+2); omega) hp.two_le hd

theorem no_power_cofactor (abc : ABC) :
    ∀ᶠ n : ℕ in atTop, Run n 2 → ¬Nat.Prime (prod (n+2)+1) →
      ∀ a d : ℕ, 2 ≤ d → prod (n+2)+1 ≠ Mullin.seq (n+2+1) * a^d := by
  filter_upwards [simple_witness abc] with n hn
  intro hr hc a d hd he
  obtain ⟨r,hp,hl,hr,hr2⟩ := hn hr hc
  rw [he] at hr hr2
  rcases hp.dvd_mul.mp hr with h|h
  · exact hl.not_ge (Nat.le_of_dvd (EuclidClasses.seq_nat_prime _).pos h)
  exact hr2 (dvd_mul_of_dvd_right ((pow_dvd_pow_of_dvd (hp.dvd_of_dvd_pow h) 2).trans
    (pow_dvd_pow _ hd)) _)

end PrimeRun
