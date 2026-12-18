import EM.Population.GeometricSieve

/-!
# Escape from small cosets by the actual Euclid–Mullin multipliers

If k+1 selected primes lie in one coset, all equal-degree monomials
in those primes lie in a single coset too. Unique factorization makes
the monomials distinct over the integers. Their height controls the
set of primes at which this collapse can happen.

We work with equal d-th powers, which also handles nontrivial cosets.
-/

open Finset Mullin MullinGroup EuclidClasses GeometricSieve
open scoped Classical

namespace MultiplierEscape

variable {N k p : ℕ}

private def primeAt (a : Fin (k+1) → ℕ) (i : Fin (k+1)) := seq (a i+1)

private theorem primeAt_prime (a : Fin (k+1) → ℕ) (i : Fin (k+1)) :
    (primeAt a i).Prime := seq_nat_prime _

private theorem primeAt_bound {a : Fin (k+1) → ℕ} (ha : ∀ i, a i < N) (i : Fin (k+1)) :
    primeAt a i ≤ 2^(2^N) := by
  apply (Nat.le_of_dvd (Nat.succ_pos _) (QuadraticStep.seq_succ_dvd_euclid (a i))).trans
  apply (CompositeFloor.prod_add_one_le_three_pow _).trans
  calc
    _ ≤ ((2:ℕ)^2)^(2^(a i)) := Nat.pow_le_pow_left (by decide) _
    _ ≤ _ := by
      rw [← pow_mul,← pow_succ']
      exact Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) (ha i))

/-- Each pair of factors has total degree 2^(k+1). The last selected
prime absorbs the unused degree, leaving k independently readable digits. -/
private def word (a : Fin (k+1) → ℕ) (w : Fin k → Fin (2^(k+1))) :=
  ∏ i : Fin k, primeAt a i.castSucc ^ (w i).val *
    primeAt a (Fin.last k) ^ (2^(k+1)-(w i).val)

private theorem read {a : Fin (k+1) → ℕ} (ha : Function.Injective a)
    (w : Fin k → Fin (2^(k+1))) (j : Fin k) :
    (word a w).factorization (primeAt a j.castSucc) = (w j).val := by
  have hn (i : Fin (k+1)) : primeAt a i ≠ 0 := (primeAt_prime a i).ne_zero
  have hval (i : Fin (k+1)) (h : i ≠ j.castSucc) :
      (primeAt a i).factorization (primeAt a j.castSucc) = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    intro hd
    have he := (Nat.prime_dvd_prime_iff_eq (primeAt_prime a _) (primeAt_prime a _)).mp hd
    exact h (ha (Nat.succ.inj (seq_injective _ _ he.symm)))
  have hz := hval (Fin.last k) (by intro h; have := congrArg Fin.val h; simp at this; omega)
  rw [word,Nat.factorization_prod (fun i _ =>
    Nat.mul_ne_zero (pow_ne_zero _ (hn _)) (pow_ne_zero _ (hn _))),Finsupp.finsetSum_apply]
  simp only [Nat.factorization_mul (pow_ne_zero _ (hn _)) (pow_ne_zero _ (hn _)),
    Nat.factorization_pow,Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul,hz,mul_zero,add_zero]
  rw [sum_eq_single j]
  · rw [(primeAt_prime a j.castSucc).factorization_self,mul_one]
  · intro i _ h
    rw [hval i.castSucc (fun he => h (Fin.castSucc_injective _ he)),mul_zero]
  · simp

private def words (a : Fin (k+1) → ℕ) := univ.image (word a)

private theorem volume {a : Fin (k+1) → ℕ} (hk : 0 < k) (ha : Function.Injective a) :
    2 * 2^(k^2) ≤ (words a).card := by
  have hi : Function.Injective (word a) := by
    intro u v he
    funext j
    apply Fin.ext
    rw [← read ha u j,← read ha v j,he]
  rw [words,card_image_of_injective _ hi,card_univ,Fintype.card_fun,Fintype.card_fin,
    Fintype.card_fin,← pow_mul,← pow_succ']
  apply Nat.pow_le_pow_right (by decide)
  nlinarith

private theorem height {a : Fin (k+1) → ℕ} (ha : ∀ i, a i < N) {x : ℕ} (hx : x ∈ words a) :
    x ≤ 2^(2^(N+(k+1))*k) := by
  obtain ⟨w,_,rfl⟩ := mem_image.mp hx
  calc
    _ ≤ ∏ _i : Fin k, ((2:ℕ)^(2^N))^(2^(k+1)) := by
      apply Finset.prod_le_prod
      intro i _
      apply (Nat.mul_le_mul (Nat.pow_le_pow_left (primeAt_bound ha _) _)
        (Nat.pow_le_pow_left (primeAt_bound ha _) _)).trans
      rw [← pow_add,Nat.add_sub_of_le (w i).isLt.le]
    _ = _ := by rw [prod_const,card_univ,Fintype.card_fin,← pow_mul,← pow_mul,← Nat.mul_assoc,← pow_add]

/-- Every equal-degree product has the same d-th power. -/
private theorem collapse {a : Fin (k+1) → ℕ} (hp : p.Prime) {d : ℕ} (hd : 0 < d)
    {z : ZMod p} (hz : ∀ i, (primeAt a i : ZMod p)^d = z) :
    (support (words a) p).card ≤ d := by
  let : Fact p.Prime := ⟨hp⟩
  have hs : support (words a) p ⊆ Polynomial.nthRootsFinset d ((z^(2^(k+1)))^k) := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    obtain ⟨w,_,rfl⟩ := mem_image.mp hx
    apply (Polynomial.mem_nthRootsFinset hd _).mpr
    rw [word,Nat.cast_prod,← prod_pow]
    calc
      _ = ∏ _i : Fin k, z^(2^(k+1)) := by
        apply prod_congr rfl
        intro i _
        rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,mul_pow,← pow_mul,
          Nat.mul_comm _ d,pow_mul,hz,← pow_mul (primeAt a (Fin.last k) : ZMod p),
          Nat.mul_comm _ d,pow_mul (primeAt a (Fin.last k) : ZMod p),hz,← pow_add,
          Nat.add_sub_of_le (w i).isLt.le]
      _ = _ := by simp
  rw [Polynomial.nthRootsFinset_def] at hs
  exact (card_le_card hs).trans ((Multiset.toFinset_card_le _).trans
    (Polynomial.card_nthRoots d _))

/-- One common set of positions. Both the exponent and the common
residue may vary with p. -/
def EqualPowers (k : ℕ) (T : Finset ℕ) (p : ℕ) : Prop :=
  ∃ d ∈ Ioc 0 (2^(k^2)), ∃ z : ZMod p, ∀ i ∈ T, multZ p i ^ d = z

theorem fixed_positions {T P : Finset ℕ} (hk : 0 < k) (hT : T ⊆ range N)
    (hc : T.card = k+1) (hp : ∀ p ∈ P, Nat.Prime p ∧ EqualPowers k T p) :
    P.card ≤ 2 * 2^(k^2) * (2^(N+(k+1))*k) := by
  let a := T.orderEmbOfFin hc
  have ha (i : Fin (k+1)) : a i ∈ T := T.orderEmbOfFin_mem hc i
  apply small_support (fun p h => (hp p h).1) (volume hk a.injective)
    (fun _ hx => height (fun i => mem_range.mp (hT (ha i))) hx) (by positivity)
  intro p h
  obtain ⟨hp,d,hd,z,hz⟩ := hp p h
  exact (collapse (a := a) hp (mem_Ioc.mp hd).1 (z := z) (fun i => hz _ (ha i))).trans
    (mem_Ioc.mp hd).2

def Crowded (k N p : ℕ) : Prop :=
  ∃ T ∈ (range N).powersetCard (k+1), EqualPowers k T p

/-- Union bound over positions only. There is no factor for the
number of possible exponents, subgroups or cosets. -/
theorem count {P : Finset ℕ} (hk : 0 < k)
    (hp : ∀ p ∈ P, Nat.Prime p ∧ Crowded k N p) :
    P.card ≤ 2^(k^2 + 2*N + 2*k + 2) := by
  let A := (range N).powersetCard (k+1)
  let F (T : Finset ℕ) := P.filter (EqualPowers k T)
  have hs : P ⊆ A.biUnion F := by
    intro p h
    obtain ⟨_,T,hT,ht⟩ := hp p h
    exact mem_biUnion.mpr ⟨T,hT,mem_filter.mpr ⟨h,ht⟩⟩
  have ha : A.card ≤ 2^N := by
    have h : A ⊆ (range N).powerset := fun _ h => mem_powerset.mpr (mem_powersetCard.mp h).1
    simpa using card_le_card h
  calc
    _ ≤ ∑ T ∈ A, (F T).card := (card_le_card hs).trans card_biUnion_le
    _ ≤ ∑ _T ∈ A, 2 * 2^(k^2) * (2^(N+(k+1))*k) := by
      refine sum_le_sum fun T h => ?_
      obtain ⟨ht,hc⟩ := mem_powersetCard.mp h
      exact fixed_positions hk ht hc fun p h =>
        ⟨(hp p (mem_filter.mp h).1).1,(mem_filter.mp h).2⟩
    _ ≤ 2^N * (2 * 2^(k^2) * (2^(N+(k+1))*2^k)) := by
      rw [sum_const,smul_eq_mul]
      exact Nat.mul_le_mul ha (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le))
    _ = _ := by simp only [two_mul,pow_add]; ring

/-- A common exceptional set for every choice of k and prefix length N.
Increasing b decreases the allowed reciprocal mass. -/
def exceptional (b : ℕ) : Set ℕ :=
  {p | Nat.Prime p ∧ ∃ k N : ℕ, 0 < k ∧ 2^(k^2 + 3*N + 3*k + 2 + b) ≤ p ∧ Crowded k N p}

variable {b : ℕ}

private theorem block_weight {F : Finset ℕ} (hk : 0 < k)
    (hp : ∀ p ∈ F, Nat.Prime p ∧ Crowded k N p)
    (hb : ∀ p ∈ F, 2^(k^2 + 3*N + 3*k + 2 + b) ≤ p) :
    (∑ p ∈ F, 1/(p:ℝ)) ≤ (1/2:ℝ)^b * (1/2:ℝ)^k * (1/2:ℝ)^N := by
  let e := k^2 + 2*N + 2*k + 2
  have he : k^2 + 3*N + 3*k + 2 + b = e + b + k + N := by unfold e; omega
  calc
    _ ≤ ∑ _p ∈ F, 1/(2:ℝ)^(e+b+k+N) := by
      apply sum_le_sum
      intro p h
      rw [← he]
      exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hb p h)
    _ = (F.card : ℝ) * (1/(2:ℝ)^(e+b+k+N)) := by simp
    _ ≤ (2:ℝ)^e * (1/(2:ℝ)^(e+b+k+N)) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast count hk hp) (by positivity)
    _ = _ := by simp only [pow_add,div_pow,one_pow]; field_simp

private theorem half_sum (F : Finset ℕ) : (∑ i ∈ F, (1/2:ℝ)^i) ≤ 2 := by
  have hs := summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  apply (hs.sum_le_tsum F (fun _ _ => by positivity)).trans
  rw [tsum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)]
  norm_num

/-- All exceptional primes together have reciprocal mass at most 4/2^b. -/
theorem weight_bound {F : Finset ℕ} (hf : (↑F : Set ℕ) ⊆ exceptional b) :
    (∑ p ∈ F, 1/(p:ℝ)) ≤ 4 * (1/2:ℝ)^b := by
  have h (p : ℕ) (hp : p ∈ F) : ∃ k N : ℕ, 0 < k ∧
      2^(k^2 + 3*N + 3*k + 2 + b) ≤ p ∧ Crowded k N p := (hf hp).2
  choose! K M hk hb hc using h
  let A := F.image K
  let B := F.image M
  let g (p : ℕ) := (K p,M p)
  have hg (p : ℕ) (hp : p ∈ F) : g p ∈ A ×ˢ B :=
    mem_product.mpr ⟨mem_image_of_mem K hp,mem_image_of_mem M hp⟩
  rw [← sum_fiberwise_of_maps_to hg]
  calc
    _ ≤ ∑ v ∈ A ×ˢ B, (1/2:ℝ)^b * (1/2:ℝ)^v.1 * (1/2:ℝ)^v.2 := by
      apply sum_le_sum
      rintro ⟨k,N⟩ hv
      obtain ⟨p,hp,rfl⟩ := mem_image.mp (mem_product.mp hv).1
      refine block_weight (hk p hp) ?_ ?_
      · intro r hr
        obtain ⟨hr,he⟩ := mem_filter.mp hr
        obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
        exact ⟨(hf hr).1,h₁ ▸ h₂ ▸ hc r hr⟩
      intro r hr
      obtain ⟨hr,he⟩ := mem_filter.mp hr
      obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
      exact h₁ ▸ h₂ ▸ hb r hr
    _ = (1/2:ℝ)^b * (∑ k ∈ A, (1/2:ℝ)^k) * (∑ N ∈ B, (1/2:ℝ)^N) := by
      rw [sum_product]
      simp only [← mul_sum,← sum_mul]
    _ ≤ (1/2:ℝ)^b * 2 * 2 :=
      mul_le_mul (mul_le_mul_of_nonneg_left (half_sum A) (by positivity)) (half_sum B)
        (by positivity) (by positivity)
    _ = _ := by ring

theorem summable_exceptional (b : ℕ) :
    Summable (Set.indicator (exceptional b) (fun p : ℕ => 1/(p:ℝ))) := by
  apply summable_of_sum_le (c := 4 * (1/2:ℝ)^b)
  · intro p
    exact Set.indicator_apply_nonneg (fun _ => by positivity)
  intro F
  have hs : (↑(F.filter fun p => p ∈ exceptional b) : Set ℕ) ⊆ exceptional b :=
    fun _ hp => (mem_filter.mp hp).2
  simpa only [sum_filter,Set.indicator] using weight_bound hs

/-- Outside a single summable exceptional set every power map of the
specified degree has fibres of size at most k in the first N multipliers. -/
theorem power_fiber (hp : p.Prime) (he : p ∉ exceptional b) (hk : 0 < k)
    (hs : 2^(k^2 + 3*N + 3*k + 2 + b) ≤ p)
    {d : ℕ} (hd : d ∈ Ioc 0 (2^(k^2))) (z : ZMod p) :
    ((range N).filter (fun i => multZ p i ^ d = z)).card ≤ k := by
  by_contra! h
  obtain ⟨T,ht,hc⟩ := exists_subset_card_eq h
  exact he ⟨hp,k,N,hk,hs,T,mem_powersetCard.mpr ⟨ht.trans (filter_subset _ _),hc⟩,
    d,hd,z,fun i hi => (mem_filter.mp (ht hi)).2⟩

/-- There is also a smaller range of exponents with no exceptions in p.
Below p, distinct integer products retain distinct residues. -/
theorem no_crowding (hp : p.Prime) (hk : 0 < k)
    (hs : 2^(2^(N+(k+1))*k) < p) : ¬ Crowded k N p := by
  rintro ⟨T,hT,d,hd,z,hz⟩
  obtain ⟨ht,hc⟩ := mem_powersetCard.mp hT
  let a := T.orderEmbOfFin hc
  have ha (i : Fin (k+1)) : a i ∈ T := T.orderEmbOfFin_mem hc i
  have hu {x : ℕ} (h : x ∈ words a) : x < p :=
    (height (fun i => mem_range.mp (ht (ha i))) h).trans_lt hs
  have hi : Set.InjOn (fun x : ℕ => (x : ZMod p)) ↑(words a) := by
    intro x hx y hy he
    exact ((ZMod.natCast_eq_natCast_iff ..).mp he).eq_of_lt_of_lt (hu hx) (hu hy)
  have hl := collapse (a := a) hp (mem_Ioc.mp hd).1 (z := z) (fun i => hz _ (ha i))
  rw [support,card_image_of_injOn hi] at hl
  have := (volume hk a.injective).trans (hl.trans (mem_Ioc.mp hd).2)
  have : 0 < 2^(k^2) := by positivity
  omega

private theorem coset_of_not_crowded [Fact p.Prime] (hp : p ∈ MissingPrimes)
    (he : ¬ Crowded k N p) (H : Subgroup (ZMod p)ˣ)
    (hH : Nat.card H ≤ 2^(k^2)) (a : (ZMod p)ˣ) :
    ((range N).filter (fun i => a⁻¹ * Units.mk0 (multZ p i)
      (multZ_ne_zero ((isPrime_iff_natPrime _).mpr hp.1) hp.2 i) ∈ H)).card ≤ k := by
  by_contra! h
  obtain ⟨T,ht,hc⟩ := exists_subset_card_eq h
  apply he
  refine ⟨T,mem_powersetCard.mpr ⟨ht.trans (filter_subset _ _),hc⟩,
    Nat.card H,mem_Ioc.mpr ⟨Nat.card_pos,hH⟩,(a : ZMod p)^Nat.card H,?_⟩
  intro i hi
  have h := (mem_filter.mp (ht hi)).2
  let u := Units.mk0 (multZ p i) (multZ_ne_zero ((isPrime_iff_natPrime _).mpr hp.1) hp.2 i)
  have hu : (a⁻¹ * u) ^ Nat.card H = 1 :=
    congrArg (fun x : H => (x : (ZMod p)ˣ))
      (show (⟨a⁻¹ * u,h⟩ : H)^Nat.card H = 1 from pow_card_eq_one')
  rw [mul_pow,inv_pow,inv_mul_eq_one] at hu
  rw [← Units.val_pow_eq_pow_val,hu,Units.val_pow_eq_pow_val]
  rfl

/-- Quantitative coset escape in the unit group used by SubgroupEscape.
The hypothesis on p ensures the unit representatives exist. -/
theorem coset_fiber [Fact p.Prime] (hp : p ∈ MissingPrimes) (he : p ∉ exceptional b)
    (hk : 0 < k) (hs : 2^(k^2 + 3*N + 3*k + 2 + b) ≤ p)
    (H : Subgroup (ZMod p)ˣ) (hH : Nat.card H ≤ 2^(k^2)) (a : (ZMod p)ˣ) :
    ((range N).filter (fun i => a⁻¹ * Units.mk0 (multZ p i)
      (multZ_ne_zero ((isPrime_iff_natPrime _).mpr hp.1) hp.2 i) ∈ H)).card ≤ k := by
  apply coset_of_not_crowded hp _ H hH a
  exact fun h => he ⟨hp.1,k,N,hk,hs,h⟩

/-- At every missed prime a subgroup of this size is escaped within
k+1 steps. No exceptional set and no asymptotic assumption are needed. -/
theorem escape [Fact p.Prime] (hp : p ∈ MissingPrimes) (hk : 0 < k)
    (hs : 2^(2^(k+1+(k+1))*k) < p)
    (H : Subgroup (ZMod p)ˣ) (hH : Nat.card H ≤ 2^(k^2)) :
    ∃ i ≤ k, Units.mk0 (multZ p i)
      (multZ_ne_zero ((isPrime_iff_natPrime _).mpr hp.1) hp.2 i) ∉ H := by
  have hh := coset_of_not_crowded hp (no_crowding hp.1 hk hs) H hH 1
  by_contra! h
  rw [filter_true_of_mem (by
    intro i hi
    simpa only [inv_one,one_mul] using h i (Nat.le_of_lt_succ (mem_range.mp hi))),card_range] at hh
  omega

/-- It suffices to prove reciprocal convergence on misses for which
the simultaneous power-fibre estimates hold. -/
theorem weakMullin_iff (b : ℕ) : WeakMullin ↔
    Summable (Set.indicator (MissingPrimes \ exceptional b) (fun p : ℕ => 1/(p:ℝ))) := by
  constructor
  · intro h
    unfold WeakMullin at h
    apply Summable.of_nonneg_of_le _ _ h
    · intro p
      exact Set.indicator_apply_nonneg (fun _ => by positivity)
    intro p
    by_cases hm : p ∈ MissingPrimes <;> by_cases he : p ∈ exceptional b <;>
      simp [hm,he]
  intro h
  apply Summable.of_nonneg_of_le _ _ (h.add (summable_exceptional b))
  · intro p
    exact Set.indicator_apply_nonneg (fun _ => by positivity)
  intro p
  by_cases hm : p ∈ MissingPrimes <;> by_cases he : p ∈ exceptional b <;>
    simp [hm,he]

end MultiplierEscape
