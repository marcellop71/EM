import EM.Population.WindowEnergy

/-!
# A divisor sum over ordinary prefixes of the Euclid–Mullin sequence

A common start is needed in the quadratic image argument. In the
resulting sufficient condition we can dispense with choosing a start.
For each fixed cutoff X, injectivity alone allows cancellation of all
sufficiently late multipliers modulo every positive m ≤ X.
-/

open Finset Mullin MullinGroup QuadraticWindows WindowEnergy
open Filter hiding seq

namespace WindowDivisors

/-- Symmetric in the endpoints, with zero on the diagonal. -/
def difference (i j : ℕ) :=
  (window (min i j) (max i j - min i j) - 1) * (prod i + prod j + 1)

/-- The truncated sum of totients over divisors. At zero every
positive modulus up to the cutoff contributes. -/
def cost (X d : ℕ) := ∑ m ∈ Ioc 0 X, if m ∣ d then m.totient else 0

def prefixSum (X M : ℕ) :=
  ∑ i ∈ range M, ∑ j ∈ range M, cost X (difference i j)

theorem difference_comm (i j : ℕ) : difference i j = difference j i := by
  rw [difference,difference,min_comm,max_comm,add_comm (prod i)]

theorem window_split (n : ℕ) {i j : ℕ} (h : i ≤ j) :
    window n j = window n i * window (n+i) (j-i) := by
  apply Nat.mul_left_cancel (show 0 < prod n by have := prod_ge_two n; omega)
  rw [← mul_assoc,window_spec,window_spec,window_spec,add_assoc,Nat.add_sub_of_le h]

/-- Factor the difference before passing to any modulus. -/
theorem value_split (n : ℕ) {i j : ℕ} (h : i ≤ j) :
    value n j = value n i + window n i * difference (n+i) (n+j) := by
  have ha : n+i ≤ n+j := by omega
  have hp : prod (n+j) = prod (n+i) * window (n+i) (j-i) := by
    rw [window_spec,add_assoc,Nat.add_sub_of_le h]
  have hw : 0 < window (n+i) (j-i) := by
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz,mul_zero] at hp
    have := prod_ge_two (n+j)
    omega
  rw [value_spec,value_spec,difference,min_eq_left ha,max_eq_right ha,
    Nat.add_sub_add_left,hp,window_split n h]
  generalize window (n+i) (j-i) = t at *
  cases t with
  | zero => omega
  | succ t => rw [Nat.add_sub_cancel]; ring

theorem collision_iff (m n i j : ℕ) :
    value n i % m = value n j % m ↔
      m ∣ window n (min i j) * difference (n+i) (n+j) := by
  wlog h : i ≤ j generalizing i j
  · rw [eq_comm,min_comm,difference_comm]
    exact this j i (by omega)
  change value n i ≡ value n j [MOD m] ↔ _
  rw [min_eq_left h,value_split n h,Nat.modEq_iff_dvd' (Nat.le_add_right ..),
    Nat.add_sub_cancel_left]

private theorem pairs_eq (m n N : ℕ) :
    WindowEnergy.pairs m n N = ∑ i ∈ range N, ∑ j ∈ range N,
      if m ∣ window n (min i j) * difference (n+i) (n+j) then 1 else 0 := by
  let f (i : ℕ) := value n i % m
  have hf : ∀ i ∈ range N, f i ∈ residues m n N := fun _ hi => mem_image_of_mem f hi
  calc
    _ = ∑ a ∈ residues m n N, ∑ _i ∈ (range N).filter (fun i => f i = a),
        ((range N).filter (fun j => f j = a)).card := by simp [WindowEnergy.pairs,f,sq]
    _ = ∑ a ∈ residues m n N, ∑ i ∈ (range N).filter (fun i => f i = a),
        ((range N).filter (fun j => f j = f i)).card := by
      exact sum_congr rfl fun a _ => sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]
    _ = ∑ i ∈ range N, ((range N).filter (fun j => f j = f i)).card :=
      sum_fiberwise_of_maps_to hf (fun i => ((range N).filter (fun j => f j = f i)).card)
    _ = _ := by
      apply sum_congr rfl
      intro i _
      rw [card_filter]
      apply sum_congr rfl
      intro j _
      simp only [f,← collision_iff,eq_comm]

/-- Exact expression valid from the first stage, with the extra
prefix factor retained. -/
theorem energy_eq (X n N : ℕ) :
    energy X n N = ∑ i ∈ range N, ∑ j ∈ range N,
      cost X (window n (min i j) * difference (n+i) (n+j)) := by
  simp_rw [energy,pairs_eq,mul_sum, mul_ite, mul_one, mul_zero]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

/-- No form of MC is needed for simultaneous cancellation. -/
theorem eventually_free (X : ℕ) :
    ∃ n : ℕ, ∀ m ∈ Ioc 0 X, ∀ k : ℕ, Nat.Coprime m (window n k) := by
  have ht := Function.Injective.nat_tendsto_atTop
    (show Function.Injective seq from fun _ _ => seq_injective _ _)
  obtain ⟨n,hn⟩ := eventually_atTop.1 (ht.eventually (eventually_gt_atTop X))
  refine ⟨n,?_⟩
  intro m hm k
  obtain ⟨hpos,hX⟩ := mem_Ioc.mp hm
  induction k with
  | zero => simp [window]
  | succ k ih =>
    rw [window_succ]
    apply ih.mul_right
    rw [Nat.coprime_comm,(EuclidClasses.seq_nat_prime _).coprime_iff_not_dvd]
    exact fun hd => (hn (n+k+1) (by omega)).not_ge ((Nat.le_of_dvd hpos hd).trans hX)

theorem prefix_bound (X : ℕ) :
    ∃ n : ℕ, ∀ N : ℕ, energy X n N ≤ prefixSum X (n+N) := by
  obtain ⟨n,hn⟩ := eventually_free X
  refine ⟨n,?_⟩
  intro N
  rw [energy_eq,prefixSum,sum_range_add]
  apply le_add_left
  apply sum_le_sum
  intro i _
  rw [sum_range_add]
  apply le_add_left
  apply sum_le_sum
  intro j _
  unfold cost
  exact sum_le_sum fun m hm => by simp [(hn m hm (min i j)).dvd_mul_left]

/-- For arbitrarily large cutoffs X there are arbitrarily long
ordinary prefixes with this bound. This is the open estimate. -/
def PrefixBound (δ : ℝ) : Prop :=
  ∀ X₀ : ℕ, ∃ X ≥ X₀, ∀ M₀ : ℕ, ∃ M ≥ M₀,
    (prefixSum X M : ℝ) ≤ (1+δ)*X*(M:ℝ)^2

/-- Absorb the finite initial segment for each fixed X. -/
theorem averaged_of_prefix {δ ε : ℝ} (hd : 0 ≤ δ) (he : 0 < ε)
    (h : PrefixBound δ) : Averaged (δ+ε) := by
  intro X₀
  obtain ⟨X,hX,hM⟩ := h X₀
  obtain ⟨n,hn⟩ := prefix_bound X
  obtain ⟨K,hK⟩ := exists_nat_gt (2*(1+δ+ε)*n/ε)
  obtain ⟨M,hM',hb⟩ := hM (K+n+1)
  have hnM : n ≤ M := by omega
  refine ⟨X,hX,n,M-n,by omega,?_⟩
  have hc := hn (M-n)
  rw [Nat.add_sub_of_le hnM] at hc
  apply ((Nat.cast_le.mpr hc).trans hb).trans
  have hk := (div_lt_iff₀ he).mp (hK.trans_le (Nat.cast_le.mpr (show K ≤ M by omega)))
  have ht := mul_le_mul_of_nonneg_right hk.le (Nat.cast_nonneg (α := ℝ) M)
  rw [Nat.cast_sub hnM,mul_comm (1+δ),mul_comm (1+(δ+ε)),mul_assoc,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  linarith only [ht,show 0 ≤ (1+δ+ε)*(n:ℝ)^2 by positivity]

theorem missed_factor {δ : ℝ} (hd : 0 ≤ δ) (h : PrefixBound δ)
    {F : Finset ℕ} (hm : (↑F : Set ℕ) ⊆ MissingPrimes) :
    factor F ≤ 1+δ := by
  by_contra! hgt
  have he : 0 < (factor F - (1+δ))/2 := by linarith
  have hh := WindowEnergy.missed_factor (averaged_of_prefix hd he h) hm
  linarith only [hh,hgt]

theorem missed_weight {δ : ℝ} (hd : 0 ≤ δ) (h : PrefixBound δ)
    {F : Finset ℕ} (hm : (↑F : Set ℕ) ⊆ MissingPrimes) :
    WindowModuli.weight F ≤ δ :=
  le_of_add_le_add_left ((weight_le_factor F).trans (missed_factor hd h hm))

theorem weakMullin_of_prefix {δ : ℝ} (hd : 0 ≤ δ) (h : PrefixBound δ) : WeakMullin :=
  WindowModuli.weakMullin_of_weight_bound (fun _ hm => missed_weight hd h hm)

theorem mullin_of_prefix (h : ∀ δ : ℝ, 0 < δ → PrefixBound δ) : MullinConjecture := by
  apply mullin_of_averaged
  intro δ hd
  have ht := half_pos hd
  simpa only [add_halves] using averaged_of_prefix ht.le ht (h _ ht)

end WindowDivisors
