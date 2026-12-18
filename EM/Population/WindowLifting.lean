import EM.Population.WindowDivisors

/-!
# How strong is the near-minimal average?

The totient-normalized pair count is monotone under divisibility, even
when some primes are taken in the middle of the sample. Near-minimal
averages therefore demand near-minimal counts at every fixed modulus.
Conversely a sample for a common multiple controls all its divisors.
-/

open Finset Mullin MullinGroup WindowEnergy
open QuadraticWindows (value)
open scoped Classical

namespace WindowLifting

private def fibre (m k n N a : ℕ) :=
  (residues m n N).filter fun z => z % k = a

private theorem residue_lt {m n N z : ℕ} (hm : 0 < m) (hz : z ∈ residues m n N) :
    z < m := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp hz
  exact Nat.mod_lt _ hm

private theorem new_lifts {p k : ℕ} (hp : p.Prime) (hk : 0 < k) (hd : ¬ p ∣ k)
    (n N a : ℕ) : (fibre (p*k) k n N a).card ≤ (localImage p n N).card := by
  have hm := Nat.mul_pos hp.pos hk
  apply card_le_card_of_injOn (fun z : ℕ => (z : ZMod p))
  · intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp (mem_filter.mp hz).1
    exact mem_image.mpr ⟨i,hi,(ZMod.natCast_eq_natCast_iff ..).mpr
      (Nat.ModEq.of_dvd (dvd_mul_right p k) (Nat.mod_modEq _ _).symm)⟩
  intro z hz w hw he
  have hz' := mem_filter.mp hz
  have hw' := mem_filter.mp hw
  have hr : z ≡ w [MOD k] := hz'.2.trans hw'.2.symm
  have hu : z ≡ w [MOD p] := (ZMod.natCast_eq_natCast_iff ..).mp he
  exact ((Nat.modEq_and_modEq_iff_modEq_mul (hp.coprime_iff_not_dvd.mpr hd)).mp
    ⟨hu,hr⟩).eq_of_lt_of_lt (residue_lt hm hz'.1) (residue_lt hm hw'.1)

/-- Adding a new prime gives at most p-1 lifts. Adding a repeated
prime gives at most p lifts. -/
private theorem lifts {p k : ℕ} (hp : p.Prime) (hk : 0 < k) (n N a : ℕ) :
    (fibre (p*k) k n N a).card * k.totient ≤ (p*k).totient := by
  have hm := Nat.mul_pos hp.pos hk
  by_cases hd : p ∣ k
  · rw [Nat.totient_mul_of_prime_of_dvd hp hd]
    apply Nat.mul_le_mul_right
    apply le_trans _ (card_range p).le
    apply card_le_card_of_injOn (fun z => z/k)
    · intro z hz
      exact mem_range.mpr ((Nat.div_lt_iff_lt_mul hk).mpr (residue_lt hm (mem_filter.mp hz).1))
    intro z hz w hw he
    have hr := (mem_filter.mp hz).2.trans (mem_filter.mp hw).2.symm
    change z/k = w/k at he
    exact (Nat.mod_add_div z k).symm.trans (by rw [hr,he,Nat.mod_add_div])
  let : Fact p.Prime := ⟨hp⟩
  rw [Nat.totient_mul_of_prime_of_not_dvd hp hd]
  apply Nat.mul_le_mul_right
  exact (new_lifts hp hk hd n N a).trans (local_bound n N)

private def freq (m n N z : ℕ) :=
  ((range N).filter fun i => value n i % m = z).card

private theorem group_freq {m k : ℕ} (hd : k ∣ m) (n N a : ℕ) :
    ∑ z ∈ fibre m k n N a, freq m n N z = freq k n N a := by
  unfold freq
  rw [sum_card_fiberwise_eq_card_filter]
  congr 1
  ext i
  simp only [mem_filter,fibre,Nat.mod_mod_of_dvd _ hd,and_congr_right_iff]
  intro hi
  exact and_iff_right (mem_image_of_mem _ hi)

private theorem refine_bound {p k n N u v : ℕ}
    (h : ∀ a, u * (fibre (p*k) k n N a).card ≤ v) :
    u * pairs k n N ≤ v * pairs (p*k) n N := by
  have hd := dvd_mul_left k p
  have ht : ∀ z ∈ residues (p*k) n N, z % k ∈ residues k n N := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    rw [Nat.mod_mod_of_dvd _ hd]
    exact mem_image_of_mem _ hi
  change u * (∑ a ∈ residues k n N, freq k n N a ^ 2) ≤
    v * (∑ z ∈ residues (p*k) n N, freq (p*k) n N z ^ 2)
  rw [← sum_fiberwise_of_maps_to ht (fun z => freq (p*k) n N z ^ 2),mul_sum,mul_sum]
  apply sum_le_sum
  intro a _
  have hs := sum_mul_sq_le_sq_mul_sq (fibre (p*k) k n N a)
    (fun _ => (1 : ℕ)) (freq (p*k) n N)
  simp only [one_mul,one_pow,sum_const,smul_eq_mul,mul_one,group_freq hd] at hs
  apply (Nat.mul_le_mul_left _ hs).trans
  rw [← mul_assoc]
  exact Nat.mul_le_mul_right _ (h a)

theorem prime_step {p k : ℕ} (hp : p.Prime) (hk : 0 < k) (n N : ℕ) :
    k.totient * pairs k n N ≤ (p*k).totient * pairs (p*k) n N := by
  apply refine_bound
  intro a
  rw [mul_comm]
  exact lifts hp hk n N a

/-- A relative test can only succeed if the sample uses more than
half as many residues as there are units modulo p. -/
theorem support_loss {p k n N : ℕ} (hp : p.Prime) (hk : 0 < k) (hd : ¬ p ∣ k)
    (hs : 2 * (localImage p n N).card ≤ p-1) :
    2 * pairs k n N ≤ (p-1) * pairs (p*k) n N :=
  refine_bound fun a => (Nat.mul_le_mul_left 2 (new_lifts hp hk hd n N a)).trans hs

/-- After the last hit a permanent miss forces a factor of two
relative to every auxiliary modulus coprime to p. -/
theorem relative_loss {p : ℕ} (hm : p ∈ MissingPrimes) :
    ∃ B, ∀ n ≥ B, ∀ k : ℕ, 0 < k → ¬ p ∣ k → ∀ N,
      2 * pairs k n N ≤ (p-1) * pairs (p*k) n N := by
  have hf : (↑({p} : Finset ℕ) : Set ℕ) ⊆ MissingPrimes := by simpa using hm
  obtain ⟨B,hB⟩ := late_half hf
  exact ⟨B,fun n hn k hk hd N => support_loss hm.1 hk hd (hB n hn p (mem_singleton_self _) N)⟩

/-- One improvement over the factor of two, arbitrarily late. The
auxiliary modulus can be chosen freely for each test. -/
def Relative : Prop :=
  ∀ p : ℕ, p.Prime → 3 < p → ∀ B : ℕ, ∃ n ≥ B, ∃ k N : ℕ, 0 < k ∧ ¬ p ∣ k ∧
    (p-1) * pairs (p*k) n N < 2 * pairs k n N

theorem mullin_of_relative (h : Relative) : MullinConjecture := by
  intro p hp
  have hprime := (isPrime_iff_natPrime _).mp hp
  rcases le_or_gt p 3 with hle|hgt
  · have := hprime.two_le
    rcases (show p = 2 ∨ p = 3 by omega) with rfl|rfl
    · exact ⟨0,seq_zero⟩
    · exact ⟨1,seq_one⟩
  by_contra! hmiss
  obtain ⟨B,hB⟩ := relative_loss (p := p) ⟨hprime,hmiss⟩
  obtain ⟨n,hn,k,N,hk,hd,ht⟩ := h p hprime hgt B
  exact ht.not_ge (hB n hn k hk hd N)

/-- The normalized pair count can only increase at a multiple. -/
theorem monotone {k m : ℕ} (hm : 0 < m) (hd : k ∣ m) (n N : ℕ) :
    k.totient * pairs k n N ≤ m.totient * pairs m n N := by
  obtain ⟨r,rfl⟩ := hd
  rw [mul_comm] at hm
  rw [mul_comm k r]
  induction r using Nat.recOnMul generalizing k with
  | zero => simp at hm
  | one => simp
  | prime p hp => exact prime_step hp (Nat.pos_of_mul_pos_left hm) n N
  | mul a b ha hb =>
    rw [mul_assoc] at hm ⊢
    exact (hb (Nat.pos_of_mul_pos_left hm)).trans (ha hm)

theorem baseline {m : ℕ} (hm : 0 < m) (n N : ℕ) :
    N^2 ≤ m.totient * pairs m n N := by
  have ha : Absent ∅ n := by simp [Absent]
  have h := WindowEnergy.pairs_bound hm ha N
  simp only [filter_empty,card_empty,add_zero] at h
  omega

/-- The loss on a single modulus is repeated on each multiple. -/
theorem amplify {k : ℕ} (hk : 0 < k) (X n N : ℕ) :
    X * N^2 + X/k * (k.totient * pairs k n N - N^2) ≤ energy X n N := by
  let d := k.totient * pairs k n N - N^2
  have he : X * N^2 = ∑ _m ∈ Ioc 0 X, N^2 := by simp
  have hf : X/k * d = ∑ m ∈ Ioc 0 X, if k ∣ m then d else 0 := by
    rw [← sum_filter,sum_const,Nat.Ioc_filter_dvd_card_eq_div,smul_eq_mul]
  rw [he,hf,← sum_add_distrib]
  apply sum_le_sum
  intro m hm
  have hp := (mem_Ioc.mp hm).1
  split
  next hd =>
    unfold d
    rw [Nat.add_sub_of_le (baseline hk n N)]
    exact monotone hp hd n N
  next => rw [add_zero]; exact baseline hp n N

/-- One finite sample per modulus. No simultaneous choice required. -/
def Local (δ : ℝ) : Prop :=
  ∀ k : ℕ, 0 < k → ∃ n N : ℕ, 0 < N ∧
    ((k.totient * pairs k n N : ℕ) : ℝ) ≤ (1+δ)*(N:ℝ)^2

theorem averaged_of_local {δ : ℝ} (h : Local δ) : Averaged δ := by
  intro X
  obtain ⟨n,N,hN,hc⟩ := h X.factorial (Nat.factorial_pos X)
  refine ⟨X,le_rfl,n,N,hN,?_⟩
  rw [energy,Nat.cast_sum]
  calc
    _ ≤ ∑ _m ∈ Ioc 0 X, (1+δ)*(N:ℝ)^2 := by
      apply sum_le_sum
      intro m hm
      obtain ⟨hp,hle⟩ := mem_Ioc.mp hm
      exact (Nat.cast_le.mpr (monotone (Nat.factorial_pos X) (Nat.dvd_factorial hp hle) n N)).trans hc
    _ = _ := by rw [sum_const,Nat.card_Ioc,Nat.sub_zero,nsmul_eq_mul]; ring

theorem local_of_averaged (h : ∀ δ : ℝ, 0 < δ → Averaged δ)
    {ε : ℝ} (he : 0 < ε) : Local ε := by
  intro k hk
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  obtain ⟨X,hX,n,N,hN,hb⟩ := h (ε/(2*k)) (by positivity) k
  refine ⟨n,N,hN,?_⟩
  have hx : 0 < (X:ℝ) := by exact_mod_cast (hk.trans_le hX)
  let d := k.totient * pairs k n N - N^2
  have hd : (X:ℝ)*(N:ℝ)^2 + (X/k : ℕ)*(d:ℝ) ≤ (1+ε/(2*k))*X*(N:ℝ)^2 :=
    le_trans (by exact_mod_cast amplify hk X n N) hb
  have hr : (X:ℝ) ≤ 2*k*(X/k : ℕ) := by
    have hu := Nat.lt_mul_div_succ X hk
    have hl := Nat.mul_le_mul_left k (show 1 ≤ X/k from
      (Nat.le_div_iff_mul_le hk).mpr (by simpa using hX))
    exact_mod_cast (show X ≤ 2*k*(X/k) by nlinarith)
  have ht := mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg (α := ℝ) d)
  have hf := mul_le_mul_of_nonneg_left hd (show 0 ≤ (2:ℝ)*k by positivity)
  field_simp at hf
  unfold d at ht hf
  rw [Nat.cast_sub (baseline hk n N),Nat.cast_pow] at ht hf
  apply le_of_mul_le_mul_left _ hx
  linarith only [ht,hf]

theorem near_mean_iff :
    (∀ δ : ℝ, 0 < δ → Averaged δ) ↔ (∀ ε : ℝ, 0 < ε → Local ε) :=
  ⟨fun h _ he => local_of_averaged h he, fun h δ hd => averaged_of_local (h δ hd)⟩

end WindowLifting
