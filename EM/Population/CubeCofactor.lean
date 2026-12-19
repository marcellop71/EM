import EM.Population.CubeWitness
import EM.Population.CubicDescent
import EM.Population.SquareCofactor

/-!
# Cubes and least missing prime captures

A late capture has a larger prime factor with exponent nonzero modulo
three. For selected primes outside ±1 modulo nine there are even many
earlier split primes witnessing the obstruction. The arithmetic hypothesis
is discharged in the joint PF1 check.
-/

open Finset Mullin EuclidClasses QuadraticStep HeadDynamics CubeWitness

namespace CubeCofactor

/-- All factors except possibly the selected prime occur in cubes. -/
def Thin (n : ℕ) : Prop :=
  ∃ b x : ℕ, prod n + 1 = seq (n+1)^b * x^3

/-- A larger factor left behind at the step with exponent nonzero mod 3. -/
def Passed (n r : ℕ) : Prop :=
  r.Prime ∧ seq (n+1) < r ∧ r ∣ prod n + 1 ∧ ¬3 ∣ (prod n + 1).factorization r

theorem thin_of_cube {n x : ℕ} (h : cofactor n = x^3) : Thin n :=
  ⟨1,x,by rw [pow_one,← h,seq_mul_cofactor]⟩

theorem exists_passed {n : ℕ} (h : ¬ Thin n) : ∃ r, Passed n r := by
  let E := prod n + 1
  let p := seq (n+1)
  have he : E ≠ 0 := Nat.succ_ne_zero _
  have hp : p ∈ E.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨seq_nat_prime _,seq_succ_dvd_euclid n,he⟩
  let S := E.primeFactors.erase p
  by_contra hn
  apply h
  refine ⟨E.factorization p,∏ r ∈ S, r^(E.factorization r / 3),?_⟩
  have hc : ∀ r ∈ S, 3 ∣ E.factorization r := by
    intro r hr
    obtain ⟨hrp,hr'⟩ := mem_erase.mp hr
    obtain ⟨hrq,hd,_⟩ := Nat.mem_primeFactors.mp hr'
    have hle : p ≤ r := by
      unfold p
      rw [seq_succ]
      exact Euclid.minFac_min' _ _ (by have := prod_ge_two n; omega) hrq.two_le hd
    exact of_not_not fun h' => hn ⟨r,hrq,lt_of_le_of_ne hle hrp.symm,hd,h'⟩
  calc
    E = ∏ r ∈ E.primeFactors, r^E.factorization r := Nat.prod_primeFactors_pow_factorization he
    _ = p^E.factorization p * ∏ r ∈ S, r^E.factorization r :=
      (mul_prod_erase _ _ hp).symm
    _ = _ := by
      rw [← Finset.prod_pow]
      congr 1
      apply prod_congr rfl
      intro r hr
      rw [← pow_mul,Nat.div_mul_cancel (hc r hr)]

private theorem mod_nine {n : ℕ} (hn : 1 ≤ n) :
    (prod n + 1)%9 = 4 ∨ (prod n + 1)%9 = 7 := by
  obtain ⟨h3,h9⟩ := CubicDescent.single_prod hn
  omega

private theorem cube_mod (x : ℕ) : x^3%9 = 0 ∨ x^3%9 = 1 ∨ x^3%9 = 8 := by
  rw [Nat.pow_mod]
  have := Nat.mod_lt x (show 0 < 9 by decide)
  interval_cases x%9 <;> norm_num

/-- The selected exponent cannot vanish modulo 3. If it is 2 modulo 3,
square the Euclid number to isolate one copy of the selected prime. -/
theorem Thin.reduce {n : ℕ} (hs : Thin n) (hn : 1 ≤ n) :
    ∃ e x : ℕ, (e = 1 ∨ e = 2) ∧ (prod n + 1)^e = seq (n+1)*x^3 := by
  obtain ⟨b,x,h⟩ := hs
  let p := seq (n+1)
  let y := p^(b/3)*x
  have he : prod n + 1 = p^(b%3)*y^3 := by
    unfold y p
    rw [h,mul_pow,← pow_mul,← mul_assoc,← pow_add,Nat.mul_comm (b/3),Nat.mod_add_div]
  rcases (show b%3 = 0 ∨ b%3 = 1 ∨ b%3 = 2 by omega) with hb|hb|hb
  · rw [hb,pow_zero,one_mul] at he
    have hm := mod_nine hn
    rw [he] at hm
    have := cube_mod y
    omega
  · rw [hb,pow_one] at he
    exact ⟨1,y,Or.inl rfl,by rw [pow_one,he]⟩
  · rw [hb] at he
    refine ⟨2,p*y^2,Or.inr rfl,?_⟩
    rw [he]
    change (p^2*y^3)^2 = p*(p*y^2)^3
    ring

theorem three_free {n : ℕ} (hn : 1 ≤ n) : ¬3 ∣ seq (n+1) := by
  intro hd
  have := hd.trans (seq_succ_dvd_euclid n)
  have := three_dvd_prod hn
  omega

theorem Thin.nine {n : ℕ} (hs : Thin n) (hn : 1 ≤ n) : ¬9 ∣ seq (n+1)^2-1 := by
  obtain ⟨e,x,he,h⟩ := hs.reduce hn
  intro h9
  have hpos := (seq_nat_prime (n+1)).two_le
  have hp : 1 ≤ seq (n+1)^2 := by nlinarith
  have hp9 : seq (n+1)^2 % 9 = 1 := by omega
  have h' := congrArg (fun z : ℕ => z^2%9) h
  rw [mul_pow,Nat.mul_mod,hp9,one_mul,Nat.pow_mod (x^3)] at h'
  rcases he with rfl|rfl <;> rw [Nat.pow_mod ((prod n + 1)^_),Nat.pow_mod (prod n + 1)] at h' <;>
    rcases mod_nine hn with hm|hm <;> rcases cube_mod x with hx|hx|hx <;>
    norm_num [hm,hx] at h'

theorem Thin.missing {n r : ℕ} (hs : Thin n) (hn : 1 ≤ n) (hr : r.Prime)
    (hd : Detects (seq (n+1)) r) : Missing n r := by
  obtain ⟨e,x,_,he⟩ := hs.reduce hn
  refine ⟨hr,?_⟩
  rintro ⟨i,hi,hi'⟩
  have hrp : r ∣ prod n := hi' ▸ seq_dvd_prod i n hi
  apply hd x
  rw [← he,← ZMod.natCast_eq_natCast_iff,Nat.cast_pow,Nat.cast_add,
    (ZMod.natCast_eq_zero_iff _ _).mpr hrp,Nat.cast_one,zero_add,one_pow]

/-- A fixed proportional gap between the least missing prime and the
multiplier. No assumption on preceding prime runs is needed. -/
theorem Thin.gap (H : Input) {n : ℕ} (hs : Thin n) (hn : 1 ≤ n)
    (hp : (300*300^2)^2 ≤ seq (n+1)) :
    1200 * head n < 1199 * seq (n+1) := by
  obtain ⟨S,hsz,hS⟩ := many H (L := 3) (C := 300) (J := 1) (by decide)
    dvd_rfl (by decide) (by decide) (seq_nat_prime _) (three_free hn) (hs.nine hn)
    hp (fun _ hr _ _ _ => hr.pos)
  obtain ⟨r,hr⟩ := card_pos.mp (show 0 < S.card by omega)
  obtain ⟨hrp,_,_,hb,hd,_⟩ := hS r hr
  have := head_le (hs.missing hn hrp hd)
  omega

/-- After a sufficiently large head capture a larger prime has exponent
nonzero modulo three, even when the head itself is a repeated factor. -/
theorem capture_passed (H : Input) {n : ℕ} (hn : 1 ≤ n)
    (hp : (300*300^2)^2 ≤ seq (n+1)) (hc : seq (n+1) = head n) :
    ∃ r, Passed n r := by
  apply exists_passed
  intro hs
  have := hs.gap H hn hp
  omega

theorem capture_noncube (H : Input) {n : ℕ} (hn : 1 ≤ n)
    (hp : (300*300^2)^2 ≤ seq (n+1)) (hc : seq (n+1) = head n) :
    ¬ ∃ x : ℕ, cofactor n = x^3 := by
  rintro ⟨x,hx⟩
  have := (thin_of_cube hx).gap H hn hp
  omega

/-- A polynomial threshold suffices while the least missing prime is ≥ J. -/
theorem Thin.skipped (H : Input) {n J : ℕ} (hs : Thin n) (hn : 1 ≤ n)
    (hj : 1 ≤ J) (hh : J ≤ head n) (hp : (300*(300*J)^2)^2 ≤ seq (n+1)) :
    ∃ S : Finset ℕ, J ≤ 6*S.card ∧ ∀ r ∈ S, Missing n r ∧ r < seq (n+1) ∧
      r % 3 = 1 ∧ Detects (seq (n+1)) r := by
  obtain ⟨S,hsz,hS⟩ := many H (L := 3) (C := 300*J) (J := J) (by decide)
    dvd_rfl (by omega) le_rfl (seq_nat_prime _) (three_free hn) (hs.nine hn)
    hp (fun _ hr _ hd _ => hh.trans (head_le (hs.missing hn hr hd)))
  refine ⟨S,hsz,fun r hr => ?_⟩
  obtain ⟨hrp,hlt,hm,_,hd,_⟩ := hS r hr
  exact ⟨hs.missing hn hrp hd,hlt,hm,hd⟩

private theorem eventually_large (B : ℕ) :
    ∃ N, ∀ n ≥ N, 1 ≤ n ∧ B ≤ seq (n+1) := by
  have ht := Function.Injective.nat_tendsto_atTop
    (show Function.Injective seq from fun _ _ => seq_injective _ _)
  obtain ⟨N,hN⟩ := Filter.tendsto_atTop_atTop.mp ht B
  exact ⟨N+1, fun n hn => ⟨by omega,hN _ (by omega)⟩⟩

/-- Force every detecting prime to exceed a prescribed cutoff by
incorporating its factorial into the step size. -/
theorem detectors (H : Input) (k : ℕ) :
    ∃ N, ∀ n ≥ N, ¬9 ∣ seq (n+1)^2-1 →
      ∃ S : Finset ℕ, k ≤ S.card ∧ ∀ r ∈ S, r.Prime ∧ k < r ∧ r < seq (n+1) ∧
        r % 3 = 1 ∧ Detects (seq (n+1)) r := by
  let J := 6*k+1
  let L := 3*J.factorial
  let C := 100*L*J
  have hL : 0 < L := by unfold L; positivity
  have hj : k ≤ J := by unfold J; omega
  have hC : 100 ≤ C := by unfold C; nlinarith [show 1 ≤ J by unfold J; omega]
  obtain ⟨N,hN⟩ := eventually_large ((100*L*C^2)^2)
  refine ⟨N,fun n hn h9 => ?_⟩
  obtain ⟨hn',hp⟩ := hN n hn
  have hlarge : ∀ r : ℕ, r.Prime → ¬ r ∣ L → J < r := by
    intro r hr hrL
    exact lt_of_not_ge fun h => hrL (dvd_mul_of_dvd_right (hr.dvd_factorial.mpr h) _)
  obtain ⟨S,hsz,hS⟩ := many H (J := J) hL (dvd_mul_right _ _) hC le_rfl (seq_nat_prime _)
    (three_free hn') h9 hp (fun _ hr _ _ hd => (hlarge _ hr hd).le)
  refine ⟨S,by unfold J at hsz; omega,fun r hr => ?_⟩
  obtain ⟨hrp,hlt,hm,_,hd,hl⟩ := hS r hr
  exact ⟨hrp,hj.trans_lt (hlarge _ hrp hl),hlt,hm,hd⟩

/-- The count tends to infinity along thin stages, even if the head stalls. -/
theorem skipped_eventually (H : Input) (k : ℕ) :
    ∃ N, ∀ n ≥ N, Thin n → ∃ S : Finset ℕ, k ≤ S.card ∧ ∀ r ∈ S,
      Missing n r ∧ k < r ∧ r < seq (n+1) ∧ r % 3 = 1 ∧ Detects (seq (n+1)) r := by
  obtain ⟨N,hN⟩ := detectors H k
  refine ⟨N+1,fun n hn hs => ?_⟩
  have hn' : 1 ≤ n := by omega
  obtain ⟨S,hsz,hS⟩ := hN n (by omega) (hs.nine hn')
  exact ⟨S,hsz,fun r hr =>
    ⟨hs.missing hn' (hS r hr).1 (hS r hr).2.2.2.2,(hS r hr).2⟩⟩

/-- At a capture, every smaller detecting prime is already in the bag.
The cofactor represents the inverse of the multiplier at each such prime. -/
theorem capture_local (H : Input) (k : ℕ) :
    ∃ N, ∀ n ≥ N, seq (n+1) = head n → ¬9 ∣ seq (n+1)^2-1 →
      ∃ S : Finset ℕ, k ≤ S.card ∧ ∀ r ∈ S, InBag n r ∧ k < r ∧ r < seq (n+1) ∧
        r % 3 = 1 ∧ ∀ x : ℕ, ¬ Nat.ModEq r (cofactor n) (x^3) := by
  obtain ⟨N,hN⟩ := detectors H k
  refine ⟨N,fun n hn hc h9 => ?_⟩
  obtain ⟨S,hsz,hS⟩ := hN n hn h9
  refine ⟨S,hsz,fun r hr => ?_⟩
  obtain ⟨hrp,hk,hlt,hm,hd⟩ := hS r hr
  have hb := inBag_of_prime_lt_head (n := n) hrp (hlt.trans_eq hc)
  refine ⟨hb,hk,hlt,hm,fun x hx => hd x ?_⟩
  obtain ⟨i,hi,hi'⟩ := hb
  have hrp' : r ∣ prod n := hi' ▸ seq_dvd_prod i n hi
  refine (hx.symm.mul_left (seq (n+1))).trans ?_
  rw [seq_mul_cofactor,← ZMod.natCast_eq_natCast_iff,Nat.cast_add,
    (ZMod.natCast_eq_zero_iff _ _).mpr hrp',zero_add]

/-- Under MC the larger factor must be selected on a later return. -/
theorem capture_return (H : Input) (hmc : MullinConjecture) {n : ℕ}
    (hn : 1 ≤ n) (hp : (300*300^2)^2 ≤ seq (n+1)) (hc : seq (n+1) = head n) :
    ∃ r m, Passed n r ∧ n < m ∧ seq (m+1) = r ∧
      ((∏ k ∈ Ioc n m, seq k : ℕ) : ZMod r) = 1 := by
  obtain ⟨r,hr⟩ := capture_passed H hn hp hc
  obtain ⟨j,rfl⟩ := hmc r ((MullinGroup.isPrime_iff_natPrime _).mpr hr.1)
  have hj : n < j := SecondChances.lt_of_mem_hittingSet_captured hr.2.2.1
  have hne : n+1 ≠ j := fun he => hr.2.1.ne (congrArg seq he)
  have hm : n < j-1 := by omega
  have he : seq (j-1+1) = seq j := by rw [show j-1+1 = j by omega]
  refine ⟨seq j,j-1,hr,hm,he,(dvd_euclid_iff_prod_mul_eq_one hr.2.2.1 hm.le).mp ?_⟩
  exact he ▸ seq_succ_dvd_euclid (j-1)

/-- This retains the capture requirement. Infinitely many noncubes alone
would give a lower rung, infinitely many composites. -/
theorem mullin_iff_returns (H : Input) :
    MullinConjecture ↔ ∀ N, ∃ n r m, N ≤ n ∧ seq (n+1) = head n ∧
      Passed n r ∧ n < m ∧ seq (m+1) = r ∧ ((∏ k ∈ Ioc n m, seq k : ℕ) : ZMod r) = 1 := by
  constructor
  · intro hmc N
    obtain ⟨M,hM⟩ := eventually_large ((300*300^2)^2)
    obtain ⟨n,hn,hc⟩ := mullin_iff_head_captured_io.mp hmc (max M N)
    obtain ⟨hn',hp⟩ := hM n ((le_max_left _ _).trans hn)
    obtain ⟨r,m,h⟩ := capture_return H hmc hn' hp hc
    exact ⟨n,r,m,(le_max_right _ _).trans hn,hc,h⟩
  · intro h
    apply mullin_iff_head_captured_io.mpr
    intro N
    obtain ⟨n,_,_,hn,hc,_⟩ := h N
    exact ⟨n,hn,hc⟩

end CubeCofactor
