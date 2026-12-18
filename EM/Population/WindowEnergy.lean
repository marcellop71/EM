import EM.Population.WindowModuli
import EM.Population.HeadDomination

/-!
# A totient-weighted divisor sum on the ordered EM orbit

Include all residues (even zero), all ordered pairs (even the diagonal)
and all positive moduli up to X (even nonsquarefree ones). A single
upper bound on the resulting sum would control all missed primes.
The lower bounds here are unconditional.
-/

open Finset Mullin MullinGroup HeadDynamics QuadraticWindows WindowModuli
open scoped Classical

namespace WindowEnergy

/-- All observed residues, using canonical representatives. -/
def residues (m n N : ℕ) := (range N).image fun i => value n i % m

/-- Ordered pairs with equal residues, including the diagonal. -/
def pairs (m n N : ℕ) :=
  ∑ a ∈ residues m n N, ((range N).filter fun i => value n i % m = a).card ^ 2

def energy (X n N : ℕ) := ∑ m ∈ Ioc 0 X, m.totient * pairs m n N

def localImage (p n N : ℕ) :=
  (range N).image fun i => (value n i : ZMod p)

private theorem local_absent {p n : ℕ} [Fact p.Prime] (h : ¬ InBag n p) (N : ℕ) :
    (localImage p n N).card ≤ (p-1)/2 + 1 := by
  have hs : localImage p n N ⊆ insert 0 (seen p n (range N)) := by
    intro x hx
    by_cases hz : x = 0
    · exact mem_insert.mpr (.inl hz)
    exact mem_insert.mpr (.inr (mem_erase.mpr ⟨hz,hx⟩))
  exact (card_le_card hs).trans ((card_insert_le _ _).trans (Nat.add_le_add_right (half_bound h _) _))

theorem window_unit {p n : ℕ} [Fact p.Prime] (hp : InBag n p) (k : ℕ) :
    (window n k : ZMod p) ≠ 0 := by
  induction k with
  | zero => simp [window]
  | succ k ih =>
    rw [window_succ,Nat.cast_mul]
    apply mul_ne_zero ih
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro hd
    obtain ⟨i,hi,he⟩ := hp
    have hu := (Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime)
      (EuclidClasses.seq_nat_prime _)).mp hd
    have := seq_injective _ _ (he.trans hu)
    omega

theorem local_bound {p : ℕ} [Fact p.Prime] (n N : ℕ) :
    (localImage p n N).card ≤ p-1 := by
  by_cases h : InBag n p
  · have hs : localImage p n N ⊆ (univ : Finset (ZMod p)).erase 0 := by
      intro x hx
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      rw [after_capture h]
      exact mem_erase.mpr ⟨window_unit h _,mem_univ _⟩
    exact (card_le_card hs).trans (by rw [card_erase_of_mem (mem_univ _),card_univ,ZMod.card])
  have he : p ≠ 2 := fun he => h ⟨0,Nat.zero_le _,seq_zero.trans he.symm⟩
  have := (Fact.out : p.Prime).two_le
  have := local_absent h N
  omega

/-- Distinct residues modulo m are distinguished by their residues at
all prime divisors and the quotient by the radical. -/
private theorem separate {m z w : ℕ}
    (hd : z / (∏ p ∈ m.primeFactors, p) = w / (∏ p ∈ m.primeFactors, p))
    (hr : ∀ p ∈ m.primeFactors, (z : ZMod p) = (w : ZMod p)) : z = w := by
  wlog h : z ≤ w generalizing z w
  · exact (this hd.symm (fun p hp => (hr p hp).symm) (by omega)).symm
  let R := ∏ p ∈ m.primeFactors, p
  have hm : z ≡ w [MOD R] := by
    apply (Nat.modEq_iff_dvd' h).mpr
    apply prod_dvd_of_isRelPrime
    · intro p hp r hr hne
      exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
        (Nat.prime_of_mem_primeFactors hr)).mpr hne)
    intro p hp
    exact (Nat.modEq_iff_dvd' h).mp ((ZMod.natCast_eq_natCast_iff ..).mp (hr p hp))
  change z % R = w % R at hm
  change z / R = w / R at hd
  calc
    z = z % R + R * (z / R) := (Nat.mod_add_div z R).symm
    _ = w := by rw [hm,hd,Nat.mod_add_div]

theorem lift_bound {m : ℕ} (hm : 0 < m) (n N : ℕ) :
    (residues m n N).card ≤
    (m / ∏ p ∈ m.primeFactors, p) * ∏ p ∈ m.primeFactors, (localImage p n N).card := by
  let R := ∏ p ∈ m.primeFactors, p
  have hd : R ∣ m := Nat.prod_primeFactors_dvd m
  let f (z : ℕ) := (z/R,fun p : ↥m.primeFactors => (z : ZMod p.val))
  let T := range (m/R) ×ˢ Fintype.piFinset
    (fun p : ↥m.primeFactors => localImage p.val n N)
  have hc : (residues m n N).card ≤ T.card := by
    apply card_le_card_of_injOn f
    · intro z hz
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
      apply mem_product.mpr
      constructor
      · apply mem_range.mpr
        apply (Nat.div_lt_iff_lt_mul (Nat.pos_of_dvd_of_pos hd hm)).mpr
        rw [Nat.div_mul_cancel hd]
        exact Nat.mod_lt _ hm
      apply Fintype.mem_piFinset.mpr
      intro p
      refine mem_image.mpr ⟨i,hi,?_⟩
      exact (ZMod.natCast_eq_natCast_iff ..).mpr
        (Nat.ModEq.of_dvd (Nat.dvd_of_mem_primeFactors p.property) (Nat.mod_modEq _ _).symm)
    intro z _ w _ he
    exact separate (m := m) (congrArg Prod.fst he)
      (fun p hp => congrFun (congrArg Prod.snd he) ⟨p,hp⟩)
  unfold T at hc
  rw [card_product, card_range, Fintype.card_piFinset] at hc
  rw [← Finset.prod_attach m.primeFactors (fun p => (localImage p n N).card)]
  exact hc

/-- We can charge for any finite list of primes ≥ 5 still absent at
the start, even if some are taken inside the sample. -/
def Absent (F : Finset ℕ) (n : ℕ) : Prop :=
  ∀ p ∈ F, p.Prime ∧ 5 ≤ p ∧ ¬ InBag n p

private theorem product_bound {F : Finset ℕ} {n : ℕ} (hf : Absent F n)
    (N : ℕ) (G : Finset ℕ) (hg : ∀ p ∈ G, p.Prime) :
    (3 + (G.filter fun p => p ∈ F).card) * (∏ p ∈ G, (localImage p n N).card) ≤
      3 * ∏ p ∈ G, (p-1) := by
  induction G using Finset.induction_on with
  | empty => simp
  | @insert p G hp ih =>
    let : Fact p.Prime := ⟨hg p (mem_insert_self _ _)⟩
    have hu := local_bound (p := p) n N
    specialize ih (fun r hr => hg r (mem_insert_of_mem hr))
    let k := (G.filter fun r => r ∈ F).card
    have step : (3 + ((insert p G).filter fun r => r ∈ F).card) *
        (localImage p n N).card ≤ (3 + k) * (p-1) := by
      rw [filter_insert]
      by_cases he : p ∈ F
      · rw [ite_eq_left he,card_insert_of_notMem (fun h => hp (mem_filter.mp h).1)]
        have h1 := (hf _ he).2.1
        have h2 := local_absent (hf _ he).2.2 N
        have h3 : 4 * (localImage p n N).card ≤ 3 * (p-1) := by omega
        change (3+(k+1)) * _ ≤ _
        linarith only [h3,Nat.mul_le_mul_left k hu]
      rw [ite_eq_right he]
      exact Nat.mul_le_mul_left _ hu
    rw [prod_insert hp,prod_insert hp,← mul_assoc]
    exact (Nat.mul_le_mul_right _ step).trans (by
      simpa only [k,mul_assoc,mul_left_comm,mul_comm] using Nat.mul_le_mul_left (p-1) ih)

theorem support_bound {m n : ℕ} (hm : 0 < m) {F : Finset ℕ} (hf : Absent F n) (N : ℕ) :
    (3 + (F.filter fun p => p ∣ m).card) * (residues m n N).card ≤ 3 * m.totient := by
  have he : (F.filter fun p => p ∣ m) = m.primeFactors.filter fun p => p ∈ F := by
    ext p
    rw [mem_filter,mem_filter,Nat.mem_primeFactors]
    exact ⟨fun h => ⟨⟨(hf p h.1).1,h.2,hm.ne'⟩,h.1⟩,fun h => ⟨h.2,h.1.2.1⟩⟩
  have hb := product_bound hf N m.primeFactors fun _ hp => Nat.prime_of_mem_primeFactors hp
  rw [he,Nat.totient_eq_div_primeFactors_mul]
  apply (Nat.mul_le_mul_left _ (lift_bound hm n N)).trans
  simpa only [mul_assoc,mul_left_comm,mul_comm] using
    Nat.mul_le_mul_left (m / ∏ p ∈ m.primeFactors, p) hb

theorem cauchy (m n N : ℕ) :
    N^2 ≤ (residues m n N).card * pairs m n N := by
  let f (a : ℕ) := ((range N).filter fun i => value n i % m = a).card
  have he : ∑ a ∈ residues m n N, f a = N := by
    unfold f
    rw [sum_card_fiberwise_eq_card_filter,filter_true_of_mem,card_range]
    exact fun _ hi => mem_image_of_mem _ hi
  have hs := sum_mul_sq_le_sq_mul_sq (residues m n N) (fun _ => (1 : ℕ)) f
  simp only [one_mul,one_pow,sum_const,smul_eq_mul,mul_one,he] at hs
  exact hs

theorem pairs_bound {m n : ℕ} (hm : 0 < m) {F : Finset ℕ} (hf : Absent F n) (N : ℕ) :
    (3 + (F.filter fun p => p ∣ m).card) * N^2 ≤ 3 * (m.totient * pairs m n N) := by
  apply (Nat.mul_le_mul_left _ (cauchy m n N)).trans
  rw [← mul_assoc,← mul_assoc]
  exact Nat.mul_le_mul_right _ (support_bound hm hf N)

/-- Totient weights normalize the uniform distribution on units to
exactly X times N². Absent primes force a quantifiable excess. -/
theorem finite_bound {n : ℕ} {F : Finset ℕ} (hf : Absent F n) (X N : ℕ) :
    (3*(X:ℝ) + ∑ m ∈ Ioc 0 X, hits F m) * (N:ℝ)^2 ≤ 3 * (energy X n N : ℝ) := by
  have hc : 3*(X:ℝ) = ∑ _m ∈ Ioc 0 X, (3:ℝ) := by
    simp [Nat.card_Ioc,mul_comm]
  rw [hc,← sum_add_distrib,sum_mul,energy,Nat.cast_sum,mul_sum]
  apply sum_le_sum
  intro m hm
  unfold hits
  exact_mod_cast pairs_bound (mem_Ioc.mp hm).1 hf N

/-- If the excess is small, so is the reciprocal mass absent at this
very start. The error term is just the rounding of counts of multiples. -/
theorem finite_weight {X n N : ℕ} (hN : 0 < N) {F : Finset ℕ} (hf : Absent F n)
    {δ : ℝ} (he : (energy X n N : ℝ) ≤ (1+δ)*X*(N:ℝ)^2) :
    X * (weight F - 3*δ) ≤ F.card := by
  have hh : 3*(X:ℝ) + ∑ m ∈ Ioc 0 X, hits F m ≤ 3*((1+δ)*X) := by
    apply le_of_mul_le_mul_right _ (show 0 < (N:ℝ)^2 by positivity)
    rw [mul_assoc]
    exact (finite_bound hf X N).trans (mul_le_mul_of_nonneg_left he (by norm_num))
  linarith only [hh,firstMoment F (fun _ hp => (hf _ hp).1) X]

/-- Open upper bound along a subsequence. The start and the length
may vary with X, but are common to every modulus in the sum. -/
def Averaged (δ : ℝ) : Prop :=
  ∀ X₀ : ℕ, ∃ X ≥ X₀, ∃ n N : ℕ, 0 < N ∧ (energy X n N : ℝ) ≤ (1+δ)*X*(N:ℝ)^2

private theorem large_excess {F : Finset ℕ} {δ : ℝ} (h : 3*δ < weight F) :
    ∃ X₀ : ℕ, ∀ X ≥ X₀, ∀ n N : ℕ, Absent F n → 0 < N →
      (1+δ)*X*(N:ℝ)^2 < (energy X n N : ℝ) := by
  obtain ⟨X₀,hX₀⟩ := exists_nat_gt ((F.card:ℝ)/(weight F-3*δ))
  refine ⟨X₀,fun X hX n N hf hN => ?_⟩
  have hl := (div_lt_iff₀ (sub_pos.mpr h)).mp (hX₀.trans_le (Nat.cast_le.mpr hX))
  exact lt_of_not_ge (fun he => hl.not_ge (finite_weight hN hf he))

/-- Uniform in the length. No bounded set of starts can supply the
upper bound, even if the allowed constant is arbitrarily large. -/
theorem bounded_starts (B : ℕ) (δ : ℝ) :
    ∃ X₀ : ℕ, ∀ X ≥ X₀, ∀ n ≤ B, ∀ N : ℕ, 0 < N →
      (1+δ)*X*(N:ℝ)^2 < (energy X n N : ℝ) := by
  let L := 5 + (range (B+1)).sup seq
  let G (a : ℕ) := (range a).filter Nat.Prime
  obtain ⟨a,ha,ha'⟩ := ((Filter.eventually_ge_atTop L).and
    (HeadDomination.tendsto_sum_inv_primes.eventually
      (Filter.eventually_gt_atTop (weight (G L) + 3*δ)))).exists
  have hs : G L ⊆ G a := filter_subset_filter _ (range_mono ha)
  have hw : 3*δ < weight (G a \ G L) := by
    change weight (G L) + 3*δ < weight (G a) at ha'
    unfold weight at *
    linarith only [ha',sum_sdiff hs (f := fun p : ℕ => 1/(p:ℝ))]
  obtain ⟨X₀,hX₀⟩ := large_excess hw
  refine ⟨X₀,fun X hX n hn N hN => hX₀ X hX n N ?_ hN⟩
  intro p hp
  obtain ⟨hp,hh⟩ := mem_sdiff.mp hp
  have hprime := (mem_filter.mp hp).2
  have hl : L ≤ p := le_of_not_gt fun h => hh (mem_filter.mpr ⟨mem_range.mpr h,hprime⟩)
  unfold L at hl
  refine ⟨hprime,by omega,?_⟩
  rintro ⟨i,hi,he⟩
  have hi' := le_sup (f := seq) (mem_range.mpr (show i < B+1 by omega))
  omega

/-! ## The sharp loss after the last small hit -/

/-- The least-prime rule ensures that every fixed prime divides only
finitely many Euclid numbers. Beyond those hits there is no zero
residue to add back to the half-sized image. -/
theorem late_half {F : Finset ℕ} (hm : (↑F : Set ℕ) ⊆ MissingPrimes) :
    ∃ B, ∀ n ≥ B, ∀ p ∈ F, ∀ N, 2 * (localImage p n N).card ≤ p-1 := by
  obtain ⟨B,hB⟩ := SecondChances.exists_stage_no_hit F.finite_toSet
  refine ⟨B,fun n hn p hp N => ?_⟩
  have hu := hm hp
  let : Fact p.Prime := ⟨hu.1⟩
  have ha : ¬ InBag n p := fun ⟨i,_,hi⟩ => hu.2 i hi
  have hs : localImage p n N ⊆ seen p n (range N) := by
    intro z hz
    refine mem_erase.mpr ⟨?_,hz⟩
    obtain ⟨i,_,rfl⟩ := mem_image.mp hz
    apply mt (fun h => mul_eq_zero_of_right (prod n : ZMod p) h)
    rw [identity]
    apply mul_ne_zero
    · exact mt inBag_iff_zero.mpr (fun ⟨k,_,he⟩ => hu.2 k he)
    rw [← Nat.cast_one,← Nat.cast_add,Ne,ZMod.natCast_eq_zero_iff]
    exact hB (n+i) (by omega) p hp hu.1
  have := (card_le_card hs).trans (half_bound ha _)
  omega

theorem simultaneous {n m : ℕ} (hp : 0 < m) {F : Finset ℕ}
    (h : ∀ p ∈ F, ∀ N, 2 * (localImage p n N).card ≤ p-1) (N : ℕ) :
    2 ^ (m.primeFactors.filter fun p => p ∈ F).card * N^2 ≤ m.totient * pairs m n N := by
  apply (Nat.mul_le_mul_left _ (cauchy m n N)).trans
  rw [← mul_assoc]
  apply Nat.mul_le_mul_right
  apply (Nat.mul_le_mul_left _ (lift_bound hp n N)).trans
  rw [Nat.totient_eq_div_primeFactors_mul,mul_left_comm]
  apply Nat.mul_le_mul_left
  rw [← prod_const,prod_filter,← prod_mul_distrib]
  apply Finset.prod_le_prod
  intro p hpm
  by_cases hf : p ∈ F
  · rw [ite_eq_left hf]
    exact h p hf N
  let : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hpm⟩
  rw [ite_eq_right hf,one_mul]
  exact local_bound n N

/-- Count a contribution for every subset whose product divides m. -/
theorem subset_sum {F : Finset ℕ} (hm : (↑F : Set ℕ) ⊆ MissingPrimes)
    {n : ℕ} (h : ∀ p ∈ F, ∀ N, 2 * (localImage p n N).card ≤ p-1) (X N : ℕ) :
    (∑ S ∈ F.powerset, X / ∏ p ∈ S, p) * N^2 ≤ energy X n N := by
  simp_rw [← Nat.Ioc_filter_dvd_card_eq_div,card_filter]
  rw [sum_comm,sum_mul]
  apply sum_le_sum
  intro m hmx
  have hpos := (mem_Ioc.mp hmx).1
  apply le_trans _ (simultaneous hpos h N)
  apply Nat.mul_le_mul_right
  rw [← card_filter,← card_powerset]
  apply card_le_card
  intro S hs
  obtain ⟨hs,hd⟩ := mem_filter.mp hs
  apply mem_powerset.mpr
  intro p hps
  have hp := mem_powerset.mp hs hps
  exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
    ⟨(hm hp).1,(dvd_prod_of_mem (fun p : ℕ => p) hps).trans hd,hpos.ne'⟩,hp⟩

noncomputable def factor (F : Finset ℕ) := ∏ p ∈ F, (1+1/(p:ℝ))

private theorem rounded {F : Finset ℕ} (hm : (↑F : Set ℕ) ⊆ MissingPrimes) (X : ℕ) :
    X * factor F ≤ ((∑ S ∈ F.powerset, X / ∏ p ∈ S, p : ℕ) : ℝ) + F.powerset.card := by
  have he : (F.powerset.card : ℝ) = ∑ _S ∈ F.powerset, (1:ℝ) := by simp
  rw [factor,prod_one_add,mul_sum,he,Nat.cast_sum,← sum_add_distrib]
  apply sum_le_sum
  intro S hs
  have hp : 0 < ∏ p ∈ S, p := Finset.prod_pos fun _ ha => (hm (mem_powerset.mp hs ha)).1.pos
  rw [prod_div_distrib,prod_const_one,← Nat.cast_prod,← mul_div_assoc,mul_one,
    div_le_iff₀ (by exact_mod_cast hp : 0 < ((∏ p ∈ S, p : ℕ) : ℝ)),mul_comm]
  exact_mod_cast (Nat.lt_mul_div_succ X hp).le

/-- A fixed excess budget controls a finite Euler product over the
missed primes. No limits are interchanged. -/
theorem missed_factor {δ : ℝ} (h : Averaged δ) {F : Finset ℕ}
    (hm : (↑F : Set ℕ) ⊆ MissingPrimes) : factor F ≤ 1+δ := by
  by_contra! hgt
  obtain ⟨B,hB⟩ := late_half hm
  obtain ⟨X₁,hX₁⟩ := bounded_starts B δ
  obtain ⟨X₂,hX₂⟩ := exists_nat_gt ((F.powerset.card:ℝ)/(factor F - (1+δ)))
  obtain ⟨X,hX,n,N,hN,he⟩ := h (max X₁ X₂)
  obtain ⟨hl,hr⟩ := max_le_iff.mp hX
  have hn : B < n := lt_of_not_ge (fun hu => he.not_gt (hX₁ X hl n hu N hN))
  have hs : ((∑ S ∈ F.powerset, X / ∏ p ∈ S, p : ℕ) : ℝ) ≤ (1+δ)*X := by
    apply le_of_mul_le_mul_right _ (show 0 < (N:ℝ)^2 by positivity)
    exact le_trans (by exact_mod_cast subset_sum hm (hB n hn.le) X N) he
  have hh := (div_lt_iff₀ (sub_pos.mpr hgt)).mp (hX₂.trans_le (Nat.cast_le.mpr hr))
  linarith only [hh,hs,rounded hm X]

theorem weight_le_factor (F : Finset ℕ) : 1 + weight F ≤ factor F := by
  induction F using Finset.induction_on with
  | empty => simp [weight,factor]
  | @insert p F hp ih =>
    rw [weight,sum_insert hp,factor,prod_insert hp]
    have hw : 0 ≤ weight F := by unfold weight; positivity
    unfold weight factor at *
    nlinarith only [ih,mul_nonneg (show 0 ≤ 1/(p:ℝ) by positivity) hw,
      mul_le_mul_of_nonneg_left ih (show 0 ≤ 1/(p:ℝ) by positivity)]

theorem missed_weight {δ : ℝ} (h : Averaged δ) {F : Finset ℕ}
    (hm : (↑F : Set ℕ) ⊆ MissingPrimes) : weight F ≤ δ :=
  le_of_add_le_add_left ((weight_le_factor F).trans (missed_factor h hm))

theorem weakMullin_of_averaged {δ : ℝ} (h : Averaged δ) : WeakMullin :=
  weakMullin_of_weight_bound (fun _ hm => missed_weight h hm)

theorem mullin_of_averaged (h : ∀ δ : ℝ, 0 < δ → Averaged δ) : MullinConjecture := by
  intro q hq
  have hp := (isPrime_iff_natPrime _).mp hq
  by_contra! hmiss
  have hs : (↑({q} : Finset ℕ) : Set ℕ) ⊆ MissingPrimes := by
    simpa using (show q ∈ MissingPrimes from ⟨hp,hmiss⟩)
  have hq' : 0 < (q:ℝ) := by exact_mod_cast hp.pos
  have hu := missed_weight (h ((1/(q:ℝ))/2) (by positivity)) hs
  simp only [weight,sum_singleton] at hu
  linarith only [hu,show 0 < 1 / (q:ℝ) by positivity]

end WindowEnergy
