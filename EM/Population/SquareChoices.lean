import EM.Population.DistinctProducts

/-!
# Products of distinct earlier choices modulo the square of a selection

At all but a family of finite reciprocal sum, even the choices of the
same prescribed family in one size block and slot group realize every
unit modulo p² by products of distinct earlier choices. They can avoid
a prescribed set of indices. This is a statement about subproducts
of the actual history. The shortened history need not be greedy.
-/

open Finset Mullin EuclidClasses GapEndpoints PredecessorSieve
open WindowEscape (block group byPrime)
open scoped Classical

noncomputable section
namespace SquareChoices

variable {i j k p : ℕ} {S : Finset ℕ}

private theorem inj : Function.Injective q :=
  fun _ _ he => Nat.succ.inj (seq_injective _ _ he)

private theorem recover (r : ℕ → ℕ) (hinj : Function.Injective r)
    (hr : ∀ i ∈ S, (r i).Prime) (T : Finset ℕ) (ht : T ⊆ S) :
    (∏ i ∈ T, r i).primeFactors = T.image r := by
  have hh : ∀ x ∈ T.image r, Nat.Prime x := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact hr i (ht hi)
  have he := Nat.primeFactors_prod hh
  rwa [prod_image hinj.injOn] at he

private theorem mem_pairs {G : Type*} [CommGroup G] {f : ℕ → G} {x : G} :
    x ∈ DistinctProducts.pairs f S ↔ ∃ T ∈ S.powersetCard 2, (∏ i ∈ T, f i) = x :=
  mem_image

/-- Two distinct primes below 16p have product below 256p². Given the
residue, at most 256 choices of quotient determine the integer. -/
private theorem prime_pairs [Fact p.Prime] (r : ℕ → ℕ) (hinj : Function.Injective r)
    (hr : ∀ i ∈ S, (r i).Prime) (f : ℕ → (ZMod (p^2))ˣ)
    (hs : ∀ i ∈ S, r i < 16*p ∧ (f i : ZMod (p^2)) = r i) :
    S.card.choose 2 ≤ 256 * (DistinctProducts.pairs f S).card := by
  let v (T : Finset ℕ) := ∏ i ∈ T, r i
  have hp := (Fact.out : p.Prime).pos
  have he (T : Finset ℕ) (ht : T ⊆ S) :
      ((∏ i ∈ T, f i : (ZMod (p^2))ˣ) : ZMod (p^2)) = (v T : ZMod (p^2)) := by
    unfold v
    rw [Units.coe_prod,Nat.cast_prod]
    exact prod_congr rfl fun i hi => (hs i (ht hi)).2
  rw [← card_powersetCard,← card_range 256,← card_product]
  apply card_le_card_of_injOn (fun T => (v T / p^2,∏ i ∈ T, f i))
  · intro T ht
    refine mem_product.mpr ⟨mem_range.mpr ?_,mem_pairs.mpr ⟨T,ht,rfl⟩⟩
    obtain ⟨ht,hc⟩ := mem_powersetCard.mp ht
    apply (Nat.div_lt_iff_lt_mul (by positivity : 0 < p^2)).mpr
    calc
      v T ≤ (16*p-1)^T.card :=
        prod_le_pow_card _ _ _ (fun i hi => Nat.le_sub_one_of_lt (hs i (ht hi)).1)
      _ < (16*p)^2 := by rw [hc]; exact Nat.pow_lt_pow_left (by omega) (by decide)
      _ = 256*p^2 := by ring
  intro T ht U hu hv
  obtain ⟨ha,hb⟩ := Prod.mk.inj hv
  have hm : v T ≡ v U [MOD p^2] := by
    rw [← ZMod.natCast_eq_natCast_iff,← he T (mem_powersetCard.mp ht).1,
      ← he U (mem_powersetCard.mp hu).1,hb]
  have hv : v T = v U := by
    calc
      _ = v T % p^2 + p^2 * (v T / p^2) := (Nat.mod_add_div _ _).symm
      _ = v U := by rw [show v T % p^2 = v U % p^2 from hm,ha,Nat.mod_add_div]
  exact image_injective hinj ((recover r hinj hr T (mem_powersetCard.mp ht).1).symm.trans
    ((congrArg Nat.primeFactors hv).trans (recover r hinj hr U (mem_powersetCard.mp hu).1)))

theorem pair_count [Fact p.Prime] (f : ℕ → (ZMod (p^2))ˣ)
    (hs : ∀ i ∈ S, q i < 16*p ∧ (f i : ZMod (p^2)) = q i) :
    S.card.choose 2 ≤ 256 * (DistinctProducts.pairs f S).card :=
  prime_pairs q inj (fun _ _ => seq_nat_prime _) f hs

private theorem order [Fact p.Prime] :
    Fintype.card (ZMod (p^2))ˣ = p*(p-1) := by
  rw [ZMod.card_units_eq_totient,Nat.totient_prime_pow_succ (Fact.out : p.Prime) 1,pow_one]

/-- A proper subgroup too large to have order dividing p-1 forces
all generators into a proper power kernel modulo p. -/
private theorem generates_of_residues [Fact p.Prime] (r : ℕ → ℕ) (f : ℕ → (ZMod (p^2))ˣ)
    (hs : ∀ i ∈ S, (f i : ZMod (p^2)) = r i)
    (hc : p-1 < (DistinctProducts.pairs f S).card)
    (he : ∀ d : ℕ, 0 < d → d < p-1 → ∃ i ∈ S, (r i : ZMod p)^d ≠ 1) :
    DistinctProducts.generates f S := by
  intro H hh
  let m := Fintype.card H
  have hp := (Fact.out : p.Prime)
  have hl : p-1 < m := by
    apply hc.trans_le
    have hm (x : ↥(DistinctProducts.pairs f S)) : x.val ∈ H := by
      obtain ⟨T,ht,he⟩ := mem_pairs.mp x.property
      rw [← he]
      exact H.prod_mem fun i hi => hh i ((mem_powersetCard.mp ht).1 hi)
    rw [← Fintype.card_coe]
    exact Fintype.card_le_of_injective (fun x => (⟨x.val,hm x⟩ : H))
      (fun _ _ h => Subtype.ext (congrArg (fun y : H => y.val) h))
  have hd : p-1 ∣ m := by
    by_contra hn
    have hu : 0 < m % (p-1) := Nat.pos_of_ne_zero (fun h => hn (Nat.dvd_of_mod_eq_zero h))
    obtain ⟨i,hi,hi'⟩ := he _ hu (Nat.mod_lt _ (Nat.sub_pos_of_lt hp.one_lt))
    have ht : f i ^ m = 1 := by
      have hw : (⟨f i,hh i hi⟩ : H)^m = 1 := pow_card_eq_one
      exact congrArg (fun u : H => u.val) hw
    have ht' : (r i : ZMod (p^2)) ^ m = 1 := by
      rw [← hs i hi,← Units.val_pow_eq_pow_val,ht,Units.val_one]
    have hq : (r i : ZMod p)^m = 1 := by
      rw [← Nat.cast_pow,← Nat.cast_one, ZMod.natCast_eq_natCast_iff]
      rw [← Nat.cast_pow,← Nat.cast_one, ZMod.natCast_eq_natCast_iff] at ht'
      exact ht'.of_dvd (dvd_pow_self p (by decide : 2 ≠ 0))
    have hx : (r i : ZMod p) ≠ 0 := by
      intro hz
      rw [hz,zero_pow (by omega : m ≠ 0)] at hq
      exact zero_ne_one hq
    exact hi' ((pow_eq_pow_of_modEq (Nat.mod_modEq _ _) (ZMod.pow_card_sub_one_eq_one hx)).trans hq)
  have hv : m ∣ p*(p-1) := by
    rw [← order]
    simpa [m,Nat.card_eq_fintype_card] using H.card_subgroup_dvd_card
  have hm : m = p*(p-1) := by
    obtain ⟨a,ha⟩ := hd
    rw [ha,mul_comm (p-1)] at hv
    have hx := Nat.dvd_of_mul_dvd_mul_right (Nat.sub_pos_of_lt hp.one_lt) hv
    have he := (hp.eq_one_or_self_of_dvd _ hx).resolve_left (by
      intro h
      rw [h,mul_one] at ha
      omega)
    rw [ha,he,mul_comm]
  by_contra hn
  have hu : m < Fintype.card (ZMod (p^2))ˣ := by
    apply Fintype.card_lt_of_injective_not_surjective (fun u : H => u.val) Subtype.val_injective
    intro he
    apply hn
    apply top_unique
    intro u _
    obtain ⟨v,rfl⟩ := he u
    exact v.property
  rw [order,hm] at hu
  exact lt_irrefl _ hu


theorem generates [Fact p.Prime] (f : ℕ → (ZMod (p^2))ˣ)
    (hs : ∀ i ∈ S, (f i : ZMod (p^2)) = q i)
    (hc : p-1 < (DistinctProducts.pairs f S).card)
    (he : ∀ d : ℕ, 0 < d → d < p-1 → ∃ i ∈ S, (q i : ZMod p)^d ≠ 1) :
    DistinctProducts.generates f S :=
  generates_of_residues q f hs hc he

private def scale (k : ℕ) := 1048576 * 4^k
private def bits (k : ℕ) := 8*(k+1)

/-- Maximum number of distinct factors used to realize any one target. -/
def budget (k : ℕ) := 2*(bits k * (10*scale k))

theorem budget_bound (hk : 40 ≤ k) : 128*budget k ≤ 8^k := by
  have he : 21474836480*(k+1) ≤ 2^k := by
    induction k, hk using Nat.le_induction with
    | base => decide
    | succ k _ ih =>
      rw [pow_succ]
      omega
  calc
    _ = 21474836480*(k+1)*4^k := by unfold budget bits scale; ring
    _ ≤ 2^k * 4^k := Nat.mul_le_mul_right _ he
    _ = _ := by rw [← mul_pow]; norm_num

theorem small (hk : 40 ≤ k) : 4*budget k ≤ 8^k := by
  have := budget_bound hk
  omega

private theorem plenty [Fact p.Prime] (r : ℕ → ℕ) (hinj : Function.Injective r)
    (hr : ∀ i ∈ S, (r i).Prime) (f : ℕ → (ZMod (p^2))ˣ)
    (hk : 40 ≤ k) (hp : p < 16^(k+1)) (hsize : 8^k < 2*S.card)
    (hs : ∀ i ∈ S, r i < 16*p ∧ (f i : ZMod (p^2)) = r i) :
    p-1 < (DistinctProducts.pairs f S).card ∧
    Fintype.card (ZMod (p^2))ˣ < scale k * (DistinctProducts.pairs f S).card := by
  let L := (DistinctProducts.pairs f S).card
  have hb : 64^k < 4096 * L := by
    have hc : S.card.choose 2 ≤ 256 * L := prime_pairs r hinj hr f hs
    have hh : S.card*(S.card-1) = 2*S.card.choose 2 := by
      have hh := Nat.descFactorial_eq_factorial_mul_choose S.card 2
      norm_num [Nat.descFactorial_succ,Nat.factorial] at hh
      rw [mul_comm]
      exact hh
    have h2 : 8^1 ≤ 8^k := Nat.pow_le_pow_right (by decide) (by omega)
    have h3 : 2 ≤ S.card := by norm_num at h2; omega
    calc
      _ = (8^k)^2 := by rw [← pow_mul,mul_comm k,pow_mul]; norm_num
      _ < (2*S.card)^2 := Nat.pow_lt_pow_left hsize (by decide)
      _ ≤ 8 * (S.card*(S.card-1)) := by
        have := Nat.mul_le_mul_left S.card (show S.card ≤ 2*(S.card-1) by omega)
        nlinarith
      _ ≤ _ := by rw [hh]; omega
  constructor
  · have hu : 4096 * 16^(k+1) ≤ 64^k := by
      have hh : 4^8 ≤ 4^k := Nat.pow_le_pow_right (by decide) (by omega)
      rw [show (64:ℕ) = 4*16 by decide,mul_pow,pow_succ]
      calc
        _ = 4^8 * 16^k := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ hh
    change p-1 < L
    omega
  rw [order]
  calc
    _ ≤ p^2 := by rw [sq]; exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    _ < (16^(k+1))^2 := Nat.pow_lt_pow_left hp (by decide)
    _ = 256 * 4^k * 64^k := by
      rw [pow_succ 16 k,mul_pow,← pow_mul,mul_comm k,pow_mul,mul_assoc 256,← mul_pow]
      ring
    _ ≤ 256 * 4^k * (4096 * L) := Nat.mul_le_mul_left _ hb.le
    _ = scale k * L := by unfold scale; ring


section
variable {A : Finset ℕ} (r : ℕ → ℕ)

private def unit (p j : ℕ) : (ZMod (p^2))ˣ :=
  if h : (r j).Coprime (p^2) then ZMod.unitOfCoprime _ h else 1

private theorem unit_val (h : (r j).Coprime p) : (unit r p j : ZMod (p^2)) = r j := by
  rw [unit,dite_eq_left (h.pow_right 2),ZMod.coe_unitOfCoprime]

/-- Every proper power kernel misses more than 8^k of these primes. -/
def escapes (p k : ℕ) (A : Finset ℕ) : Prop :=
  ∀ d : ℕ, 0 < d → d < p-1 → ∃ B ⊆ A, 8^k < B.card ∧
    ∀ j ∈ B, (r j : ZMod p)^d ≠ 1

private theorem remaining (hl : escapes r p k A) (hu : 2*S.card ≤ 8^k)
    {d : ℕ} (h1 : 0 < d) (h2 : d < p-1) :
    ∃ B ⊆ A \ S, 8^k < 2*B.card ∧ ∀ j ∈ B, (r j : ZMod p) ^ d ≠ 1 := by
  obtain ⟨B,hB,hc,ht⟩ := hl d h1 h2
  refine ⟨B \ S,sdiff_subset_sdiff hB Subset.rfl,?_,fun j hj => ht j (mem_sdiff.mp hj).1⟩
  have := card_sdiff_add_card_inter B S
  have hh : (B ∩ S).card ≤ S.card := card_le_card inter_subset_right
  omega

private theorem ready [Fact p.Prime] (hinj : Function.Injective r)
    (hr : ∀ j ∈ A, (r j).Prime ∧ r j < 16*p ∧ (r j).Coprime p)
    (hk : 40 ≤ k) (h2 : 2 < p) (hp : p < 16^(k+1)) (hl : escapes r p k A)
    (hu : 2*S.card ≤ 8^k) :
    DistinctProducts.ready (unit r p) (A \ S) (scale k) := by
  obtain ⟨B,hB,hc,_⟩ := remaining r hl hu (d := 1) (by decide) (by omega)
  have he (j) (hj : j ∈ A \ S) : r j < 16*p ∧ (unit r p j : ZMod (p^2)) = r j := by
    obtain ⟨_,hb,hc⟩ := hr j (mem_sdiff.mp hj).1
    exact ⟨hb,unit_val r hc⟩
  have hm := plenty r hinj (fun j hj => (hr j (mem_sdiff.mp hj).1).1) _ hk hp
    (hc.trans_le (Nat.mul_le_mul_left _ (card_le_card hB))) he
  refine ⟨generates_of_residues r _ (fun j hj => (he j hj).2) hm.1 ?_,hm.2⟩
  intro d hd hd'
  obtain ⟨T,hT,hc,ht⟩ := remaining r hl hu hd hd'
  obtain ⟨j,hj⟩ := card_pos.mp (by omega : 0 < T.card)
  exact ⟨j,hT hj,ht j hj⟩

/-- Subproducts of an arbitrary injective family of primes attain every unit
modulo p² after a prescribed deletion, provided enough primes escape each kernel. -/
theorem realize_primes (hinj : Function.Injective r)
    (hr : ∀ j ∈ A, (r j).Prime ∧ r j < 16*p ∧ (r j).Coprime p)
    (hp : p.Prime) (hk : 40 ≤ k) (hb : 16^k ≤ p) (hu : p < 16^(k+1))
    (hl : escapes r p k A) (hs : 4*S.card ≤ 8^k) :
    ∃ T ⊆ A \ S, T.card ≤ budget k ∧
      ∀ g : (ZMod (p ^ 2))ˣ, ∃ U ⊆ T, ((∏ j ∈ U, r j : ℕ) : ZMod (p ^ 2)) = g := by
  let : Fact p.Prime := ⟨hp⟩
  have h2 : 2 < p :=
    lt_of_lt_of_le (by decide : 2 < 16^1)
      ((Nat.pow_le_pow_right (by decide : 0 < 16) (by omega)).trans hb)
  have hb : Fintype.card (ZMod (p ^ 2))ˣ < 2^(bits k) := by
    rw [order]
    calc
      _ ≤ p^2 := by rw [sq]; exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      _ < (16^(k+1))^2 := Nat.pow_lt_pow_left hu (by decide)
      _ = _ := by rw [← pow_mul,mul_comm _ 2,pow_mul,bits,pow_mul]; norm_num
  have ht : 0 < scale k := by unfold scale; positivity
  obtain ⟨T,hT,hc,he⟩ := DistinctProducts.cover ht hb (f := unit r p) (S := A \ S)
    (by
      intro U hU
      have he : ((A \ S) \ U) = (A \ (S ∪ U)) := by ext; simp; tauto
      rw [he]
      apply ready r hinj hr hk h2 hu hl
      change U.card ≤ budget k at hU
      have := small hk
      have := card_union_le S U
      omega)
  refine ⟨T,hT,hc,fun g => ?_⟩
  obtain ⟨U,hu,hg⟩ := he g
  refine ⟨U,hu,?_⟩
  rw [← hg,Units.coe_prod,Nat.cast_prod]
  exact prod_congr rfl fun j hj => (unit_val r (hr j (mem_sdiff.mp (hT (hu hj))).1).2.2).symm

end

/-- Only use earlier stages of P in the same prime size block and
the same group of slots below its upper cutoff. -/
def earlier (P : ℕ → Prop) (i : ℕ) : Finset ℕ :=
  (range i).filter fun j =>
    P j ∧ block j = block i ∧ group (block i) j = group (block i) i

variable {P : ℕ → Prop}

theorem mem_earlier (h : j ∈ earlier P i) :
    j < i ∧ P j ∧ block j = block i ∧ group (block i) j = group (block i) i :=
  ⟨mem_range.mp (mem_filter.mp h).1,(mem_filter.mp h).2⟩

/-- After forbidding up to a quarter of the guaranteed number of earlier
choices, a small set of the remaining ones attains every unit by subset products. -/
theorem realize (hk : 40 ≤ block i) (hl : WindowEscape.localTest P i)
    (hs : 4*S.card ≤ 8^(block i)) :
    ∃ T ⊆ earlier P i \ S, T.card ≤ budget (block i) ∧
      ∀ g : (ZMod (q i ^ 2))ˣ, ∃ U ⊆ T, ((∏ j ∈ U, q j : ℕ) : ZMod (q i ^ 2)) = g := by
  have hb : 16^(block i) ≤ q i := Nat.pow_log_le_self _ (seq_nat_prime _).ne_zero
  apply realize_primes q inj _ (seq_nat_prime _) hk hb
    (Nat.lt_pow_succ_log_self (by decide : 1 < 16) _) _ hs
  · intro j hj
    obtain ⟨ht,_,hb',_⟩ := mem_earlier hj
    refine ⟨seq_nat_prime _,?_,(Nat.coprime_primes (seq_nat_prime _) (seq_nat_prime _)).mpr
      (inj.ne ht.ne)⟩
    have ht' : q j < 16^(block j+1) := Nat.lt_pow_succ_log_self (by decide : 1 < 16) _
    rw [hb',pow_succ'] at ht'
    exact ht'.trans_le (Nat.mul_le_mul_left _ hb)
  intro d hd hd'
  obtain ⟨B,hc,hB⟩ := hl d hd hd'
  refine ⟨B,?_,hc,fun j hj => (hB j hj).2.2.2⟩
  intro j hj
  obtain ⟨ht,⟨hp,hg⟩,hk,_⟩ := hB j hj
  exact mem_filter.mpr ⟨mem_range.mpr ht,hp,hk,hg⟩


open Filter hiding seq

/-- All indices below N can be protected in advance. -/
def good (P : ℕ → Prop) (N i : ℕ) :=
  N ≤ i ∧ 40 ≤ block i ∧ 4*N ≤ 8^(block i) ∧ WindowEscape.localTest P i

theorem thin (P : ℕ → Prop) (N : ℕ) :
    Summable (fun i => if P i ∧ ¬good P N i then (1:ℝ)/q i else 0) := by
  have ht : Tendsto q atTop atTop := by simpa [Nat.cofinite_eq_atTop] using inj.tendsto_cofinite
  apply (WindowEscape.local_exceptions P).congr_atTop
  filter_upwards [eventually_ge_atTop N,ht.eventually (eventually_ge_atTop (16^(40+4*N)))]
    with i hi hp
  have hl : 40+4*N ≤ block i := Nat.le_log_of_pow_le (by decide : 1 < 16) hp
  have hu : 4*N ≤ 8^(block i) :=
    (show 4*N ≤ block i by omega).trans (Nat.lt_pow_self (by decide : 1 < 8)).le
  simp [good,hi,hu,show 40 ≤ block i by omega,q]

/-- One set works for all units, without repeating a factor. -/
def full (p : ℕ) (T : Finset ℕ) :=
  ∀ g : (ZMod (p^2))ˣ, ∃ U ⊆ T, ((∏ j ∈ U, q j : ℕ) : ZMod (p^2)) = g

theorem basis {N : ℕ} (hg : good P N i) :
    ∃ T ⊆ Ico N i, T ⊆ earlier P i ∧ T.card ≤ budget (block i) ∧ full (q i) T := by
  obtain ⟨T,ht,hc,hf⟩ := realize hg.2.1 hg.2.2.2 (S := range N) (by rw [card_range]; exact hg.2.2.1)
  refine ⟨T,?_,ht.trans sdiff_subset,hc,hf⟩
  intro j hj
  obtain ⟨he,hn⟩ := mem_sdiff.mp (ht hj)
  exact mem_Ico.mpr ⟨le_of_not_gt (fun h => hn (mem_range.mpr h)),(mem_earlier he).1⟩

/-- Keep the whole prefix ending at N and then just the indicated stages. -/
def partialProd (N : ℕ) (U : Finset ℕ) := prod N * ∏ j ∈ U, q j

variable {N : ℕ} {T U : Finset ℕ}

theorem whole (hi : N ≤ i) : partialProd N (Ico N i) = prod i := by
  induction i, hi using Nat.le_induction with
  | base => simp [partialProd]
  | succ i hi ih =>
    rw [partialProd,prod_Ico_succ_top hi,← mul_assoc,← partialProd,ih,prod_succ]

theorem divides (hi : N ≤ i) (hs : S ⊆ Ico N i) : partialProd N S ∣ prod i := by
  rw [← whole hi,partialProd,partialProd,← prod_sdiff hs (f := q)]
  exact mul_dvd_mul_left _ (dvd_mul_left _ _)

theorem combine (N : ℕ) (h : Disjoint S T) :
    partialProd N (S ∪ T) = partialProd N S * ∏ j ∈ T, q j := by
  rw [partialProd,partialProd,prod_union h,mul_assoc]

private theorem coprime (h : N ≤ i) (hu : U ⊆ Ico N i) :
    (partialProd N U).Coprime (q i ^ 2) := by
  have he : ¬ q i ∣ prod i := fun hd => (seq_nat_prime (i+1)).not_dvd_one
    ((Nat.dvd_add_right hd).mp (QuadraticStep.seq_succ_dvd_euclid i))
  exact (((seq_nat_prime _).coprime_iff_not_dvd.mpr he).symm.pow_right 2).of_dvd_left
    (divides h hu)

/-- Prescribe the whole residue after making arbitrary retention
decisions outside the small set T. -/
theorem prescribe (hi : N ≤ i) (hf : full (q i) T)
    (hu : U ⊆ Ico N i) (hd : Disjoint U T) (x : ℕ) (hx : x.Coprime (q i ^ 2)) :
    ∃ V ⊆ T, partialProd N (U ∪ V) ≡ x [MOD q i ^ 2] := by
  let a := ZMod.unitOfCoprime _ (coprime hi hu)
  let b := ZMod.unitOfCoprime _ hx
  obtain ⟨V,hV,he⟩ := hf (a⁻¹*b)
  refine ⟨V,hV,?_⟩
  rw [combine _ (hd.mono_right hV),← ZMod.natCast_eq_natCast_iff,Nat.cast_mul,he]
  change (a : ZMod (q i ^ 2)) * ((a⁻¹*b : (ZMod (q i ^ 2))ˣ) : ZMod (q i ^ 2)) = b
  rw [← Units.val_mul,mul_inv_cancel_left]

/-- Choose any second digit of the Euclid number, with first digit zero. -/
theorem digit (hi : N ≤ i) (hf : full (q i) T)
    (hu : U ⊆ Ico N i) (hd : Disjoint U T) (a : ℕ) :
    ∃ V ⊆ T, partialProd N (U ∪ V) + 1 ≡ q i * a [MOD q i ^ 2] := by
  let p := q i
  have hp : p.Prime := seq_nat_prime _
  let x := p^2 + p*a - 1
  have he : x+1 = p^2+p*a := Nat.sub_add_cancel (by have := hp.one_lt; nlinarith)
  have hc : x.Coprime (p^2) := by
    refine (hp.coprime_iff_not_dvd.mpr ?_).symm.pow_right 2
    intro hh
    apply hp.not_dvd_one
    rw [← Nat.dvd_add_right hh,he,sq]
    exact dvd_add (dvd_mul_right _ _) (dvd_mul_right _ _)
  obtain ⟨V,hV,hm⟩ := prescribe hi hf hu hd x hc
  refine ⟨V,hV,(hm.add_right 1).trans ?_⟩
  rw [he]
  exact (Nat.modEq_zero_iff_dvd.mpr (dvd_refl (p^2))).add_right (p*a) |>.trans
    (by rw [zero_add])

/-- Change a digit by deleting only earlier members of the same family.
Every other multiplier and the entire prefix through N stay in place. -/
theorem delete (hg : good P N i) (a : ℕ) :
    ∃ D ⊆ earlier P i, D ⊆ Ico N i ∧ D.card ≤ budget (block i) ∧
      partialProd N (Ico N i \ D) + 1 ≡ q i * a [MOD q i ^ 2] := by
  obtain ⟨T,ht,he,hc,hf⟩ := basis hg
  have hd : Disjoint (Ico N i \ T) T :=
    disjoint_left.mpr fun _ hj => (mem_sdiff.mp hj).2
  obtain ⟨V,hV,hv⟩ := digit hg.1 hf sdiff_subset hd a
  refine ⟨T \ V,sdiff_subset.trans he,sdiff_subset.trans ht,
    (card_le_card sdiff_subset).trans hc,?_⟩
  have hh : Ico N i \ (T \ V) = (Ico N i \ T) ∪ V := sdiff_sdiff_eq_sdiff_union (hV.trans ht)
  rwa [hh]

def squared (i : ℕ) : Prop := q i ^ 2 ∣ prod i+1

def canSimplify (N i : ℕ) : Prop :=
  ∃ D ⊆ earlier squared i, D ⊆ Ico N i ∧ D.Nonempty ∧ D.card ≤ budget (block i) ∧
    q i ∣ partialProd N (Ico N i \ D) + 1 ∧ ¬q i ^ 2 ∣ partialProd N (Ico N i \ D) + 1

theorem simple_of_digit {x : ℕ} (he : x ≡ q i * 1 [MOD q i ^ 2]) :
    q i ∣ x ∧ ¬q i ^ 2 ∣ x := by
  rw [mul_one] at he
  refine ⟨Nat.modEq_zero_iff_dvd.mp ((he.of_dvd (dvd_pow_self _ (by decide : 2 ≠ 0))).trans
    (Nat.modEq_zero_iff_dvd.mpr (dvd_refl _))),fun hs => ?_⟩
  have hp : (q i).Prime := seq_nat_prime _
  have hh := Nat.modEq_zero_iff_dvd.mp (he.symm.trans (Nat.modEq_zero_iff_dvd.mpr hs))
  rw [sq] at hh
  exact hp.not_dvd_one ((Nat.mul_dvd_mul_iff_left hp.pos).mp (by rwa [mul_one]))

/-- Only a family of finite reciprocal sum resists every such deletion.
The hit at q i survives, but its multiplicity becomes one. -/
theorem resistant_sum (N : ℕ) :
    Summable (fun i => if squared i ∧ ¬canSimplify N i then (1:ℝ)/q i else 0) := by
  refine Summable.of_nonneg_of_le (fun _ => by split <;> positivity) (fun i => ?_) (thin squared N)
  by_cases h : squared i ∧ ¬canSimplify N i
  · have hn : ¬good squared N i := by
      intro hg
      obtain ⟨D,hd,hu,hc,he⟩ := delete hg 1
      obtain ⟨hh,hv⟩ := simple_of_digit he
      refine h.2 ⟨D,hd,hu,?_,hc,hh,hv⟩
      by_contra hn
      rw [not_nonempty_iff_eq_empty.mp hn,sdiff_empty,whole hg.1] at hv
      exact hv h.1
    rw [ite_eq_left h,ite_eq_left (And.intro h.1 hn)]
  rw [ite_eq_right h]
  split <;> positivity

end SquareChoices
