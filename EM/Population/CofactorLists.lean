import EM.Population.RepeatFactors

/-!
# Small lists of discarded cofactors up to r-th powers

In the block 16^k ≤ q < 16^(k+1), allow 2^k arbitrary integers d.
Selections q ≡ 1 mod r whose cofactor equals d times an r-th power
for some entry of the list have finite reciprocal sum over all blocks.
Even the projected values of the entries can be prescribed separately
at each earlier prime of the block. The exponent can vary by block.
-/

open Finset Mullin EuclidClasses GapEndpoints MutualWindows QuadraticStep PredecessorSieve
open WindowEscape (byPrime block)
open scoped Classical

noncomputable section
namespace CofactorLists

variable {i j r k m n X : ℕ}

private theorem inj : Function.Injective q :=
  fun _ _ he => Nat.succ.inj (seq_injective _ _ he)

private theorem inverse (r : ℕ) (h : i < j) :
    project r i (q j) * project r i (cofactor j) = 1 := by
  rw [project,project,← mul_pow,← Nat.cast_mul,seq_mul_cofactor,Nat.cast_add,
    (ZMod.natCast_eq_zero_iff _ _).mpr (seq_dvd_prod _ _ h),zero_add,Nat.cast_one,one_pow]

/-- Every later column has the same cofactor projection down each
earlier row. The row value is arbitrary and can be different in every row. -/
theorem rectangle (hr : 1 < r) (A B : Finset ℕ) (z : ∀ i, ZMod (q i))
    (ha : ∀ i ∈ A, q i ≡ 1 [MOD r] ∧ q i < X)
    (hb : ∀ j ∈ B, q j < X) (hm : 4 ≤ B.card)
    (ht : ∀ i ∈ A, ∀ j ∈ B, i < j ∧ project r i (cofactor j) = z i) :
    A.card * B.card^3 ≤ 48 * X^3 := by
  rw [← card_image_of_injective A inj,← card_image_of_injective B inj]
  refine MultiplierPowers.cosets (fun p => (p-1)/r) ?_ ?_ ?_ (by rwa [card_image_of_injective _ inj])
  · intro p hp
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
    have hu := (seq_nat_prime (i+1)).one_lt
    have hd := (Nat.modEq_iff_dvd' hu.le).mp (ha i hi).1.symm
    have hn : 0 < q i - 1 := Nat.sub_pos_of_lt hu
    exact ⟨seq_nat_prime _,⟨Nat.div_pos (Nat.le_of_dvd hn hd) (by omega),
      Nat.div_lt_self hn hr⟩,(ha i hi).2⟩
  · intro p hp
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hp
    exact ⟨seq_nat_prime _,hb j hj⟩
  intro p hp
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
  let : Fact (q i).Prime := ⟨seq_nat_prime _⟩
  have he (j : ℕ) (hj : j ∈ B) : project r i (q j) * z i = 1 := by
    rw [← (ht i hi j hj).2,inverse r (ht i hi j hj).1]
  obtain ⟨t,ht⟩ := card_pos.mp (by omega : 0 < B.card)
  refine ⟨project r i (q t),left_ne_zero_of_mul_eq_one (he t ht),?_⟩
  intro p hp
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hp
  exact mul_right_cancel₀ (right_ne_zero_of_mul_eq_one (he t ht)) ((he j hj).trans (he t ht).symm)

/-- Split a finite set at a prescribed chronological position. -/
private theorem divide (S : Finset ℕ) (hs : m ≤ S.card) :
    ∃ A ⊆ S, ∃ B ⊆ S, A.card = m ∧ B.card = S.card - m ∧ ∀ i ∈ A, ∀ j ∈ B, i < j := by
  let e := S.orderEmbOfFin rfl
  let u : Fin m → Fin S.card := fun i => ⟨i.val,by omega⟩
  let v : Fin (S.card-m) → Fin S.card := fun i => ⟨m+i.val,by omega⟩
  have hu : Function.Injective u := fun _ _ h => Fin.ext (congrArg (Fin.val (n := S.card)) h)
  have hv : Function.Injective v := fun _ _ h =>
    Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))
  refine ⟨univ.image (e ∘ u),?_,univ.image (e ∘ v),?_,?_,?_,?_⟩
  · intro i hi
    obtain ⟨i,_,rfl⟩ := mem_image.mp hi
    exact S.orderEmbOfFin_mem rfl _
  · intro i hi
    obtain ⟨i,_,rfl⟩ := mem_image.mp hi
    exact S.orderEmbOfFin_mem rfl _
  · rw [card_image_of_injective _ (e.injective.comp hu)]; simp
  · rw [card_image_of_injective _ (e.injective.comp hv)]; simp
  intro i hi j hj
  obtain ⟨i,_,rfl⟩ := mem_image.mp hi
  obtain ⟨j,_,rfl⟩ := mem_image.mp hj
  exact e.strictMono (show u i < v j from show i.val < m+j.val by omega)

abbrev Profile := ∀ i, ZMod (q i)

/-- The profile need only match at earlier primes of this block. -/
def matchesAt (r k : ℕ) (z : Profile) (j : ℕ) : Prop :=
  ∀ i < j, block i = k → q i ≡ 1 [MOD r] → project r i (cofactor j) = z i

def covered (r k : ℕ) (D : Finset Profile) (j : ℕ) : Prop :=
  q j ≡ 1 [MOD r] ∧ ∃ z ∈ D, matchesAt r k z j

/-- Trade the number of early rows m against a list of any size.
All indices may be arbitrarily late relative to the prime cutoff X. -/
theorem list_bound (hr : 1 < r) (S : Finset ℕ) (D : Finset Profile)
    (hs : ∀ i ∈ S, covered r k D i ∧ block i = k ∧ q i < X)
    (hn : 4 ≤ n) (h : 48 * X^3 < m * n^3) :
    S.card ≤ m + D.card*n := by
  by_contra! hsize
  obtain ⟨A,hA,B,hB,ha,hb,hab⟩ := divide S (show m ≤ S.card by omega)
  have he (j : ℕ) (hj : j ∈ B) : ∃ z ∈ D, matchesAt r k z j := (hs j (hB hj)).1.2
  choose! f hf ht using he
  obtain ⟨z,_,hc⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to hf
    (show D.card * n < B.card by omega)
  let C := B.filter fun j => f j = z
  have hx := rectangle (X := X) hr A C z
    (fun i hi => ⟨(hs i (hA hi)).1.1,(hs i (hA hi)).2.2⟩)
    (fun j hj => (hs j (hB (mem_filter.mp hj).1)).2.2) (hn.trans hc.le) (by
      intro i hi j hj
      obtain ⟨hj,hz⟩ := mem_filter.mp hj
      have hh := hab i hi j hj
      refine ⟨hh,?_⟩
      rw [← hz]
      exact ht j hj i hh (hs i (hA hi)).2.1 (hs i (hA hi)).1.1)
  rw [ha] at hx
  exact h.not_ge ((Nat.mul_le_mul_left m (Nat.pow_le_pow_left hc.le 3)).trans hx)

/-- With up to 2^k profiles, the total number covered is at most 65 * 14^k. -/
theorem count (hr : 1 < r) (S : Finset ℕ) (D : Finset Profile) (hd : D.card ≤ 2^k)
    (hs : ∀ i ∈ S, covered r k D i ∧ block i = k) : S.card ≤ 65 * 14^k := by
  have hk : 0 < 7^k := by positivity
  have hh : 48 * (16^(k+1))^3 < 12^k * (64 * 7^k)^3 := by
    rw [pow_succ 16 k,mul_pow,mul_pow,← pow_mul,← pow_mul,Nat.mul_comm k 3,pow_mul 16 3 k,pow_mul 7 3 k]
    have hx : 0 < 4096^k := by positivity
    have hu := Nat.pow_le_pow_left (by decide : 4096 ≤ 4116) k
    rw [mul_left_comm (12^k),← mul_pow]
    norm_num
    omega
  have he := list_bound hr S D (k := k) (fun i hi => by
    obtain ⟨ht,hk⟩ := hs i hi
    refine ⟨ht,hk,?_⟩
    rw [← hk]
    exact Nat.lt_pow_succ_log_self (by decide : 1 < 16) _) (by omega : 4 ≤ 64*7^k) hh
  refine he.trans ?_
  calc
    _ ≤ 14^k + 2^k * (64 * 7^k) :=
      Nat.add_le_add (Nat.pow_le_pow_left (by decide : 12 ≤ 14) k) (Nat.mul_le_mul_right _ hd)
    _ = _ := by rw [mul_left_comm (2^k),← mul_pow]; norm_num; ring

/-- Lists may depend on the entire orbit. The exponent is fixed only
within each size block. -/
theorem summable (R : ℕ → ℕ) (hr : ∀ k, 1 < R k)
    (D : ℕ → Finset Profile) (hd : ∀ k, (D k).card ≤ 2^k) :
    Summable (fun i => if covered (R (block i)) (block i) (D (block i)) i
      then (1:ℝ)/q i else 0) := by
  let P (i : ℕ) := covered (R (block i)) (block i) (D (block i)) i
  let f (k : ℕ) := 65 * (14/16:ℝ)^k
  have hf : Summable f :=
    (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 14/16) (by norm_num)).mul_left 65
  apply summable_of_sum_le (c := ∑' k, f k)
  · intro i
    simp only [Pi.zero_apply]
    split <;> positivity
  intro S
  rw [← sum_filter]
  let T := S.filter P
  have hm (i : ℕ) (hi : i ∈ T) : block i ∈ T.image block := mem_image_of_mem _ hi
  rw [← sum_fiberwise_of_maps_to hm]
  refine (sum_le_sum ?_).trans (hf.sum_le_tsum (T.image block) (fun _ _ => by unfold f; positivity))
  intro k _
  let U := T.filter fun i => block i = k
  have hu : U.card ≤ 65 * 14^k := by
    apply count (hr k) U _ (hd k)
    intro i hi
    obtain ⟨hi,hk⟩ := mem_filter.mp hi
    exact ⟨by rw [← hk]; exact (mem_filter.mp hi).2,hk⟩
  calc
    _ ≤ ∑ _i ∈ U, (1:ℝ)/16^k := by
      apply sum_le_sum
      intro i hi
      have hl := Nat.pow_log_le_self 16 (seq_nat_prime (i+1)).ne_zero
      rw [← (mem_filter.mp hi).2]
      gcongr
      exact_mod_cast hl
    _ = U.card * ((1:ℝ)/16^k) := by simp
    _ ≤ (65 * (14:ℝ)^k) * (1/16^k) := by gcongr; exact_mod_cast hu
    _ = f k := by unfold f; rw [div_pow]; ring

/-- Allow arbitrary multiplicity of the least factor, provided it
is nonzero modulo r. Taking a = 1 includes all cofactors d*x^r. -/
def listed (r : ℕ) (D : ℕ → Finset ℕ) (j : ℕ) : Prop :=
  ∃ d ∈ D (block j), ∃ a x : ℕ, ¬r ∣ a ∧ prod j + 1 = q j ^ a * d * x^r

theorem of_cofactor {D : ℕ → Finset ℕ} (hr : 1 < r) {d x : ℕ}
    (hd : d ∈ D (block j)) (he : cofactor j = d * x^r) : listed r D j := by
  refine ⟨d,hd,1,x,fun h => hr.not_ge (Nat.le_of_dvd Nat.one_pos h),?_⟩
  rw [pow_one,mul_assoc,← he,seq_mul_cofactor]

/-- At every earlier prime in the progression the cofactor projection
is the v-th power of the projection of d, where av = 1 modulo r. -/
theorem matching {d x a v : ℕ} (hr : 1 < r) (h : i < j) (hi : q i ≡ 1 [MOD r])
    (he : prod j + 1 = q j ^ a * d * x^r) (hv : a*v ≡ 1 [MOD r]) :
    project r i (cofactor j) = (project r i d)^v := by
  let : Fact (q i).Prime := ⟨seq_nat_prime _⟩
  have hd := (Nat.modEq_iff_dvd' (seq_nat_prime (i+1)).one_lt.le).mp hi.symm
  have hh : (q j : ZMod (q i)) ^ a * d * (x : ZMod (q i))^r = 1 := by
    rw [← Nat.cast_pow,← Nat.cast_pow,← Nat.cast_mul,← Nat.cast_mul,← he,Nat.cast_add,
      (ZMod.natCast_eq_zero_iff _ _).mpr (seq_dvd_prod _ _ h),zero_add,Nat.cast_one]
  have hx : (x : ZMod (q i)) ≠ 0 := by
    intro hz
    rw [hz,zero_pow (by omega : r ≠ 0),mul_zero] at hh
    exact zero_ne_one hh
  have hu : (project r i (q j))^a * project r i d = 1 := by
    have hu := congrArg (fun z : ZMod (q i) => z ^ ((q i-1)/r)) hh
    rw [mul_pow,mul_pow,← pow_mul (x : ZMod (q i)),Nat.mul_div_cancel' hd,
      ZMod.pow_card_sub_one_eq_one hx,mul_one,one_pow,pow_right_comm] at hu
    exact hu
  have hq : project r i (q j) ^ r = 1 := by
    have hn : (q j : ZMod (q i)) ≠ 0 := by
      intro hz
      have ha : a ≠ 0 := by
        intro he
        rw [he,zero_mul,Nat.ModEq,Nat.zero_mod,Nat.mod_eq_of_lt hr] at hv
        contradiction
      rw [hz,zero_pow ha,zero_mul,zero_mul] at hh
      exact zero_ne_one hh
    rw [project,← pow_mul,Nat.div_mul_cancel hd,ZMod.pow_card_sub_one_eq_one hn]
  have hh' := congrArg (fun z : ZMod (q i) => z^v) hu
  rw [mul_pow,← pow_mul,pow_eq_pow_of_modEq hv hq,pow_one,one_pow] at hh'
  have hc := inverse r h
  exact mul_left_cancel₀ (left_ne_zero_of_mul_eq_one hc) (hc.trans hh'.symm)

private theorem inv_exp (hr : r.Prime) {a : ℕ} (ha : ¬r ∣ a) :
    ∃ v ∈ range r, a*v ≡ 1 [MOD r] := by
  let : Fact r.Prime := ⟨hr⟩
  have hu := (ZMod.natCast_eq_zero_iff a r).not.mpr ha
  refine ⟨(a : ZMod r)⁻¹.val,mem_range.mpr (ZMod.val_lt _),?_⟩
  rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_mul,ZMod.natCast_zmod_val,Nat.cast_one,
    mul_inv_cancel₀ hu]

/-- Even after ignoring r-th powers and allowing an arbitrary
invertible multiplicity of q, the lists cover finite reciprocal weight. -/
theorem listed_sum (hr : r.Prime) (D : ℕ → Finset ℕ) (hd : ∀ k, (D k).card ≤ 2^k) :
    Summable (fun j => if q j ≡ 1 [MOD r] ∧ listed r D j then (1:ℝ)/q j else 0) := by
  let profile (v d : ℕ) : Profile := fun i => project r i d ^ v
  let P (v j : ℕ) := covered r (block j) ((D (block j)).image (profile v)) j
  let f (v j : ℕ) := if P v j then (1:ℝ)/q j else 0
  have hs (v : ℕ) : Summable (f v) :=
    summable (fun _ => r) (fun _ => hr.one_lt) (fun k => (D k).image (profile v))
      (fun k => card_image_le.trans (hd k))
  have hn (j v : ℕ) (_ : v ∈ range r) : 0 ≤ f v j := by unfold f; split <;> positivity
  refine Summable.of_nonneg_of_le (fun _ => by split <;> positivity) (fun j => ?_)
    (summable_sum (f := f) (s := range r) (fun v _ => hs v))
  split
  · next h =>
      obtain ⟨hj,d,hd,a,x,ha,he⟩ := h
      obtain ⟨v,hv,he'⟩ := inv_exp hr ha
      have hh : P v j := ⟨hj,profile v d,mem_image_of_mem _ hd,
        fun i hi _ hp => matching hr.one_lt hi hp he he'⟩
      exact le_trans (le_of_eq (ite_eq_left hh).symm) (single_le_sum (hn j) hv)
  exact sum_nonneg (hn j)

open Filter hiding seq
open RepeatFactors (counted)

/-- Choose b before any lists are specified. The full first-layer
lower bound persists after rejecting every listed representation. -/
theorem concentration (hw : WeakMullin) (hn : ¬MullinConjecture) :
    ∃ r : ℕ, r ∈ MissingPrimes ∧ (∀ᶠ i in atTop, HeadDynamics.head i = r) ∧
      ∃ b ∈ Ico 2 r, ∀ D : ℕ → Finset ℕ, (∀ k, (D k).card ≤ 2^k) →
        ∀ c : ℝ, c < 1 / ((r:ℝ)*(r-2)) →
          ∃ᶠ x in atTop, c < mass (byPrime (fun i => counted b r i ∧ ¬listed r D i)) x := by
  obtain ⟨r,hr,hh,b,hb,hc⟩ := RepeatFactors.concentration hw hn
  refine ⟨r,hr,hh,b,hb,fun D hd c hlt => ?_⟩
  let P (i : ℕ) := q i ≡ 1 [MOD r] ∧ listed r D i
  have hs := WindowEscape.transfer P ((listed_sum hr.1 D hd).congr (by intro i; simp [P,q]))
  have he := GapDispersion.mass_remove (A := byPrime (counted b r)) (B := byPrime P)
    (C := byPrime (fun i => counted b r i ∧ ¬listed r D i)) (by
      rintro p ⟨i,rfl,hi⟩ hn
      exact ⟨i,rfl,hi,fun hl => hn ⟨i,rfl,(failure_of_repeat hr.1 hi.1).1,hl⟩⟩)
  obtain ⟨d,hcd,hd⟩ := exists_between hlt
  have hz := (zero_of_summable hs).eventually_lt_const (sub_pos.mpr hcd)
  refine ((hc d hd).and_eventually (he.and hz)).mono ?_
  rintro x ⟨hx,h1,h2⟩
  linarith

/-- All products of the primes in T with exponents reduced modulo r. -/
def products (r : ℕ) (T : Finset ℕ) : Finset ℕ :=
  univ.image fun f : ↥T → Fin r => ∏ s : ↥T, s.val ^ (f s).val

theorem product_count (r : ℕ) (T : Finset ℕ) : (products r T).card ≤ r^T.card := by
  apply card_image_le.trans
  rw [card_univ,Fintype.card_fun,Fintype.card_coe,Fintype.card_fin]

/-- At a stage where the selected prime has multiplicity nonzero
modulo r, the larger factors must escape any prescribed small set
unless the stage is covered by the corresponding product list. -/
theorem outside (hr : r.Prime) (T : ℕ → Finset ℕ)
    (hu : ¬listed r (fun k => products r (T k)) j)
    (ha : ¬r ∣ (prod j + 1).factorization (q j)) :
    ∃ s, RepeatFactors.passed r j s ∧ s ∉ T (block j) := by
  let E := prod j + 1
  let S := E.primeFactors.erase (q j)
  let U := T (block j)
  let f (s : ℕ) := if s ∈ S then E.factorization s % r else 0
  by_contra hn
  have he : ∏ s ∈ S, s ^ (E.factorization s % r) = ∏ s ∈ U, s ^ f s := by
    calc
      _ = ∏ s ∈ S ∩ U, s ^ (E.factorization s % r) := by
        symm
        apply prod_subset inter_subset_left
        intro s hs ht
        obtain ⟨hp,hq,hd⟩ := RepeatFactors.next_prime hs
        have hv : r ∣ E.factorization s := by_contra fun h =>
          hn ⟨s,⟨hp,hq,hd,h⟩,fun hh => ht (mem_inter.mpr ⟨hs,hh⟩)⟩
        rw [Nat.mod_eq_zero_of_dvd hv,pow_zero]
      _ = ∏ s ∈ S ∩ U, s ^ f s := prod_congr rfl fun s hs => by
        unfold f
        rw [ite_eq_left (mem_inter.mp hs).1]
      _ = _ := by
        apply prod_subset inter_subset_right
        intro s hs ht
        unfold f
        rw [ite_eq_right (fun h => ht (mem_inter.mpr ⟨h,hs⟩)),pow_zero]
  have hf (s : ℕ) : f s < r := by
    unfold f
    split
    · exact Nat.mod_lt _ hr.pos
    exact hr.pos
  have hm : (∏ s ∈ U, s ^ f s) ∈ products r U := by
    refine mem_image.mpr ⟨fun s => ⟨f s.val,hf _⟩,mem_univ _,?_⟩
    exact Finset.prod_attach U (fun s => s ^ f s)
  apply hu
  refine ⟨_,hm,E.factorization (q j),∏ s ∈ S, s ^ (E.factorization s/r),ha,?_⟩
  rw [← he,mul_assoc,← Finset.prod_pow,← prod_mul_distrib]
  refine (Nat.prod_primeFactors_pow_factorization (show E ≠ 0 from Nat.succ_ne_zero _)).trans ?_
  rw [← mul_prod_erase _ _ (RepeatFactors.member j)]
  congr 1
  exact prod_congr rfl fun s _ => by rw [← pow_mul,← pow_add,Nat.mod_add_div' _ _]

/-- The selected multiplicity is divisible by r, or a larger factor
escapes the prescribed list, except for finite reciprocal weight. -/
theorem outside_sum (hr : r.Prime) (T : ℕ → Finset ℕ) (ht : ∀ k, r^(T k).card ≤ 2^k) :
    Summable (fun j => if q j ≡ 1 [MOD r] ∧ ¬r ∣ (prod j+1).factorization (q j) ∧
        ¬(∃ s, RepeatFactors.passed r j s ∧ s ∉ T (block j)) then (1:ℝ)/q j else 0) := by
  have hs := listed_sum hr (fun k => products r (T k))
    (fun k => (product_count _ _).trans (ht k))
  refine Summable.of_nonneg_of_le (fun _ => by split <;> positivity) (fun j => ?_) hs
  split
  · next h =>
      have he : listed r (fun k => products r (T k)) j := by_contra fun hu =>
        h.2.2 (outside hr T hu h.2.1)
      rw [ite_eq_left (And.intro h.1 he)]
  split <;> positivity

end CofactorLists
