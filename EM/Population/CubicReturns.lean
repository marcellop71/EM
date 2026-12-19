import EM.Population.TowerHits
import EM.Population.HeadDynamics

/-!
# Cubic characters and returning divisors on the tower

The PF1 input here applies to composite norms. The primes whose
multiplicities survive modulo three must jointly detect 3 times every
product of the old primes other than 3. A minimal set doing this is
connected by shared nontrivial characters of old prime divisors.
-/

open Finset Mullin SylvesterTower CubicDescent HeadDynamics

namespace CubicReturns

open scoped Classical

/-- Rational form of the composite norm calculation in PF1Cubic.witness. -/
def Input : Prop :=
  ∀ m d j : ℕ, 3 ∣ m → ¬9 ∣ m → d ∣ m^j → ¬3 ∣ d →
    ∃ q : ℕ, q.Prime ∧ q ∣ m^2+m+1 ∧ ¬3 ∣ (m^2+m+1).factorization q ∧
      3 ∣ q-1 ∧ ((↑(3*d) : ZMod q)^((q-1)/3)) ≠ 1

/-- Earlier primes may be repeated in a test. -/
def Allowed (a d : ℕ) : Prop := ¬3 ∣ d ∧ ∃ j : ℕ, d ∣ a^j

theorem allowed_one (a : ℕ) : Allowed a 1 :=
  ⟨Nat.prime_three.not_dvd_one,0,one_dvd _⟩

theorem Allowed.mul {a d e : ℕ} (hd : Allowed a d) (he : Allowed a e) :
    Allowed a (d*e) := by
  obtain ⟨hd3,j,hj⟩ := hd
  obtain ⟨he3,k,hk⟩ := he
  exact ⟨fun h => (Nat.prime_three.dvd_mul.mp h).elim hd3 he3,
    j+k,by rw [pow_add]; exact mul_dvd_mul hj hk⟩

theorem Allowed.down {a d e : ℕ} (hd : Allowed a d) (he : e ∣ d) : Allowed a e := by
  obtain ⟨h,j,hj⟩ := hd
  exact ⟨fun ht => h (ht.trans he),j,he.trans hj⟩

/-- Primes of the terminal value with multiplicity nonzero modulo three. -/
def support (T : ℕ) : Finset ℕ :=
  T.primeFactors.filter fun q => ¬3 ∣ T.factorization q ∧ 3 ∣ q-1

theorem spec {T q : ℕ} (h : q ∈ support T) :
    q.Prime ∧ q ∣ T ∧ ¬3 ∣ T.factorization q ∧ 3 ∣ q-1 := by
  obtain ⟨ht,hq⟩ := mem_filter.mp h
  obtain ⟨hp,hd,-⟩ := Nat.mem_primeFactors.mp ht
  exact ⟨hp,hd,hq⟩

def Detects (a : ℕ) (S : Finset ℕ) : Prop :=
  ∀ d : ℕ, Allowed a d → ∃ q ∈ S, chi (↑(3*d) : ZMod q) ≠ 1

theorem detects (hc : Input) {a k : ℕ} (ha : SingleThree a) (hk : 0 < k) :
    Detects a (support (tower (a+1) k)) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  let m := acc a j
  have he : tower (a+1) (j+1) = m^2+m+1 := by unfold m; rw [tower_eq,acc]; ring
  rw [he]
  rintro d ⟨hd,b,hb⟩
  have ham : a ∣ m := acc_dvd a (Nat.zero_le j)
  obtain ⟨q,hq,hdiv,hm,h3,ht⟩ := hc m d b (ha.acc j).1 (ha.acc j).2
    (hb.trans (pow_dvd_pow_of_dvd ham _)) hd
  exact ⟨q,mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hq,hdiv,by omega⟩,hm,h3⟩,ht⟩

theorem Detects.nonempty {a : ℕ} {S : Finset ℕ} (h : Detects a S) : S.Nonempty := by
  obtain ⟨q,hq,-⟩ := h 1 (allowed_one a)
  exact ⟨q,hq⟩

/-- For every divisor with a single 3, at least one of the detecting
primes sees a noncube. In particular it cannot divide the divisor plus 1. -/
theorem Detects.escape {a b T : ℕ} {S : Finset ℕ} (h : Detects a S) (hs : S ⊆ support T)
    (hb : SingleThree b) (hd : b ∣ a) :
    ∃ q ∈ S, chi (b:ZMod q) ≠ 1 ∧ ¬q ∣ b+1 := by
  obtain ⟨⟨d,rfl⟩,h9⟩ := hb
  obtain ⟨q,hq,hn⟩ := h d ⟨by omega,1,by rw [pow_one]; exact (dvd_mul_left _ _).trans hd⟩
  refine ⟨q,hq,hn,?_⟩
  intro hv
  obtain ⟨hp,-,-,h3⟩ := spec (hs hq)
  have he : Even ((q-1)/3) := by
    have := hp.two_le
    obtain ⟨b,hb⟩ := hp.odd_of_ne_two (by omega)
    exact ⟨(q-1)/6,by omega⟩
  rw [← ZMod.natCast_eq_zero_iff,Nat.cast_add,Nat.cast_one,← eq_neg_iff_add_eq_zero] at hv
  exact hn (by rw [chi,hv,he.neg_pow,one_pow])

/-- An old source cannot supply the entire support, even with arbitrary
powers of other primes whose exponents vanish modulo three. -/
theorem outside_source (hc : Input) {n k i : ℕ} (hi : 1 ≤ i) (hin : i ≤ n) (hk : 0 < k) :
    ∃ q ∈ support (tower (prod n+1) k), chi (prod i:ZMod q) ≠ 1 ∧ ¬q ∣ prod i+1 :=
  (detects hc (single_prod (hi.trans hin)) hk).escape (Subset.refl _) (single_prod hi)
    (prod_dvd_prod_of_le hin)

/-- The second prime is outside the entire source, even if several
distinct factors of that source return at the same level. -/
theorem return_pair (hc : Input) {n k i r : ℕ} (hi : 1 ≤ i) (hin : i ≤ n) (hk : 0 < k)
    (hr : r.Prime) (hold : r ∣ prod i+1) (hh : r ∣ tower (prod n+1) k) :
    (tower (prod n+1) k).primeFactors.Nontrivial := by
  obtain ⟨q,hq,-,hnew⟩ := outside_source hc hi hin hk
  exact ⟨r,Nat.mem_primeFactors.mpr ⟨hr,hh,by rw [tower_eq]; omega⟩,q,
    (mem_filter.mp hq).1,fun he => hnew (he ▸ hold)⟩

/-- Across a cut, an earlier prime other than 3 has nontrivial
character on both sides. -/
def Linked (a : ℕ) (U V : Finset ℕ) : Prop :=
  ∃ p : ℕ, p.Prime ∧ p ∣ a ∧ p ≠ 3 ∧
    (∃ q ∈ U, chi (p:ZMod q) ≠ 1) ∧ (∃ r ∈ V, chi (p:ZMod r) ≠ 1)

theorem Linked.symm {a : ℕ} {U V : Finset ℕ} (h : Linked a U V) : Linked a V U := by
  obtain ⟨p,hp,hd,h3,hu,hv⟩ := h
  exact ⟨p,hp,hd,h3,hv,hu⟩

private theorem chi_mul (q a b : ℕ) :
    chi (↑(a*b):ZMod q) = chi (a:ZMod q) * chi (b:ZMod q) := by
  rw [Nat.cast_mul,chi,chi,chi,mul_pow]

/-- Without an edge across the cut we can keep exactly the characters
on one side by deleting prime factors of a test. -/
private theorem project {a : ℕ} {U V : Finset ℕ} (h : ¬ Linked a U V) (d : ℕ)
    (hd : Allowed a d) :
    ∃ e : ℕ, Allowed a e ∧ (∀ q ∈ U, chi (e:ZMod q) = chi (d:ZMod q)) ∧
      ∀ r ∈ V, chi (e:ZMod r) = 1 := by
  induction d using Nat.recOnMul with
  | zero => exact (hd.1 (dvd_zero _)).elim
  | one => exact ⟨1,hd,fun _ _ => rfl,fun _ _ => by rw [Nat.cast_one,chi,one_pow]⟩
  | prime p hp =>
    by_cases hu : ∃ q ∈ U, chi (p:ZMod q) ≠ 1
    · obtain ⟨h3,j,hj⟩ := hd
      refine ⟨p,⟨h3,j,hj⟩,fun _ _ => rfl,?_⟩
      intro r hr
      by_contra hn
      exact h ⟨p,hp,hp.dvd_of_dvd_pow hj,fun he => h3 (by rw [he]),hu,r,hr,hn⟩
    push Not at hu
    exact ⟨1,allowed_one a,fun q hq => by rw [hu q hq,Nat.cast_one,chi,one_pow],
      fun _ _ => by rw [Nat.cast_one,chi,one_pow]⟩
  | mul x y ihx ihy =>
    obtain ⟨b,hb,hbu,hbv⟩ := ihx (hd.down (dvd_mul_right _ _))
    obtain ⟨c,hc,hcu,hcv⟩ := ihy (hd.down (dvd_mul_left _ _))
    refine ⟨b*c,hb.mul hc,fun q hq => ?_,fun r hr => ?_⟩
    · rw [chi_mul,chi_mul,hbu q hq,hcu q hq]
    rw [chi_mul,hbv r hr,hcv r hr,one_mul]

theorem cut {a : ℕ} {S U V : Finset ℕ} (h : Detects a S) (hs : S ⊆ U ∪ V)
    (hu : ¬Detects a U) (hv : ¬Detects a V) : Linked a U V := by
  by_contra hl
  unfold Detects at hu hv
  push Not at hu hv
  obtain ⟨d,hd,hdu⟩ := hu
  obtain ⟨e,he,hev⟩ := hv
  obtain ⟨b,hb,hbu,hbv⟩ := project hl d hd
  obtain ⟨c,hc,hcv,hcu⟩ := project (U := V) (V := U) (fun h => hl h.symm) e he
  obtain ⟨q,hq,hn⟩ := h _ (hb.mul hc)
  apply hn
  rw [chi_mul,chi_mul]
  rcases mem_union.mp (hs hq) with ht|ht
  · rw [hbu q ht,hcu q ht,mul_one,← chi_mul]
    exact hdu q ht
  rw [hbv q ht,hcv q ht,one_mul,← chi_mul]
  exact hev q ht

/-- A nonempty set of primes of multiplicity nonzero modulo three that
detects every test and is connected by noncube relations. -/
def Connected (a T : ℕ) (S : Finset ℕ) : Prop :=
  S ⊆ support T ∧ Detects a S ∧
    ∀ U V : Finset ℕ, U ⊂ S → V ⊂ S → S ⊆ U ∪ V → Linked a U V

theorem connected (hc : Input) {a k : ℕ} (ha : SingleThree a) (hk : 0 < k) :
    ∃ S, Connected a (tower (a+1) k) S := by
  let B := support (tower (a+1) k)
  let F := B.powerset.filter (Detects a)
  have hn : F.Nonempty := ⟨B,mem_filter.mpr
    ⟨mem_powerset.mpr (Subset.refl _),detects hc ha hk⟩⟩
  obtain ⟨S,hs,hmin⟩ := exists_min_image F card hn
  obtain ⟨hb,hd⟩ := mem_filter.mp hs
  have he (U : Finset ℕ) (hu : U ⊂ S) : ¬Detects a U := fun h =>
    (card_lt_card hu).not_ge (hmin U (mem_filter.mpr
      ⟨mem_powerset.mpr (hu.1.trans (mem_powerset.mp hb)),h⟩))
  exact ⟨S,mem_powerset.mp hb,hd,fun U V hu hv hs => cut hd hs (he U hu) (he V hv)⟩

/-- If every possible witness has appeared in an earlier Euclid number,
then two different returning primes must see a common earlier prime as
a noncube. The second return need not originate at the first source. -/
theorem shared_of_returns (hc : Input) {n k : ℕ} (hn : 1 ≤ n) (hk : 0 < k)
    (hold : ∀ q ∈ support (tower (prod n+1) k), ∃ i, 1 ≤ i ∧ i ≤ n ∧ q ∣ prod i+1) :
    ∃ q r p : ℕ, q ∈ support (tower (prod n+1) k) ∧ r ∈ support (tower (prod n+1) k) ∧
      q ≠ r ∧ p.Prime ∧ p ∣ prod n ∧ p ≠ 3 ∧ chi (p:ZMod q) ≠ 1 ∧ chi (p:ZMod r) ≠ 1 ∧
      ∃ i, 1 ≤ i ∧ i ≤ n ∧ q ∣ prod i+1 ∧ ¬r ∣ prod i+1 := by
  obtain ⟨S,hs,hd,hl⟩ := connected hc (single_prod hn) hk
  obtain ⟨x,hx⟩ := hd.nonempty
  obtain ⟨i,hi,hin,hxi⟩ := hold x (hs hx)
  obtain ⟨y,hy,-,hyi⟩ := hd.escape hs (single_prod hi) (prod_dvd_prod_of_le hin)
  let U := S.filter fun q => q ∣ prod i+1
  let V := S.filter fun q => ¬q ∣ prod i+1
  have hu : U ⊂ S := ⟨filter_subset _ _,fun h => hyi (mem_filter.mp (h hy)).2⟩
  have hv : V ⊂ S := ⟨filter_subset _ _,fun h => (mem_filter.mp (h hx)).2 hxi⟩
  have he : S ⊆ U ∪ V := by
    intro q hq
    by_cases h : q ∣ prod i+1
    · exact mem_union_left _ (mem_filter.mpr ⟨hq,h⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨hq,h⟩)
  obtain ⟨p,hp,hpn,h3,⟨q,hq,hpq⟩,r,hr,hpr⟩ := hl U V hu hv he
  obtain ⟨hq,hqi⟩ := mem_filter.mp hq
  obtain ⟨hr,hri⟩ := mem_filter.mp hr
  exact ⟨q,r,p,hs hq,hs hr,fun he => hri (he ▸ hqi),hp,hpn,h3,hpq,hpr,i,hi,hin,hqi,hri⟩

open TowerHits

/-- All returning primes from one source, at arbitrary positive depths. -/
noncomputable def returns (a b : ℕ) : Finset ℕ :=
  (b+1).primeFactors.filter fun q => ∃ j : ℕ, 0 < j ∧ q ∣ tower (a+1) j

/-- Rejected levels still worth a bonus after counting B separately. -/
noncomputable def remaining (a K : ℕ) (B : Finset ℕ) : Finset ℕ :=
  (extra a K).filter fun j => ∀ q ∈ B, ¬q ∣ tower (a+1) j

/-- Each prefix term needs a prime outside B. The sets of such primes
are disjoint. A rejected level avoiding B contributes at least two. -/
theorem count_outside (hc : CubicInput) {a K X : ℕ} (ha : SingleThree a)
    (hX : ∀ i < K, tower (a+1) i ≤ X) {B : Finset ℕ} (hb : B ⊆ hits a X)
    (hout : ∀ i < K, ∃ q ∈ (tower (a+1) i).primeFactors, q ∉ B) :
    K + #B + #(remaining a K B) ≤ #(hits a X) := by
  let s (i : ℕ) := (tower (a+1) i).primeFactors \ B
  have hdis : (range K : Set ℕ).PairwiseDisjoint s := by
    intro i _ j _ hne
    refine disjoint_left.mpr fun q hi hj => ?_
    obtain ⟨hq,hi,_⟩ := Nat.mem_primeFactors.mp (mem_sdiff.mp hi).1
    exact hne (hit_unique hq hi (Nat.mem_primeFactors.mp (mem_sdiff.mp hj).1).2.1)
  have he : remaining a K B ⊆ range K := (filter_subset _ _).trans (filter_subset _ _)
  have hsum : K + #(remaining a K B) ≤ ∑ i ∈ range K, #(s i) := by
    have hu : K + #(remaining a K B) =
        ∑ i ∈ range K, (1 + if i ∈ remaining a K B then 1 else 0 : ℕ) := by
      rw [sum_add_distrib,sum_const,card_range,smul_eq_mul,mul_one,sum_boole,
        filter_mem_eq_inter,Finset.inter_eq_right.mpr he,Nat.cast_id]
    rw [hu]
    refine sum_le_sum fun i hi => ?_
    split_ifs with h
    · obtain ⟨hi',hmiss⟩ := mem_filter.mp h
      obtain ⟨-,hk,q,hq,hr⟩ := mem_filter.mp hi'
      have hs : (tower (a+1) i).primeFactors ⊆ s i :=
        fun r ht => mem_sdiff.mpr ⟨ht,fun h => hmiss r h (Nat.mem_primeFactors.mp ht).2.1⟩
      exact (one_lt_card_iff_nontrivial.mpr (hr.two_primes hc ha hq hk)).trans_le
        (card_le_card hs)
    obtain ⟨q,hq,hn⟩ := hout i (mem_range.mp hi)
    exact card_pos.mpr ⟨q,mem_sdiff.mpr ⟨hq,hn⟩⟩
  have hs : (range K).biUnion s ⊆ hits a X \ B := by
    intro q hq
    obtain ⟨i,hi,hu⟩ := mem_biUnion.mp hq
    obtain ⟨hp,hn⟩ := mem_sdiff.mp hu
    obtain ⟨hpr,hd,-⟩ := Nat.mem_primeFactors.mp hp
    exact mem_sdiff.mpr ⟨mem_hits.mpr ⟨(Nat.le_of_mem_primeFactors hp).trans
      (hX i (mem_range.mp hi)),hpr,i,hd⟩,hn⟩
  have hl := card_le_card hs
  rw [card_biUnion hdis,card_sdiff_of_subset hb] at hl
  have := card_le_card hb
  omega

/-- Each distinct return from b+1 counts in full, even beyond K or
when multiple returns coincide. Add the other rejected levels as well. -/
theorem count (hc : CubicInput) (hw : Input) {a b K X : ℕ} (ha : SingleThree a)
    (hb : SingleThree b) (hd : b ∣ a) (hbx : b+1 ≤ X)
    (hX : ∀ i < K, tower (a+1) i ≤ X) :
    K + #(returns a b) + #(remaining a K (returns a b)) ≤ #(hits a X) := by
  apply count_outside hc ha hX
  · intro q hq
    obtain ⟨hu,j,-,hj⟩ := mem_filter.mp hq
    exact mem_hits.mpr ⟨(Nat.le_of_mem_primeFactors hu).trans hbx,
      (Nat.mem_primeFactors.mp hu).1,j,hj⟩
  intro i _
  by_cases hi : i = 0
  · subst i
    have h2 : 2 ≤ a+1 := by have := ha.2; omega
    obtain ⟨q,hq⟩ := Nat.nonempty_primeFactors.mpr h2
    refine ⟨q,hq,?_⟩
    rintro h
    obtain ⟨-,j,hj,hdiv⟩ := mem_filter.mp h
    obtain ⟨hp,hd,-⟩ := Nat.mem_primeFactors.mp hq
    exact hj.ne (hit_unique hp (show q ∣ tower (a+1) 0 from hd) hdiv)
  obtain ⟨q,hq,-,hn⟩ := (detects hw ha (Nat.pos_of_ne_zero hi)).escape (Subset.refl _) hb hd
  exact ⟨q,(mem_filter.mp hq).1,fun h => hn (Nat.mem_primeFactors.mp (mem_filter.mp h).1).2.1⟩

end CubicReturns
