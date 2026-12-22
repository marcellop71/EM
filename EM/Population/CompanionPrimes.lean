import EM.Population.SquareChoices
import EM.Population.GapCharges

/-!
# Smaller prime factors of the same Euclid number

Take any family of incidences (i,p) with prime p dividing E_i. When the
chosen prime is small relative to p, the other members of that family
at i usually suffice to attain all units modulo p² by squarefree divisors
of E_i. The exceptional primes have finite reciprocal sum, even if a
single failed incidence suffices to make a prime exceptional. Ordering
by size or by time of removal gives two different applications.
-/

open Finset Mullin EuclidClasses
open GapCharges (budget discount choice)
open scoped Classical

noncomputable section
namespace CompanionPrimes

variable {i k p : ℕ} (R : ℕ → ℕ → Prop)

/-- Prime factors of E_i satisfying a prescribed condition at i. -/
def hit (i p : ℕ) := p.Prime ∧ p ∣ prod i+1 ∧ R i p

variable (w : ℕ → ℤ)

/-- Other prime factors in the same interval whose priority is at most w p.
Taking w p = p retains exactly the smaller ones. Equal priorities are allowed. -/
def peers (i p : ℕ) :=
  (range (16^(Nat.log 16 p+1))).filter fun r =>
    hit R i r ∧ Nat.log 16 r = Nat.log 16 p ∧ r ≠ p ∧ w r ≤ w p

def escapes (i p : ℕ) := SquareChoices.escapes id p (Nat.log 16 p) (peers R w i p)

private theorem test {i p : ℕ} (hn : ¬escapes R w i p) :
    ∃ d : ℕ, (0 < d ∧ d < p-1) ∧ ∀ T ⊆ peers R w i p,
      (∀ r ∈ T, (r : ZMod p)^d ≠ 1) → T.card ≤ 8^(Nat.log 16 p) := by
  unfold escapes SquareChoices.escapes at hn
  push Not at hn
  obtain ⟨d,hd,hd',h⟩ := hn
  refine ⟨d,⟨hd,hd'⟩,fun T ht he => le_of_not_gt fun hc => ?_⟩
  obtain ⟨j,hj,hj'⟩ := h T ht hc
  exact he j hj hj'

private theorem largest (m : ℕ) (F : Finset ℕ) (hm : m ≤ F.card) :
    ∃ A ⊆ F, A.card = m ∧ ∀ p ∈ A, ∀ r ∈ F, r ∉ A → w r ≤ w p := by
  induction m generalizing F with
  | zero => exact ⟨∅,empty_subset _,by simp⟩
  | succ m ih =>
    obtain ⟨p,hp,hmax⟩ := exists_max_image F w (card_pos.mp (by omega))
    obtain ⟨A,hA,hc,hw⟩ := ih (F.erase p) (by rw [card_erase_of_mem hp]; omega)
    have hn : p ∉ A := fun h => (mem_erase.mp (hA h)).1 rfl
    refine ⟨insert p A,insert_subset hp (hA.trans (erase_subset _ _)),by simp [hc,hn],?_⟩
    intro q hq r hr hn'
    rcases mem_insert.mp hq with rfl|hq
    · exact hmax r hr
    exact hw q hq r (mem_erase.mpr ⟨fun h => hn' (mem_insert.mpr (.inl h)),hr⟩)
      fun h => hn' (mem_insert_of_mem h)

private theorem split_set (F : Finset ℕ) {m : ℕ} (hm : 2*m ≤ F.card) :
    ∃ A ⊆ F, ∃ B ⊆ F, A.card = m ∧ B.card = m ∧ ∀ p ∈ A, ∀ r ∈ B, r ≠ p ∧ w r ≤ w p := by
  obtain ⟨A,hA,ha,hw⟩ := largest w m F (by omega)
  obtain ⟨B,hB,hb⟩ := exists_subset_card_eq (s := F \ A) (n := m)
    (by rw [card_sdiff_of_subset hA,ha]; omega)
  refine ⟨A,hA,B,hB.trans sdiff_subset,ha,hb,?_⟩
  intro p hp r hr
  obtain ⟨hf,hn⟩ := mem_sdiff.mp (hB hr)
  exact ⟨fun he => hn (he.symm ▸ hp),hw p hp r hf hn⟩

/-- At most 64 · 8^k failures in any candidate and size interval.
The failed power and the set of exceptions may depend on p. -/
theorem count (i k : ℕ) (F : Finset ℕ)
    (hf : ∀ p ∈ F, hit R i p ∧ ¬escapes R w i p ∧ Nat.log 16 p = k) :
    F.card ≤ 64*8^k := by
  by_contra! h
  let m := 32*8^k
  have h8 : 0 < 8^k := by positivity
  have hm : 4 ≤ m := by unfold m; omega
  obtain ⟨A,hA,B,hB,ha,hb,hlt⟩ := split_set w F (m := m) (by unfold m; omega)
  have hx (p : ℕ) (hp : p ∈ F) : p < 16^(k+1) := by
    rw [← (hf p hp).2.2]
    exact Nat.lt_pow_succ_log_self (by decide : 1 < 16) _
  choose! d hd ht using fun p hp => test R w (hf p (hA hp)).2.1
  have hu : m^4 ≤ 48 * 2^2 * (16^(k+1))^3 := by
    have he : A.card * m^3 ≤ 48 * 2^2 * (16^(k+1))^3 := by
      apply MultiplierPowers.uneven d (B := B) _ _ _ hb hm
      · exact fun p hp => ⟨(hf p (hA hp)).1.1,hd p hp,hx p (hA hp)⟩
      · exact fun r hr => ⟨(hf r (hB hr)).1.1,hx r (hB hr)⟩
      intro p hp
      let U := B.filter fun (r : ℕ) => (r : ZMod p)^(d p) = 1
      have hU : U ⊆ B := filter_subset _ _
      have hex : (B \ U).card ≤ 8^(Nat.log 16 p) := by
        apply ht p hp
        · intro r hr
          have hr' := (mem_sdiff.mp hr).1
          have hr'' := hf r (hB hr')
          have hlog := hr''.2.2.trans (hf p (hA hp)).2.2.symm
          refine mem_filter.mpr ⟨mem_range.mpr ?_,hr''.1,hlog,hlt p hp r hr'⟩
          rw [← hlog]
          exact Nat.lt_pow_succ_log_self (by decide) _
        intro r hr he
        exact (mem_sdiff.mp hr).2 (mem_filter.mpr ⟨(mem_sdiff.mp hr).1,he⟩)
      rw [(hf p (hA hp)).2.2,card_sdiff_of_subset hU,hb] at hex
      refine ⟨U,hU,?_,fun _ hj => (mem_filter.mp hj).2⟩
      rw [hb]
      exact WindowEscape.many_triples hm (by unfold m at *; omega)
    rwa [ha,← pow_succ'] at he
  unfold m at hu
  rw [mul_pow,← pow_mul,Nat.mul_comm k 4,pow_mul,pow_succ 16 k,mul_pow,
    ← pow_mul 16 k 3,Nat.mul_comm k 3,pow_mul] at hu
  have : 0 < 4096^k := by positivity
  norm_num at hu
  omega


/-- The selected prime, including the cost of summing over all stages. -/
def cost (i : ℕ) : ℝ := choice i * (budget (choice i))^2

def far (i p : ℕ) : Prop := cost i ≤ 2^(Nat.log 16 p)

theorem cost_pos (i : ℕ) : 0 < cost i :=
  mul_pos (by exact_mod_cast (seq_nat_prime (i+1)).pos) (pow_pos (GapCharges.budget_pos _) 2)

private theorem geometric (K : Finset ℕ) {x : ℝ} (hx : 0 < x)
    (h : ∀ k ∈ K, x ≤ 2^k) : ∑ k ∈ K, (64:ℝ)/2^k ≤ 128/x := by
  induction K using Finset.strongInductionOn generalizing x with
  | _ K ih =>
    rcases K.eq_empty_or_nonempty with rfl|hne
    · rw [sum_empty]; positivity
    let m := K.min' hne
    have hm : m ∈ K := min'_mem _ _
    have ht : ∀ k ∈ K.erase m, (2:ℝ)^(m+1) ≤ 2^k := by
      intro k hk
      obtain ⟨hn,hk⟩ := mem_erase.mp hk
      have hl : m ≤ k := min'_le _ _ hk
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    rw [← add_sum_erase _ _ hm]
    calc
      _ ≤ 64/2^m + 128/2^(m+1) := add_le_add le_rfl
        (ih _ (erase_ssubset hm) (by positivity) ht)
      _ = 128/2^m := by rw [pow_succ]; ring
      _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) hx (h m hm)

theorem stage (i : ℕ) (F : Finset ℕ)
    (hf : ∀ p ∈ F, hit R i p ∧ far i p ∧ ¬escapes R w i p) :
    ∑ p ∈ F, (1:ℝ)/p ≤ 128 / cost i := by
  have hm (p : ℕ) (hp : p ∈ F) : Nat.log 16 p ∈ F.image (Nat.log 16) := mem_image_of_mem _ hp
  rw [← sum_fiberwise_of_maps_to hm]
  refine (sum_le_sum ?_).trans (geometric (F.image (Nat.log 16)) (cost_pos i) ?_)
  · intro k _
    let U := F.filter fun p => Nat.log 16 p = k
    have hc : U.card ≤ 64*8^k := by
      apply count R w i
      intro p hp
      obtain ⟨hp,hk⟩ := mem_filter.mp hp
      exact ⟨(hf p hp).1,(hf p hp).2.2,hk⟩
    calc
      _ ≤ ∑ _p ∈ U, (1:ℝ)/16^k := by
        apply sum_le_sum
        intro p hp
        obtain ⟨hp,hk⟩ := mem_filter.mp hp
        have hh := Nat.pow_log_le_self 16 (hf p hp).1.1.ne_zero
        rw [hk] at hh
        gcongr
        exact_mod_cast hh
      _ = U.card * ((1:ℝ)/16^k) := by simp
      _ ≤ (64*8^k) * ((1:ℝ)/16^k) := by gcongr; exact_mod_cast hc
      _ = _ := by rw [show (16:ℝ) = 8*2 by norm_num,mul_pow]; field_simp
  intro k hk
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hk
  exact (hf p hp).2.1


/-- Distinct winners pay for all the stages combined. -/
theorem sum_cost (I : Finset ℕ) : ∑ i ∈ I, 1 / cost i ≤ 1 := by
  have hi : Function.Injective choice := fun _ _ he => Nat.succ.inj (seq_injective _ _ he)
  have hp (q : ℕ) (hq : q ∈ I.image choice) : q.Prime := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp hq
    exact seq_nat_prime _
  have ht := GapCharges.discounted _ hp
  rw [sum_image hi.injOn] at ht
  calc
    _ = ∑ i ∈ I, discount (choice i) / choice i := by
      apply sum_congr rfl
      intro i _
      simp [cost,discount,div_eq_mul_inv,mul_comm]
    _ ≤ _ := ht.trans (sub_le_self _ (by positivity))

/-- Even counting repeated incidences, the reciprocal mass stays bounded. -/
theorem total {B : ℕ → ℕ → Prop} {C : ℝ} (hc : 0 ≤ C)
    (hs : ∀ i (F : Finset ℕ), (∀ p ∈ F, B i p) → ∑ p ∈ F, (1:ℝ)/p ≤ C / cost i)
    (I : Finset ℕ) (F : ℕ → Finset ℕ) (hf : ∀ i ∈ I, ∀ p ∈ F i, B i p) :
    ∑ i ∈ I, ∑ p ∈ F i, (1:ℝ)/p ≤ C := by
  calc
    _ ≤ ∑ i ∈ I, C / cost i := sum_le_sum fun i hi => hs i (F i) (hf i hi)
    _ = C * ∑ i ∈ I, 1 / cost i := by simp [mul_sum,div_eq_mul_inv]
    _ ≤ C := mul_le_of_le_one_right hc (sum_cost I)

theorem union_bound {B : ℕ → ℕ → Prop} {C : ℝ} (hc : 0 ≤ C)
    (hs : ∀ i (F : Finset ℕ), (∀ p ∈ F, B i p) → ∑ p ∈ F, (1:ℝ)/p ≤ C / cost i)
    (F : Finset ℕ) (hf : ∀ p ∈ F, ∃ i, B i p) :
    ∑ p ∈ F, (1:ℝ)/p ≤ C := by
  choose! f hh using hf
  have hm (p : ℕ) (hp : p ∈ F) : f p ∈ F.image f := mem_image_of_mem _ hp
  rw [← sum_fiberwise_of_maps_to hm]
  apply total hc hs (F.image f) (fun i => F.filter fun p => f p = i)
  intro i _ p hp
  obtain ⟨hpF,rfl⟩ := mem_filter.mp hp
  exact hh p hpF

def exceptional (p : ℕ) := ∃ i, hit R i p ∧ far i p ∧ ¬escapes R w i p

theorem bound (F : Finset ℕ) (hf : ∀ p ∈ F, exceptional R w p) :
    ∑ p ∈ F, (1:ℝ)/p ≤ 128 :=
  union_bound (B := fun i p => hit R i p ∧ far i p ∧ ¬escapes R w i p)
    (by norm_num) (stage R w) F hf

theorem exceptions : Summable (fun p => if exceptional R w p then (1:ℝ)/p else 0) := by
  apply summable_of_sum_le (c := 128)
  · intro p; simp only [Pi.zero_apply]; split <;> positivity
  intro F
  rw [← sum_filter]
  exact bound R w _ fun _ h => (mem_filter.mp h).2

/-- After any allowed deletion a single small set of remaining prime
factors realizes all unit targets modulo p² by products without repetition. -/
def complete (i p : ℕ) : Prop :=
  ∀ S : Finset ℕ, 4*S.card ≤ 8^(Nat.log 16 p) →
    ∃ T ⊆ peers R w i p \ S, T.card ≤ SquareChoices.budget (Nat.log 16 p) ∧
      ∀ g : (ZMod (p^2))ˣ, ∃ U ⊆ T, ((∏ r ∈ U, r : ℕ) : ZMod (p^2)) = g

theorem realize_of_escapes (hk : 40 ≤ Nat.log 16 p) (hp : hit R i p)
    (he : escapes R w i p) : complete R w i p := by
  intro S hs
  apply SquareChoices.realize_primes id Function.injective_id _ hp.1 hk
    (Nat.pow_log_le_self _ hp.1.ne_zero)
    (Nat.lt_pow_succ_log_self (by decide : 1 < 16) _) he hs
  intro r hr
  obtain ⟨hr,hh,_,hn,_⟩ := mem_filter.mp hr
  have hl := mem_range.mp hr
  rw [pow_succ'] at hl
  exact ⟨hh.1,hl.trans_le (Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ hp.1.ne_zero)),
    (Nat.coprime_primes hh.1 hp.1).mpr hn⟩

theorem realize (hk : 40 ≤ Nat.log 16 p) (hn : ¬exceptional R w p)
    (hp : hit R i p) (hf : far i p) : complete R w i p :=
  realize_of_escapes R w hk hp (Classical.byContradiction fun h => hn ⟨i,hp,hf,h⟩)

end CompanionPrimes
