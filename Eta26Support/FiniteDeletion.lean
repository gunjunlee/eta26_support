import Eta26Support.Cancellation
import Eta26Support.DeletionLimit

/-! # Finite modifications of the squarefree split support

Multiplication by the product of the prescribed primes identifies each exact
divisibility pattern with the support avoiding the entire finite window.
-/

namespace Eta26Support

open Finset Filter
open scoped BigOperators Topology

/-- Squarefree split integers divisible by none of the primes in a finite window. -/
def avoidPrimes (F : Finset ℕ) : Set ℕ :=
  {r | r ∈ squarefreeSplit ∧ Disjoint r.primeFactors F}

@[simp] theorem avoidPrimes_empty : avoidPrimes ∅ = squarefreeSplit := by
  ext r
  simp [avoidPrimes]

private theorem squarefree_prime_product (D : Finset ℕ) (hD : ∀ p ∈ D, Nat.Prime p) :
    Squarefree (∏ p ∈ D, p) := by
  induction D using Finset.induction_on with
  | empty => simp
  | @insert p D hp ih =>
    have hp' := hD p (mem_insert_self _ _)
    have hD' : ∀ q ∈ D, Nat.Prime q := fun q hq => hD q (mem_insert_of_mem hq)
    have hsq := ih hD'
    have hcop : p.Coprime (∏ q ∈ D, q) := by
      apply hp'.coprime_iff_not_dvd.2
      intro hdvd
      have hmem := (Nat.mem_primeFactors_of_ne_zero hsq.ne_zero).2 ⟨hp', hdvd⟩
      exact hp (Nat.primeFactors_prod hD' ▸ hmem)
    rw [prod_insert hp, Nat.squarefree_mul hcop]
    exact ⟨hp'.prime.squarefree, hsq⟩

private theorem multiply_pattern {F D : Finset ℕ} (hD : D ⊆ F)
    (hpr : ∀ p ∈ D, Nat.Prime p ∧ p % 12 = 1) {m : ℕ} (hm : m ∈ avoidPrimes F) :
    (∏ p ∈ D, p) * m ∈ patternSet F D := by
  let d := ∏ p ∈ D, p
  have hprime : ∀ p ∈ D, Nat.Prime p := fun p hp => (hpr p hp).1
  have hd : d.primeFactors = D := Nat.primeFactors_prod hprime
  have hsq : Squarefree d := squarefree_prime_product D hprime
  obtain ⟨⟨hmsq, hmr⟩, hmF⟩ := hm
  have hcop : d.Coprime m := by
    apply (Nat.disjoint_primeFactors hsq.ne_zero hmsq.ne_zero).1
    rw [hd]
    exact (hmF.mono_right hD).symm
  have hfac : (d * m).primeFactors = D ∪ m.primeFactors := by rw [hcop.primeFactors_mul, hd]
  refine ⟨⟨(Nat.squarefree_mul hcop).2 ⟨hsq, hmsq⟩, ?_⟩, ?_⟩
  · intro p hp
    rw [hfac, mem_union] at hp
    exact hp.elim (fun hpD => (hpr _ hpD).2) (hmr _)
  · change (d * m).primeFactors ∩ F = D
    rw [hfac]
    ext p
    simp only [mem_inter, mem_union]
    exact ⟨fun ⟨hp, hpF⟩ => hp.elim id (fun hm => (Finset.disjoint_left.1 hmF hm hpF).elim),
      fun hp => ⟨Or.inl hp, hD hp⟩⟩

private theorem remove_pattern {F D : Finset ℕ} {r : ℕ} (hr : r ∈ patternSet F D) :
    ∃ m ∈ avoidPrimes F, (∏ p ∈ D, p) * m = r := by
  obtain ⟨⟨hsq, hrs⟩, hi⟩ := hr
  have hD : D ⊆ r.primeFactors := hi ▸ inter_subset_left
  let R := r.primeFactors \ D
  let m := ∏ p ∈ R, p
  have hR : ∀ p ∈ R, Nat.Prime p := fun _ hp => Nat.prime_of_mem_primeFactors (mem_sdiff.1 hp).1
  have hfac : m.primeFactors = R := Nat.primeFactors_prod hR
  have hmul : (∏ p ∈ D, p) * m = r := by
    rw [mul_comm, ← Nat.prod_primeFactors_of_squarefree hsq]
    exact Finset.prod_sdiff hD
  have hmsq : Squarefree m := (hmul.symm ▸ hsq).of_mul_right
  refine ⟨m, ⟨⟨hmsq, ?_⟩, ?_⟩, hmul⟩
  · intro p hp
    exact hrs _ (mem_sdiff.1 (hfac ▸ hp)).1
  · rw [hfac]
    refine Finset.disjoint_left.2 fun p hp hpF => ?_
    have hp' := mem_sdiff.1 hp
    exact hp'.2 (hi ▸ mem_inter.2 ⟨hp'.1, hpF⟩)

/-- Removing exactly the primes in D divides the real cutoff by their product. -/
theorem cutoffCount_patternSet (F D : Finset ℕ) (hD : D ⊆ F)
    (hpr : ∀ p ∈ D, Nat.Prime p ∧ p % 12 = 1) {Y : ℝ} (hY : 0 ≤ Y) :
    cutoffCount (patternSet F D) Y =
      cutoffCount (avoidPrimes F) (Y / ((∏ p ∈ D, p : ℕ) : ℝ)) := by
  let d := ∏ p ∈ D, p
  have hd : 0 < d := prod_pos (fun p hp => (hpr p hp).1.pos)
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hY' : 0 ≤ Y / d := div_nonneg hY hd'.le
  unfold cutoffCount
  congr 1
  symm
  apply Finset.card_bij (fun m _ => d * m)
  · intro m hm
    obtain ⟨hm1, hmY, hmS⟩ := (mem_cutoff hY').1 hm
    apply (mem_cutoff hY).2
    exact ⟨Nat.mul_pos hd hm1, by
      push_cast
      simpa only [mul_comm] using (le_div_iff₀ hd').1 hmY, multiply_pattern hD hpr hmS⟩
  · intro _ _ _ _ h
    exact Nat.eq_of_mul_eq_mul_left hd h
  · intro r hr
    obtain ⟨_, hrY, hrS⟩ := (mem_cutoff hY).1 hr
    obtain ⟨m, hm, hmul⟩ := remove_pattern hrS
    change d * m = r at hmul
    have hbound : (m : ℝ) ≤ Y / d := by
      rw [← hmul, Nat.cast_mul] at hrY
      exact (le_div_iff₀ hd').2 (by simpa only [mul_comm] using hrY)
    exact ⟨m, (mem_cutoff hY').2 ⟨Nat.pos_of_ne_zero hm.1.1.ne_zero, hbound, hm⟩, hmul⟩

private theorem singleton_pattern_iff {F : Finset ℕ} {p r : ℕ} (hpF : p ∉ F) :
    r ∈ patternSet (insert p F) {p} ↔ r ∈ avoidPrimes F ∧ p ∈ r.primeFactors := by
  constructor
  · rintro ⟨hs, hi⟩
    have hp : p ∈ r.primeFactors ∩ insert p F := hi ▸ mem_singleton_self p
    refine ⟨⟨hs, Finset.disjoint_left.2 fun q hqr hqF => ?_⟩, (mem_inter.1 hp).1⟩
    have : q ∈ ({p} : Finset ℕ) := hi ▸ mem_inter.2 ⟨hqr, mem_insert_of_mem hqF⟩
    exact hpF (mem_singleton.1 this ▸ hqF)
  · rintro ⟨⟨hs, hd⟩, hp⟩
    refine ⟨hs, ?_⟩
    rw [inter_insert_of_mem hp, Finset.disjoint_iff_inter_eq_empty.1 hd]
    simp

/-- Deletion of a fresh prime gives a two-term recurrence in the cutoff. -/
theorem cutoffCount_avoid_insert (F : Finset ℕ) {p : ℕ} (hpF : p ∉ F)
    (hp : p.Prime) (hres : p % 12 = 1) {Y : ℝ} (hY : 0 ≤ Y) :
    cutoffCount (avoidPrimes F) Y = cutoffCount (avoidPrimes (insert p F)) Y +
      cutoffCount (avoidPrimes (insert p F)) (Y / p) := by
  classical
  have hD : ({p} : Finset ℕ) ⊆ insert p F := by simp
  have hpr : ∀ q ∈ ({p} : Finset ℕ), q.Prime ∧ q % 12 = 1 := by simpa using And.intro hp hres
  have hdel := cutoffCount_patternSet (insert p F) {p} hD hpr hY
  simp only [Finset.prod_singleton] at hdel
  rw [← hdel]
  let S := cutoff (avoidPrimes F) Y
  let P : ℕ → Prop := fun r => p ∈ r.primeFactors
  have hyes : S.filter P = cutoff (patternSet (insert p F) {p}) Y := by
    ext r
    simp only [S, P, mem_filter, mem_cutoff hY, singleton_pattern_iff hpF]
    tauto
  have hno : S.filter (fun r => ¬ P r) = cutoff (avoidPrimes (insert p F)) Y := by
    ext r
    simp only [S, P, mem_filter, mem_cutoff hY, avoidPrimes, Set.mem_setOf_eq, disjoint_insert_right]
    tauto
  unfold cutoffCount
  rw [← hyes, ← hno, ← Nat.cast_add]
  exact_mod_cast (by simpa only [add_comm] using (filter_card_add_filter_neg_card_eq_card (s := S) P).symm :
    S.card = (S.filter (fun r => ¬ P r)).card + (S.filter P).card)

/-- Removing a whole finite window multiplies the leading coefficient by the
inverse Euler factor at every prime in the window. -/
theorem cutoffCount_avoid_limit (F : Finset ℕ) (hF : ∀ p ∈ F, p.Prime ∧ p % 12 = 1)
    {c : ℝ} (h : Tendsto (fun Y => cutoffCount squarefreeSplit Y / secondaryScale Y)
      atTop (𝓝 c)) :
    Tendsto (fun Y => cutoffCount (avoidPrimes F) Y / secondaryScale Y) atTop
      (𝓝 (c * ∏ p ∈ F, (1 + 1 / (p : ℝ))⁻¹)) := by
  induction F using Finset.induction_on with
  | empty => simpa using h
  | @insert p F hpF ih =>
    have hp := hF p (mem_insert_self ..)
    have hF' : ∀ q ∈ F, q.Prime ∧ q % 12 = 1 := fun q hq => hF q (mem_insert_of_mem hq)
    have hsub : avoidPrimes (insert p F) ⊆ avoidPrimes F := fun _ hr =>
      ⟨hr.1, hr.2.mono_right (subset_insert ..)⟩
    have hp' : (1 : ℝ) < p := by exact_mod_cast hp.1.one_lt
    have hlim := one_prime_deletion_limit (cutoffCount (avoidPrimes F))
      (cutoffCount (avoidPrimes (insert p F))) hp' (ih hF')
      ((eventually_ge_atTop (0 : ℝ)).mono fun Y hY =>
        cutoffCount_avoid_insert F hpF hp.1 hp.2 hY)
      (Eventually.of_forall fun Y => ⟨cutoffCount_nonneg _ _, cutoffCount_mono hsub Y⟩)
    have heq : (c * ∏ q ∈ F, (1 + 1 / (q : ℝ))⁻¹) / (1 + 1 / (p : ℝ)) =
        c * ∏ q ∈ insert p F, (1 + 1 / (q : ℝ))⁻¹ := by
      rw [prod_insert hpF, div_eq_mul_inv]
      ring
    simpa only [heq] using hlim

/-- Every finite divisibility-pattern estimate follows from the single
unrestricted squarefree split asymptotic. -/
theorem finiteDeletionEstimates_of_squarefree_limit (v : ℕ → ℕ → ℤ) {c : ℝ}
    (h : Tendsto (fun Y => cutoffCount squarefreeSplit Y / secondaryScale Y) atTop (𝓝 c)) :
    FiniteDeletionEstimates v c := by
  intro j D hD
  let F := positivePrimeWindow v j
  have hF : ∀ p ∈ F, Nat.Prime p ∧ p % 12 = 1 := by
    intro p hp
    have hw := (Finset.mem_filter.1 hp).2
    exact ⟨hw.1, hw.2.1⟩
  have hpr : ∀ p ∈ D, Nat.Prime p ∧ p % 12 = 1 := fun p hp => hF p (hD hp)
  let d := ∏ p ∈ D, p
  have hd : 0 < d := prod_pos (fun p hp => (hpr p hp).1.pos)
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hdiv : Tendsto (fun Y : ℝ => Y / d) atTop atTop := tendsto_id.atTop_div_const hd'
  have ht := ((cutoffCount_avoid_limit F hF h).comp hdiv).mul (secondaryScale_div_tendsto hd')
  have hprod : (1 : ℝ) / d = ∏ p ∈ D, 1 / (p : ℝ) := by
    simp [d, one_div]
  rw [hprod] at ht
  have hconst : (c * ∏ p ∈ F, (1 + 1 / (p : ℝ))⁻¹) * (∏ p ∈ D, 1 / (p : ℝ)) =
      c * ((∏ p ∈ D, 1 / (p : ℝ)) * ∏ p ∈ F, (1 + 1 / (p : ℝ))⁻¹) := by ring
  rw [hconst] at ht
  apply ht.congr'
  filter_upwards [eventually_ge_atTop (d : ℝ)] with Y hY
  have hY0 := hd'.le.trans hY
  have hscale := (secondaryScale_pos ((one_le_div hd').2 hY)).ne'
  dsimp only [Function.comp_apply]
  rw [cutoffCount_patternSet F D hD hpr hY0]
  change (cutoffCount (avoidPrimes F) (Y / d) / secondaryScale (Y / d)) *
      (secondaryScale (Y / d) / secondaryScale Y) =
    cutoffCount (avoidPrimes F) (Y / d) / secondaryScale Y
  field_simp

end Eta26Support
