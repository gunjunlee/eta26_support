import Mathlib

/-! Finite divisibility patterns in the squarefree part of the common CM support. -/

namespace Eta26Support

open Finset Filter
open scoped BigOperators Topology

/-- The mass of the samples whose distinguished factors in the window are exactly `D`. -/
noncomputable def patternMass (sample : Finset ℕ) (mass : ℕ → ℝ)
    (factors : ℕ → Finset ℕ) (F D : Finset ℕ) : ℝ :=
  ∑ a ∈ sample, if factors a ∩ F = D then mass a else 0

/-- Independent Bernoulli weight of a pattern in a finite window. -/
noncomputable def patternWeight (q : ℕ → ℝ) (F D : Finset ℕ) : ℝ :=
  (∏ p ∈ D, q p) * ∏ p ∈ F \ D, (1-q p)

/-- Mass with at most `M` distinguished factors in total. -/
noncomputable def fewFactorMass (sample : Finset ℕ) (mass : ℕ → ℝ)
    (factors : ℕ → Finset ℕ) (M : ℕ) : ℝ :=
  ∑ a ∈ sample, if (factors a).card ≤ M then mass a else 0

/-- The probability generating function of independent finite patterns. -/
theorem patternWeight_generating (q : ℕ → ℝ) (F : Finset ℕ) (t : ℝ) :
    ∑ D ∈ F.powerset, t^D.card * patternWeight q F D =
      ∏ p ∈ F, (t*q p + (1-q p)) := by
  rw [Finset.prod_add]
  apply Finset.sum_congr rfl
  intro D _
  simp only [patternWeight, Finset.prod_mul_distrib, Finset.prod_const]
  ring

/-- Grouping by the window intersection preserves a weighted sample sum. -/
theorem patternMass_generating (sample : Finset ℕ) (mass : ℕ → ℝ)
    (factors : ℕ → Finset ℕ) (F : Finset ℕ) (t : ℝ) :
    ∑ D ∈ F.powerset, t^D.card * patternMass sample mass factors F D =
      ∑ a ∈ sample, t^(factors a ∩ F).card * mass a := by
  simp only [patternMass, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  have hmem : factors a ∩ F ∈ F.powerset := Finset.mem_powerset.mpr Finset.inter_subset_right
  simp [mul_ite, hmem, Finset.sum_ite_eq]

private theorem fewFactorMass_le_moment (sample : Finset ℕ) (mass : ℕ → ℝ)
    (hmass : ∀ a ∈ sample, 0 ≤ mass a) (factors : ℕ → Finset ℕ) (F : Finset ℕ) (M : ℕ) :
    fewFactorMass sample mass factors M ≤
      2^M * ∑ D ∈ F.powerset, (1/2 : ℝ)^D.card * patternMass sample mass factors F D := by
  rw [patternMass_generating, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro a ha
  by_cases h : (factors a).card ≤ M
  · rw [if_pos h, ← mul_assoc]
    apply le_mul_of_one_le_left (hmass a ha)
    have hcard : (factors a ∩ F).card ≤ M := (Finset.card_le_card Finset.inter_subset_left).trans h
    rw [one_div, inv_pow, ← div_eq_mul_inv, one_le_div (by positivity)]
    exact pow_le_pow_right₀ (by norm_num) hcard
  · rw [if_neg h]
    exact mul_nonneg (by positivity) (mul_nonneg (by positivity) (hmass a ha))

private theorem patternWeight_half_le_exp (q : ℕ → ℝ) (hq : ∀ p, q p ≤ 1) (F : Finset ℕ) :
    (∑ D ∈ F.powerset, (1/2 : ℝ)^D.card * patternWeight q F D) ≤
      Real.exp (-(∑ p ∈ F, q p)/2) := by
  rw [patternWeight_generating]
  calc
    _ ≤ ∏ p ∈ F, Real.exp (-(q p)/2) := by
      apply Finset.prod_le_prod
      · intro p _
        linarith [hq p]
      · intro p _
        linarith [Real.add_one_le_exp (-(q p)/2)]
    _ = _ := by rw [← Real.exp_sum, ← Finset.sum_div, Finset.sum_neg_distrib]

/-- Convergence of all finite divisibility patterns and divergence of the sum of
local probabilities force the mass of samples with any bounded number of
distinguished factors to vanish. The scale of the counting measure can be arbitrary. -/
theorem few_distinguished_factors_tendsto_zero {ι : Type*} (l : Filter ι)
    (samples : ι → Finset ℕ) (mass : ι → ℕ → ℝ) (factors : ℕ → Finset ℕ)
    (windows : ℕ → Finset ℕ) (q : ℕ → ℝ) (c : ℝ) (M : ℕ)
    (hnonneg : ∀ x a, a ∈ samples x → 0 ≤ mass x a)
    (hq : ∀ p, q p ≤ 1) (hc : 0 ≤ c)
    (hpatterns : ∀ j D, D ⊆ windows j →
      Tendsto (fun x => patternMass (samples x) (mass x) factors (windows j) D) l
        (𝓝 (c * patternWeight q (windows j) D)))
    (hdiv : Tendsto (fun j => ∑ p ∈ windows j, q p) atTop atTop) :
    Tendsto (fun x => fewFactorMass (samples x) (mass x) factors M) l (𝓝 0) := by
  have hexp : Tendsto (fun j => (2:ℝ)^M*c*Real.exp (-(∑ p ∈ windows j, q p)/2))
      atTop (𝓝 0) := by
    have he := Real.tendsto_exp_neg_atTop_nhds_zero.comp (hdiv.atTop_div_const (by norm_num : 0 < (2:ℝ)))
    simpa [Function.comp_def, neg_div] using he.const_mul ((2:ℝ)^M*c)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨j, hj⟩ := (hexp.eventually_lt_const hε).exists
  have hlim : Tendsto (fun x => (2:ℝ)^M * ∑ D ∈ (windows j).powerset,
      (1/2:ℝ)^D.card * patternMass (samples x) (mass x) factors (windows j) D) l
      (𝓝 ((2:ℝ)^M * ∑ D ∈ (windows j).powerset,
          (1/2:ℝ)^D.card * (c * patternWeight q (windows j) D))) := by
    apply Tendsto.const_mul
    apply tendsto_finset_sum
    intro D hD
    exact (hpatterns j D (Finset.mem_powerset.mp hD)).const_mul _
  have hbound : (2:ℝ)^M * ∑ D ∈ (windows j).powerset,
          (1/2:ℝ)^D.card * (c * patternWeight q (windows j) D) < ε := by
    calc
      _ = (2:ℝ)^M*c * ∑ D ∈ (windows j).powerset, (1/2:ℝ)^D.card * patternWeight q (windows j) D := by
        simp only [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro D _
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (patternWeight_half_le_exp q hq _) (by positivity)
      _ < ε := hj
  filter_upwards [hlim.eventually_lt_const hbound] with x hx
  have hpositive : 0 ≤ fewFactorMass (samples x) (mass x) factors M := by
    apply Finset.sum_nonneg
    intro a ha
    split_ifs
    · exact hnonneg x a ha
    · exact le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hpositive]
  exact lt_of_le_of_lt (fewFactorMass_le_moment _ _ (hnonneg x) _ (windows j) _) hx

/-- The single-prime inclusion probability in the squarefree Euler product. -/
noncomputable def squarefreePrimeProbability (p : ℕ) : ℝ := 1 / ((p:ℝ) + 1)

/-- Divergence of the reciprocal prime sum gives the divergence needed by the sieve. -/
theorem squarefreePrimeProbability_sum_atTop (windows : ℕ → Finset ℕ)
    (hpos : ∀ j p, p ∈ windows j → 0 < p)
    (hrecip : Tendsto (fun j => ∑ p ∈ windows j, 1/(p:ℝ)) atTop atTop) :
    Tendsto (fun j => ∑ p ∈ windows j, squarefreePrimeProbability p) atTop atTop := by
  apply tendsto_atTop_mono' _ _ (hrecip.atTop_div_const (by norm_num : 0 < (2:ℝ)))
  apply Eventually.of_forall
  intro j
  change (∑ p ∈ windows j, 1/(p:ℝ))/2 ≤ _
  rw [Finset.sum_div]
  apply Finset.sum_le_sum
  intro p hp
  have h : (1:ℝ) ≤ p := by exact_mod_cast hpos j p hp
  rw [div_div, squarefreePrimeProbability]
  apply one_div_le_one_div_of_le (by positivity)
  linarith

/-- At `s=1`, deleting the Euler factors for a fixed window and inserting the
prescribed divisors gives precisely the independent pattern weight. -/
theorem finiteDeletionFactor_eq_patternWeight (F D : Finset ℕ) (hD : D ⊆ F)
    (hpos : ∀ p ∈ F, 0 < p) :
    (∏ p ∈ D, (1/(p:ℝ))) * (∏ p ∈ F, (1+1/(p:ℝ))⁻¹) =
      patternWeight squarefreePrimeProbability F D := by
  let b : ℕ → ℝ := fun p => (1+1/(p:ℝ))⁻¹
  have hb (p : ℕ) (hp : 0 < p) : b p = 1 - squarefreePrimeProbability p := by
    have h : (0:ℝ) < p := by exact_mod_cast hp
    dsimp [b, squarefreePrimeProbability]
    field_simp
  have hd (p : ℕ) (hp : 0 < p) : (1/(p:ℝ)) * b p = squarefreePrimeProbability p := by
    have h : (0:ℝ) < p := by exact_mod_cast hp
    dsimp [b, squarefreePrimeProbability]
    field_simp
  change (∏ p ∈ D, (1/(p:ℝ))) * (∏ p ∈ F, b p) = _
  rw [← Finset.prod_sdiff (f := b) hD]
  unfold patternWeight
  calc
    _ = (∏ p ∈ D, (1/(p:ℝ)) * b p) * (∏ p ∈ F \ D, b p) := by
      rw [Finset.prod_mul_distrib]
      ring
    _ = _ := by
      congr 1
      · apply Finset.prod_congr rfl
        exact fun p hp => hd p (hpos p (hD hp))
      · apply Finset.prod_congr rfl
        exact fun p hp => hb p (hpos p (Finset.mem_sdiff.mp hp).1)

/-- Sieve conclusion with the actual finite Euler-deletion factors as input. -/
theorem few_factors_of_finite_deletion {ι : Type*} (l : Filter ι)
    (samples : ι → Finset ℕ) (mass : ι → ℕ → ℝ) (factors : ℕ → Finset ℕ)
    (windows : ℕ → Finset ℕ) (c : ℝ) (M : ℕ)
    (hnonneg : ∀ x a, a ∈ samples x → 0 ≤ mass x a) (hc : 0 ≤ c)
    (hpos : ∀ j p, p ∈ windows j → 0 < p)
    (hdeletion : ∀ j D, D ⊆ windows j →
      Tendsto (fun x => patternMass (samples x) (mass x) factors (windows j) D) l
        (𝓝 (c * ((∏ p ∈ D, (1/(p:ℝ))) * (∏ p ∈ windows j, (1+1/(p:ℝ))⁻¹)))))
    (hdiv : Tendsto (fun j => ∑ p ∈ windows j, squarefreePrimeProbability p) atTop atTop) :
    Tendsto (fun x => fewFactorMass (samples x) (mass x) factors M) l (𝓝 0) := by
  apply few_distinguished_factors_tendsto_zero l samples mass factors windows
    squarefreePrimeProbability c M hnonneg _ hc _ hdiv
  · intro p
    unfold squarefreePrimeProbability
    apply (div_le_one (by positivity)).2
    have h : (0:ℝ) ≤ p := by positivity
    linarith
  · intro j D hD
    rw [← finiteDeletionFactor_eq_patternWeight _ _ hD (hpos j)]
    exact hdeletion j D hD

end Eta26Support
