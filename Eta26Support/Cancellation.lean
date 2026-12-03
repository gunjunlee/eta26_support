import Eta26Support.LocalPatterns
import Eta26Support.PowerfulCover
import Eta26Support.Valuation

/-! Zero valuation on the common CM support is negligible at the intersection scale. -/

open Filter Asymptotics
open scoped BigOperators Topology

namespace Eta26Support

/-- Finite windows of jointly split primes with positive valuation difference. -/
def positivePrimeWindow (v : ℕ → ℕ → ℤ) (j : ℕ) : Finset ℕ :=
  (Finset.range (j + 1)).filter fun p => p.Prime ∧ p % 12 = 1 ∧ 0 < v p 1

private theorem positivePrimeWindow_pos (v : ℕ → ℕ → ℤ) (j p : ℕ)
    (hp : p ∈ positivePrimeWindow v j) : 0 < p :=
  ((Finset.mem_filter.mp hp).2.1).pos

/-- The squarefree split integers having the prescribed divisibility pattern. -/
def patternSet (F D : Finset ℕ) : Set ℕ :=
  {r | r ∈ squarefreeSplit ∧ r.primeFactors ∩ F = D}

/-- Finite-deletion counts, with their multiplier from the squarefree Euler factors. -/
def FiniteDeletionEstimates (v : ℕ → ℕ → ℤ) (c : ℝ) : Prop :=
  ∀ j D, D ⊆ positivePrimeWindow v j →
    Tendsto (fun Y => cutoffCount (patternSet (positivePrimeWindow v j) D) Y /
      secondaryScale Y) atTop
      (𝓝 (c * ((∏ p ∈ D, (1 / (p : ℝ))) *
        (∏ p ∈ positivePrimeWindow v j, (1 + 1 / (p : ℝ))⁻¹))))

/-- The squarefree count is the case with every Euler factor retained. -/
theorem FiniteDeletionEstimates.squarefree_count {v : ℕ → ℕ → ℤ} {c : ℝ}
    (h : FiniteDeletionEstimates v c) :
    Tendsto (fun Y => cutoffCount squarefreeSplit Y / secondaryScale Y) atTop (𝓝 c) := by
  have hwin : positivePrimeWindow v 0 = ∅ := by
    ext p
    simp only [Finset.not_mem_empty, iff_false]
    intro hp
    have h := Finset.mem_filter.mp hp
    have hp0 : p = 0 := by have := Finset.mem_range.mp h.1; omega
    exact Nat.not_prime_zero (hp0 ▸ h.2.1)
  have hset : patternSet ∅ ∅ = squarefreeSplit := by
    ext r
    simp [patternSet]
  simpa [hwin, hset] using h 0 ∅ (Finset.empty_subset _)

private theorem patternMass_eq_cutoffCount (v : ℕ → ℕ → ℤ) (j : ℕ) (D : Finset ℕ) (Y : ℝ) :
    patternMass (cutoff squarefreeSplit Y) (fun _ => (secondaryScale Y)⁻¹)
      (distinguishedFactors v) (positivePrimeWindow v j) D =
    cutoffCount (patternSet (positivePrimeWindow v j) D) Y / secondaryScale Y := by
  classical
  unfold patternMass cutoffCount
  rw [← Finset.sum_filter]
  have hfilter :
      (cutoff squarefreeSplit Y).filter
          (fun r => distinguishedFactors v r ∩ positivePrimeWindow v j = D) =
        cutoff (patternSet (positivePrimeWindow v j) D) Y := by
    ext r
    have hinter : distinguishedFactors v r ∩ positivePrimeWindow v j =
        r.primeFactors ∩ positivePrimeWindow v j := by
      ext p
      by_cases hp : p ∈ positivePrimeWindow v j
      · have hpv := (Finset.mem_filter.mp hp).2.2.2
        simp [distinguishedFactors, hp, hpv]
      · simp [hp]
    simp [cutoff, patternSet, hinter, and_assoc]
  rw [hfilter]
  simp [div_eq_mul_inv]

private theorem fewFactorMass_eq_cutoffCount (v : ℕ → ℕ → ℤ) (M : ℕ) (Y : ℝ) :
    fewFactorMass (cutoff squarefreeSplit Y) (fun _ => (secondaryScale Y)⁻¹)
      (distinguishedFactors v) M =
    cutoffCount {r ∈ squarefreeSplit | (distinguishedFactors v r).card ≤ M} Y /
      secondaryScale Y := by
  classical
  unfold fewFactorMass cutoffCount
  rw [← Finset.sum_filter]
  have hfilter :
      (cutoff squarefreeSplit Y).filter (fun r => (distinguishedFactors v r).card ≤ M) =
        cutoff {r ∈ squarefreeSplit | (distinguishedFactors v r).card ≤ M} Y := by
    ext r
    simp [cutoff, and_assoc]
  rw [hfilter]
  simp [div_eq_mul_inv]

private theorem few_squarefree_factors {v : ℕ → ℕ → ℤ} {c : ℝ} (hc : 0 ≤ c)
    (hd : FiniteDeletionEstimates v c)
    (hrecip : Tendsto (fun j => ∑ p ∈ positivePrimeWindow v j, 1 / (p : ℝ)) atTop atTop)
    (M : ℕ) :
    Tendsto (fun Y => cutoffCount {r ∈ squarefreeSplit | (distinguishedFactors v r).card ≤ M} Y /
      secondaryScale Y) atTop (𝓝 0) := by
  have hmass (Y : ℝ) (_r : ℕ) (_hr : _r ∈ cutoff squarefreeSplit Y) :
      0 ≤ (secondaryScale Y)⁻¹ := by
    by_cases hY : 1 ≤ Y
    · exact inv_nonneg.mpr (secondaryScale_pos hY).le
    · have hfloor : ⌊Y⌋₊ = 0 := Nat.floor_eq_zero.mpr (lt_of_not_ge hY)
      simp [cutoff, hfloor] at _hr
  have hpatterns (j : ℕ) (D : Finset ℕ) (hD : D ⊆ positivePrimeWindow v j) :
      Tendsto (fun Y => patternMass (cutoff squarefreeSplit Y) (fun _ => (secondaryScale Y)⁻¹)
        (distinguishedFactors v) (positivePrimeWindow v j) D) atTop
        (𝓝 (c * ((∏ p ∈ D, (1 / (p : ℝ))) *
          (∏ p ∈ positivePrimeWindow v j, (1 + 1 / (p : ℝ))⁻¹)))) := by
    simpa only [patternMass_eq_cutoffCount] using hd j D hD
  have hs := few_factors_of_finite_deletion atTop (cutoff squarefreeSplit)
    (fun Y _ => (secondaryScale Y)⁻¹) (distinguishedFactors v) (positivePrimeWindow v)
    c M hmass hc (positivePrimeWindow_pos v) hpatterns
    (squarefreePrimeProbability_sum_atTop _ (positivePrimeWindow_pos v) hrecip)
  simpa only [fewFactorMass_eq_cutoffCount] using hs

/-- An upper bound for the cancellation count obtained from local prime data
and finite-deletion estimates. -/
theorem cancellation_isLittleO {S : Set ℕ} (v : ℕ → ℕ → ℤ) {c : ℝ} (hc : 0 ≤ c)
    (hv : ∀ p, p.Prime → p % 12 = 1 → 0 ≤ v p 1)
    (hS : ∀ n ∈ S, n ∈ commonSupport ∧ valuationSum v n = 0)
    (hd : FiniteDeletionEstimates v c)
    (hrecip : Tendsto (fun j => ∑ p ∈ positivePrimeWindow v j, 1 / (p : ℝ)) atTop atTop) :
    cutoffCount S =o[atTop] secondaryScale := by
  let family : ℕ → Set ℕ := fun s =>
    {r ∈ squarefreeSplit | (distinguishedFactors v r).card ≤ Int.toNat (-valuationSum v s)}
  refine cutoffCount_powerful_cover_isLittleO (family := family) (base := squarefreeSplit)
    ?_ (fun _ _ h => h.1) hd.squarefree_count ?_
  · intro n hn
    obtain ⟨s, r, hsr, hs, hr, hcard⟩ := valuation_zero_cover v hv (hS n hn).1 (hS n hn).2
    exact ⟨s, r, hsr, hs, Nat.one_le_iff_ne_zero.mpr hr.1.ne_zero, hr, hcard⟩
  · intro s _
    exact few_squarefree_factors hc hd hrecip (Int.toNat (-valuationSum v s))

end Eta26Support
