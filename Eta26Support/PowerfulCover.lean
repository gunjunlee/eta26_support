import Eta26Support.Cutoff
import Eta26Support.Squarefull
import Mathlib.Analysis.Normed.Group.Tannery

/-! Summation over powerful parts in the cancellation count. -/

open Filter Asymptotics
open scoped BigOperators Topology

namespace Eta26Support

private theorem cutoffCount_le_sum_powerful {S : Set ℕ} {family : ℕ → Set ℕ}
    (hcover : ∀ n ∈ S, ∃ s r, n = s * r ∧ Squarefull s ∧ 1 ≤ r ∧ r ∈ family s)
    {Y : ℝ} (hY : 1 ≤ Y) :
    cutoffCount S Y ≤
      ∑ s ∈ cutoff {s | Squarefull s} Y, cutoffCount (family s) (Y / s) := by
  classical
  let cores := cutoff {s | Squarefull s} Y
  let pairs := cores.sigma (fun s => cutoff (family s) (Y / s))
  let product : (Σ _ : ℕ, ℕ) → ℕ := fun x => x.1 * x.2
  have hsub : cutoff S Y ⊆ pairs.image product := by
    intro n hn
    obtain ⟨_, hnY, hnS⟩ := (mem_cutoff (by linarith : 0 ≤ Y)).1 hn
    obtain ⟨s, r, hsr, hs, hr, hrF⟩ := hcover n hnS
    have hs1 : 1 ≤ s := Nat.one_le_iff_ne_zero.mpr hs.1
    have hs0 : (0 : ℝ) < s := by exact_mod_cast (Nat.pos_of_ne_zero hs.1)
    have hsrY : (s : ℝ) * r ≤ Y := by simpa [hsr] using hnY
    have hrs : (r : ℝ) ≤ Y / s := (le_div_iff₀ hs0).2 (by simpa [mul_comm] using hsrY)
    have hle : (s : ℝ) ≤ (s : ℝ) * r := by
      exact_mod_cast Nat.le_mul_of_pos_right s (by omega : 0 < r)
    have hsY : (s : ℝ) ≤ Y := hle.trans hsrY
    have hcore : s ∈ cores := (mem_cutoff (by linarith : 0 ≤ Y)).2 ⟨hs1, hsY, hs⟩
    have hslice : r ∈ cutoff (family s) (Y / s) :=
      (mem_cutoff (div_nonneg (by linarith) hs0.le)).2 ⟨hr, hrs, hrF⟩
    exact Finset.mem_image.2 ⟨⟨s,r⟩, Finset.mem_sigma.2 ⟨hcore, hslice⟩, hsr.symm⟩
  have hc : (cutoff S Y).card ≤ pairs.card :=
    (Finset.card_le_card hsub).trans (Finset.card_image_le)
  unfold cutoffCount
  dsimp only [pairs, cores] at hc
  rw [Finset.card_sigma] at hc
  exact_mod_cast hc

/-- A pointwise negligible count remains negligible after summation over
powerful parts. The uniform estimate comes from the single unrestricted
squarefree count, which dominates every restricted slice. -/
theorem cutoffCount_powerful_cover_isLittleO {S base : Set ℕ} {family : ℕ → Set ℕ}
    (hcover : ∀ n ∈ S, ∃ s r, n = s * r ∧ Squarefull s ∧ 1 ≤ r ∧ r ∈ family s)
    (hsub : ∀ s, family s ⊆ base) {c : ℝ}
    (hbase : Tendsto (fun Y => cutoffCount base Y / secondaryScale Y) atTop (𝓝 c))
    (hfixed : ∀ s, Squarefull s →
      Tendsto (fun Y => cutoffCount (family s) Y / secondaryScale Y) atTop (𝓝 0)) :
    cutoffCount S =o[atTop] secondaryScale := by
  classical
  obtain ⟨M, hM, hbound⟩ := cutoffCount_uniform_bound hbase
  let slice (Y : ℝ) (s : ℕ) : ℝ :=
    if Squarefull s then cutoffCount (family s) (Y / s) / secondaryScale Y else 0
  let majorant (s : ℕ) : ℝ :=
    (M * 3) * (if Squarefull s then (s : ℝ) ^ (-(3/4 : ℝ)) else 0)
  have hmajorant : Summable majorant := summable_squarefull_rpow.mul_left _
  have hnonneg (Y : ℝ) (hY : 1 ≤ Y) (s : ℕ) : 0 ≤ slice Y s := by
    unfold slice
    split
    · exact div_nonneg (cutoffCount_nonneg _ _) (secondaryScale_pos hY).le
    · exact le_rfl
  have hdom (Y : ℝ) (hY : 1 ≤ Y) (s : ℕ) : ‖slice Y s‖ ≤ majorant s := by
    rw [Real.norm_of_nonneg (hnonneg Y hY s)]
    unfold slice majorant
    by_cases hs : Squarefull s
    · simp only [if_pos hs]
      have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hs.1)
      have hs0 : 0 < (s : ℝ) := by linarith
      by_cases hy : (s : ℝ) ≤ Y
      · have hYdiv : 1 ≤ Y / s := (le_div_iff₀ hs0).2 (by simpa using hy)
        calc
          _ ≤ (M * secondaryScale (Y / s)) / secondaryScale Y :=
            div_le_div_of_nonneg_right
              ((cutoffCount_mono (hsub s) _).trans (hbound _ hYdiv)) (secondaryScale_pos hY).le
          _ = M * (secondaryScale (Y / s) / secondaryScale Y) := mul_div_assoc ..
          _ ≤ _ := by
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left (secondaryScale_div_bound hs1 hy) hM
      · have hz : Y / s < 1 := (div_lt_iff₀ hs0).2 (by simpa using lt_of_not_ge hy)
        rw [cutoffCount_of_lt_one _ hz, zero_div]
        positivity
    · simp [hs]
  have hlim (s : ℕ) : Tendsto (fun Y => slice Y s) atTop (𝓝 0) := by
    by_cases hs : Squarefull s
    · have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hs.1)
      have hs0 : 0 < (s : ℝ) := by linarith
      have hY : Tendsto (fun Y : ℝ => Y / (s : ℝ)) atTop atTop := tendsto_id.atTop_div_const hs0
      have hlocal := (hfixed s hs).comp hY
      have hupper : Tendsto (fun Y => (cutoffCount (family s) (Y / s) /
          secondaryScale (Y / s)) * (3 * (s : ℝ) ^ (-(3/4 : ℝ)))) atTop (𝓝 0) := by
        simpa using hlocal.mul_const _
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
      · filter_upwards [eventually_ge_atTop (s : ℝ)] with Y hY
        exact hnonneg Y (hs1.trans hY) s
      · filter_upwards [eventually_ge_atTop (s : ℝ)] with Y hY
        have hW : 1 ≤ Y / s := (le_div_iff₀ hs0).2 (by simpa using hY)
        have hW0 := secondaryScale_pos hW
        have hy0 := secondaryScale_pos (hs1.trans hY)
        simp only [slice, if_pos hs]
        calc
          _ = (cutoffCount (family s) (Y / s) / secondaryScale (Y / s)) *
              (secondaryScale (Y / s) / secondaryScale Y) := by field_simp [hW0.ne', hy0.ne']
          _ ≤ _ := mul_le_mul_of_nonneg_left (secondaryScale_div_bound hs1 hY)
            (div_nonneg (cutoffCount_nonneg _ _) hW0.le)
    · simp [slice, hs]
  have hsum : Tendsto (fun Y => ∑' s, slice Y s) atTop (𝓝 0) := by
    simpa using tendsto_tsum_of_dominated_convergence hmajorant hlim
      ((eventually_ge_atTop (1 : ℝ)).mono (fun Y hY s => hdom Y hY s))
  apply isLittleO_of_tendsto'
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with Y hY hz
    exact ((secondaryScale_pos hY).ne' hz).elim
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with Y hY
      exact div_nonneg (cutoffCount_nonneg _ _) (secondaryScale_pos hY).le
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with Y hY
      have hsumY : Summable (slice Y) := Summable.of_norm_bounded majorant hmajorant (hdom Y hY)
      calc
        _ ≤ (∑ s ∈ cutoff {s | Squarefull s} Y, cutoffCount (family s) (Y / s)) /
            secondaryScale Y := div_le_div_of_nonneg_right (cutoffCount_le_sum_powerful hcover hY)
              (secondaryScale_pos hY).le
        _ = ∑ s ∈ cutoff {s | Squarefull s} Y, slice Y s := by
          rw [Finset.sum_div]
          apply Finset.sum_congr rfl
          intro s hs
          have hs' : Squarefull s := ((mem_cutoff (by linarith : 0 ≤ Y)).1 hs).2.2
          simp [slice, hs']
        _ ≤ _ := hsumY.sum_le_tsum _ (fun s _ => hnonneg Y hY s)

end Eta26Support
