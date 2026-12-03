import Mathlib

/-! Logarithmic scales and uniform bounds for shifted counting functions. -/

open Filter Asymptotics
open scoped Topology

namespace Eta26Support

/-- The leading logarithmic counting scale. -/
noncomputable def primaryScale (Y : ℝ) : ℝ :=
  Y / (1 + Real.log Y) ^ (1 / 2 : ℝ)

/-- The smaller counting scale, regularized at the bottom of the range. -/
noncomputable def secondaryScale (Y : ℝ) : ℝ :=
  Y / (1 + Real.log Y) ^ (3 / 4 : ℝ)

theorem secondaryScale_pos {Y : ℝ} (hY : 1 ≤ Y) : 0 < secondaryScale Y := by
  unfold secondaryScale
  exact div_pos (by linarith) (Real.rpow_pos_of_pos (by linarith [Real.log_nonneg hY]) _)

/-- A family of comparison scales for the errors in the norm counts. -/
noncomputable def logarithmicScale (k Y : ℝ) : ℝ := Y / (1 + Real.log Y)^k

theorem logarithmicScale_isLittleO {a b : ℝ} (hab : b < a) :
    logarithmicScale a =o[atTop] logarithmicScale b := by
  have hlog : Tendsto (fun Y : ℝ => 1 + Real.log Y) atTop atTop :=
    tendsto_atTop_mono (fun Y => by linarith) Real.tendsto_log_atTop
  have ht : Tendsto (fun Y : ℝ => (1 + Real.log Y)^(b - a)) atTop (𝓝 0) := by
    simpa only [neg_sub] using (tendsto_rpow_neg_atTop (sub_pos.mpr hab)).comp hlog
  have hpos (Y : ℝ) (hY : 1 ≤ Y) : 0 < 1 + Real.log Y := by
    linarith [Real.log_nonneg hY]
  apply isLittleO_of_tendsto'
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with Y hY hzero
    exact ((div_pos (by linarith : 0 < Y) (Real.rpow_pos_of_pos (hpos Y hY) b)).ne' hzero).elim
  · apply ht.congr'
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with Y hY
    have hb := (Real.rpow_pos_of_pos (hpos Y hY) b).ne'
    have ha := (Real.rpow_pos_of_pos (hpos Y hY) a).ne'
    unfold logarithmicScale
    rw [Real.rpow_sub (hpos Y hY)]
    field_simp [ha, hb, (by linarith : Y ≠ 0)]
    ring

/-- Count positive integers in a set that are at most the real cutoff. -/
noncomputable def cutoff (S : Set ℕ) (Y : ℝ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 ⌊Y⌋₊).filter (· ∈ S)

noncomputable def cutoffCount (S : Set ℕ) (Y : ℝ) : ℝ := (cutoff S Y).card

@[simp] theorem mem_cutoff {S : Set ℕ} {Y : ℝ} {n : ℕ} (hY : 0 ≤ Y) :
    n ∈ cutoff S Y ↔ 1 ≤ n ∧ (n : ℝ) ≤ Y ∧ n ∈ S := by
  classical
  simp [cutoff, Nat.le_floor_iff hY, and_assoc]

theorem cutoffCount_nonneg (S : Set ℕ) (Y : ℝ) : 0 ≤ cutoffCount S Y := by
  unfold cutoffCount
  positivity

theorem cutoffCount_of_lt_one (S : Set ℕ) {Y : ℝ} (hY : Y < 1) :
    cutoffCount S Y = 0 := by
  have hfloor : ⌊Y⌋₊ = 0 := Nat.floor_eq_zero.mpr hY
  simp [cutoffCount, cutoff, hfloor]

theorem cutoffCount_mono {S T : Set ℕ} (hST : S ⊆ T) (Y : ℝ) :
    cutoffCount S Y ≤ cutoffCount T Y := by
  classical
  unfold cutoffCount cutoff
  exact_mod_cast Finset.card_le_card (Finset.monotone_filter_right _ hST)

private theorem cutoffCount_le (S : Set ℕ) {Y : ℝ} (hY : 0 ≤ Y) :
    cutoffCount S Y ≤ Y := by
  classical
  have hcard : (cutoff S Y).card ≤ ⌊Y⌋₊ := by
    calc
      _ ≤ (Finset.Icc 1 ⌊Y⌋₊).card := Finset.card_filter_le _ _
      _ = ⌊Y⌋₊ := by simp
  exact (Nat.cast_le.mpr hcard).trans (Nat.floor_le hY)

private theorem secondaryScale_div_formula {s Y : ℝ} (hs : 0 < s)
    (hY : 1 ≤ Y) (hW : 1 ≤ Y / s) :
    secondaryScale (Y / s) / secondaryScale Y =
      ((1 + Real.log Y) / (1 + Real.log (Y / s))) ^ (3 / 4 : ℝ) / s := by
  have hA : 0 < 1 + Real.log Y := by linarith [Real.log_nonneg hY]
  have hB : 0 < 1 + Real.log (Y / s) := by linarith [Real.log_nonneg hW]
  unfold secondaryScale
  rw [Real.div_rpow hA.le hB.le]
  field_simp [hs.ne', (by linarith : Y ≠ 0), (Real.rpow_pos_of_pos hA (3 / 4 : ℝ)).ne',
    (Real.rpow_pos_of_pos hB (3 / 4 : ℝ)).ne']
  ring

/-- A fixed dilation of the cutoff changes the secondary scale by its reciprocal. -/
theorem secondaryScale_div_tendsto {s : ℝ} (hs : 0 < s) :
    Tendsto (fun Y : ℝ => secondaryScale (Y / s) / secondaryScale Y) atTop (𝓝 (1 / s)) := by
  have hlog : Tendsto (fun Y : ℝ => Real.log (Y / s)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_id.atTop_div_const hs)
  have hden : Tendsto (fun Y : ℝ => 1 + Real.log (Y / s)) atTop atTop :=
    tendsto_atTop_mono (fun Y => le_add_of_nonneg_left (by norm_num)) hlog
  have hsmall : Tendsto (fun Y : ℝ => Real.log s / (1 + Real.log (Y / s))) atTop (𝓝 0) :=
    Tendsto.div_atTop tendsto_const_nhds hden
  have hratio : Tendsto (fun Y : ℝ => (1 + Real.log Y) / (1 + Real.log (Y / s))) atTop (𝓝 1) := by
    have h : Tendsto (fun Y => 1 + Real.log s / (1 + Real.log (Y / s))) atTop (𝓝 (1 : ℝ)) := by
      simpa using tendsto_const_nhds.add hsmall
    apply h.congr'
    filter_upwards [eventually_ge_atTop (max 1 s)] with Y hY
    have hY₁ : 1 ≤ Y := (le_max_left _ _).trans hY
    have hW : 1 ≤ Y / s := (le_div_iff₀ hs).2 (by simpa using (le_max_right _ _).trans hY)
    have hpos : 1 + Real.log (Y / s) ≠ 0 := by linarith [Real.log_nonneg hW]
    rw [Real.log_div (by linarith : Y ≠ 0) hs.ne'] at hpos ⊢
    field_simp [hpos]
    ring
  have hp := (hratio.rpow_const (p := (3 / 4 : ℝ)) (Or.inr (by norm_num))).div_const s
  simp only [Real.one_rpow] at hp
  apply hp.congr'
  filter_upwards [eventually_ge_atTop (max 1 s)] with Y hY
  exact (secondaryScale_div_formula hs ((le_max_left _ _).trans hY)
    ((le_div_iff₀ hs).2 (by simpa using (le_max_right _ _).trans hY))).symm

/-- The quotient of the two logarithmic scales has a summable majorant when
restricted to powerful divisors. The bound is uniform in the large cutoff. -/
theorem secondaryScale_div_bound {Y s : ℝ} (hs : 1 ≤ s) (hYs : s ≤ Y) :
    secondaryScale (Y / s) / secondaryScale Y ≤ 3 * s ^ (-(3 / 4 : ℝ)) := by
  have hs0 : 0 < s := by linarith
  have hY : 1 ≤ Y := hs.trans hYs
  have hY0 : 0 < Y := by linarith
  have hW : 1 ≤ Y / s := (le_div_iff₀ hs0).2 (by simpa using hYs)
  have hA : 0 < 1 + Real.log Y := by linarith [Real.log_nonneg hY]
  have hB : 1 ≤ 1 + Real.log (Y / s) := by linarith [Real.log_nonneg hW]
  have hB0 : 0 < 1 + Real.log (Y / s) := by linarith
  have hslog : 0 ≤ Real.log s := Real.log_nonneg hs
  have hratio : (1 + Real.log Y) / (1 + Real.log (Y / s)) ≤ 1 + Real.log s := by
    apply (div_le_iff₀ hB0).2
    rw [Real.log_div hY0.ne' hs0.ne']
    have h := mul_nonneg hslog (sub_nonneg.mpr hB)
    rw [Real.log_div hY0.ne' hs0.ne'] at h
    nlinarith
  have hl : 1 + Real.log s ≤ 3 * s ^ (1 / 3 : ℝ) := by
    have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hs0 (1 / 3 : ℝ))
    rw [Real.log_rpow hs0] at h
    linarith
  rw [secondaryScale_div_formula hs0 hY hW]
  calc
    _ ≤ (3 * s ^ (1 / 3 : ℝ)) ^ (3 / 4 : ℝ) / s :=
      div_le_div_of_nonneg_right (Real.rpow_le_rpow (div_nonneg hA.le hB0.le)
        (hratio.trans hl) (by norm_num)) hs0.le
    _ = (3 : ℝ) ^ (3 / 4 : ℝ) * s ^ (-(3 / 4 : ℝ)) := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3) (Real.rpow_nonneg hs0.le _),
        ← Real.rpow_mul hs0.le, mul_div_assoc, ← Real.rpow_sub_one hs0.ne']
      congr 2
      norm_num
    _ ≤ _ := by
      gcongr
      exact Real.rpow_le_self_of_one_le (by norm_num) (by norm_num)

/-- A limit for the normalized count yields a uniform bound at every cutoff
at least one, including the bounded interval before the limiting estimate. -/
theorem cutoffCount_uniform_bound {S : Set ℕ} {c : ℝ}
    (h : Tendsto (fun Y => cutoffCount S Y / secondaryScale Y) atTop (𝓝 c)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ Y ≥ 1, cutoffCount S Y ≤ M * secondaryScale Y := by
  have hev : ∀ᶠ Y : ℝ in atTop, cutoffCount S Y / secondaryScale Y < c + 1 :=
    h.eventually (Iio_mem_nhds (by linarith))
  obtain ⟨T, hT⟩ := eventually_atTop.1 hev
  let U := max T 1
  have hU : 1 ≤ U := le_max_right _ _
  let D := (1 + Real.log U) ^ (3 / 4 : ℝ)
  have hD : 0 < D := Real.rpow_pos_of_pos (by linarith [Real.log_nonneg hU]) _
  refine ⟨max (c+1) (U * D), le_trans (mul_nonneg (by linarith) hD.le) (le_max_right _ _), ?_⟩
  intro Y hY
  have hY0 : 0 ≤ Y := by linarith
  have hsc := secondaryScale_pos hY
  by_cases hlarge : U ≤ Y
  · exact le_trans ((div_le_iff₀ hsc).1 (hT Y ((le_max_left _ _).trans hlarge)).le)
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hsc.le)
  · have hyu : Y ≤ U := le_of_not_ge hlarge
    have hlog : 1 + Real.log Y ≤ 1 + Real.log U :=
      add_le_add_left (Real.log_le_log (by linarith) hyu) _
    have hdY : 0 < (1 + Real.log Y) ^ (3 / 4 : ℝ) :=
      Real.rpow_pos_of_pos (by linarith [Real.log_nonneg hY]) _
    have hden : (1 + Real.log Y) ^ (3 / 4 : ℝ) ≤ D :=
      Real.rpow_le_rpow (by linarith [Real.log_nonneg hY]) hlog (by norm_num)
    have hw : 1 / D ≤ secondaryScale Y := by
      unfold secondaryScale
      exact (div_le_div_iff₀ hD hdY).2 (by nlinarith [mul_nonneg hD.le (sub_nonneg.mpr hY)])
    calc
      cutoffCount S Y ≤ U := (cutoffCount_le _ hY0).trans hyu
      _ = (U * D) * (1 / D) := by field_simp
      _ ≤ (U * D) * secondaryScale Y := mul_le_mul_of_nonneg_left hw (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hsc.le

end Eta26Support
