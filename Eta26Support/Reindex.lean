import Eta26Support.Cutoff

/-! # The eta index and its logarithmic scales

The progression starts at 13. Its previous positive member is 1, where the
two normalized CM coefficients agree.
-/

namespace Eta26Support

open Filter Asymptotics Finset
open scoped Topology Classical

/-- Reindex a positive support in the residue class 1 modulo 12 by the eta
coefficient index, including the constant coefficient at index zero. -/
theorem cutoffCount_eta_progression (S : Set ℕ)
    (hres : ∀ u ∈ S, u % 12 = 1) (hone : 1 ∉ S) {X : ℝ} (hX : 0 ≤ X) :
    cutoffCount S (12 * X + 13) =
      (((Finset.range (⌊X⌋₊ + 1)).filter (fun n => 12 * n + 13 ∈ S)).card : ℝ) := by
  have hY : 0 ≤ 12 * X + 13 := by linarith
  unfold cutoffCount
  congr 1
  symm
  apply Finset.card_bij (fun n _ => 12 * n + 13)
  · intro n hn
    obtain ⟨hnX, hnS⟩ := mem_filter.1 hn
    have hn' := (Nat.le_floor_iff hX).1 (Nat.lt_succ_iff.1 (mem_range.1 hnX))
    exact (mem_cutoff hY).2 ⟨by omega, by push_cast; linarith, hnS⟩
  · intro n _ m _ he
    omega
  · intro u hu
    obtain ⟨_, huX, huS⟩ := (mem_cutoff hY).1 hu
    have hmod := hres u huS
    have hu1 : u ≠ 1 := fun h => hone (h ▸ huS)
    let n := (u - 13) / 12
    have hn : 12 * n + 13 = u := by dsimp [n]; omega
    have hXn : (n : ℝ) ≤ X := by
      rw [← hn] at huX
      push_cast at huX
      linarith
    exact ⟨n, mem_filter.2 ⟨mem_range.2 (Nat.lt_succ_of_le (Nat.le_floor hXn)), hn ▸ huS⟩, hn⟩

/-- Serre's coefficient identity turns the reindexed support into the genuine
eta support. The scalar and the two normalized coefficients are explicit inputs. -/
theorem cutoffCount_eta_coefficients {K : Type*} [Field K]
    (E G a : ℕ → K) (c : K) (hc : c ≠ 0) (h1 : E 1 = G 1)
    (hcm : ∀ n, c * a n = E (12 * n + 13) - G (12 * n + 13))
    {X : ℝ} (hX : 0 ≤ X) :
    cutoffCount {u | u % 12 = 1 ∧ E u ≠ G u} (12 * X + 13) =
      (((Finset.range (⌊X⌋₊ + 1)).filter (fun n => a n ≠ 0)).card : ℝ) := by
  rw [cutoffCount_eta_progression _ (fun _ h => h.1) (fun h => h.2 h1) hX]
  congr 2
  ext n
  simp only [mem_filter, Set.mem_setOf_eq]
  have hmod : (12 * n + 13) % 12 = 1 := by omega
  rw [and_iff_right hmod, ← sub_ne_zero, ← hcm, mul_ne_zero_iff, and_iff_right hc]

private theorem reciprocal_power_shift {A L k : ℝ} (hL : 1 ≤ L) (hLA : L ≤ A)
    (hk : 0 ≤ k) (hk' : k ≤ 1) :
    0 ≤ 1 / L ^ k - 1 / A ^ k ∧ 1 / L ^ k - 1 / A ^ k ≤ (A - L) / L := by
  have hL0 : 0 < L := by linarith
  have hA0 := hL0.trans_le hLA
  have hLk := Real.rpow_pos_of_pos hL0 k
  have hAk := Real.rpow_pos_of_pos hA0 k
  have hmono := Real.rpow_le_rpow hL0.le hLA hk
  have hA1 : 1 ≤ A ^ k := Real.one_le_rpow (hL.trans hLA) hk
  have hratio : (A / L) ^ k ≤ A / L :=
    Real.rpow_le_self_of_one_le ((one_le_div hL0).2 hLA) hk'
  rw [Real.div_rpow hA0.le hL0.le] at hratio
  constructor
  · exact sub_nonneg.2 (one_div_le_one_div_of_le hLk hmono)
  · calc
      _ = (A ^ k / L ^ k - 1) / A ^ k := by field_simp
      _ ≤ A ^ k / L ^ k - 1 := div_le_self (by apply sub_nonneg.2; exact (one_le_div hLk).2 hmono) hA1
      _ ≤ A / L - 1 := by linarith
      _ = _ := by field_simp

/-- Changing the index from X to 12X+13 and removing the regularizing 1 in
the logarithm costs little-o of the second term for every exponent in [0,1]. -/
theorem eta_log_scale_reindex (k : ℝ) (hk : 0 ≤ k) (hk' : k ≤ 1) :
    (fun X : ℝ => (12 * X + 13) / (1 + Real.log (12 * X + 13)) ^ k -
      12 * (X / (Real.log X) ^ k)) =o[atTop]
      (fun X : ℝ => X / (Real.log X) ^ (3 / 4 : ℝ)) := by
  have hO : (fun X : ℝ => (12 * X + 13) / (1 + Real.log (12 * X + 13)) ^ k -
      12 * (X / (Real.log X) ^ k)) =O[atTop] (fun X => X / Real.log X) := by
    apply IsBigO.of_bound 325
    filter_upwards [eventually_ge_atTop (1 : ℝ), Real.tendsto_log_atTop.eventually_ge_atTop 1]
      with X hX hL
    let L := Real.log X
    let A := 1 + Real.log (12 * X + 13)
    change 1 ≤ L at hL
    have hX0 : 0 < X := by linarith
    have hL0 : 0 < L := by linarith
    have hLA : L ≤ A := by
      dsimp [L, A]
      linarith [Real.log_le_log hX0 (show X ≤ 12 * X + 13 by linarith)]
    have hAL : A - L ≤ 26 := by
      have he := Real.log_le_log (show 0 < 12 * X + 13 by linarith)
        (show 12 * X + 13 ≤ 25 * X by linarith)
      rw [Real.log_mul (by norm_num) hX0.ne'] at he
      dsimp [A, L]
      linarith [Real.log_le_sub_one_of_pos (show 0 < (25 : ℝ) by norm_num)]
    have hAk : 1 ≤ A ^ k := Real.one_le_rpow (hL.trans hLA) hk
    have hmain : 1 ≤ X / L := (one_le_div hL0).2 (by
      dsimp [L]; linarith [Real.log_le_sub_one_of_pos hX0])
    obtain ⟨hpos, hdiff⟩ := reciprocal_power_shift hL hLA hk hk'
    have hd : 1 / L ^ k - 1 / A ^ k ≤ 26 / L :=
      hdiff.trans (div_le_div_of_nonneg_right hAL hL0.le)
    have h13 : 0 ≤ 13 / A ^ k := div_nonneg (by norm_num) (by linarith)
    have h13' : 13 / A ^ k ≤ 13 := div_le_self (by norm_num) hAk
    change ‖(12 * X + 13) / A ^ k - 12 * (X / L ^ k)‖ ≤ 325 * ‖X / L‖
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hX0.le hL0.le), abs_le]
    have hid : (12 * X + 13) / A ^ k - 12 * (X / L ^ k) =
        13 / A ^ k - 12 * X * (1 / L ^ k - 1 / A ^ k) := by ring
    rw [hid]
    have hbound := mul_le_mul_of_nonneg_left hd (show 0 ≤ 12 * X by positivity)
    have hb : 12 * X * (26 / L) = 312 * (X / L) := by ring
    rw [hb] at hbound
    have hn := mul_nonneg (show 0 ≤ 12 * X by positivity) hpos
    constructor <;> linarith
  apply hO.trans_isLittleO
  apply isLittleO_of_tendsto'
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with X hX
    have h := div_ne_zero (show X ≠ 0 by linarith)
      (Real.rpow_pos_of_pos (Real.log_pos hX) (3 / 4 : ℝ)).ne'
    exact fun hz => (h hz).elim
  · apply ((tendsto_rpow_neg_atTop (show 0 < (1 / 4 : ℝ) by norm_num)).comp
      Real.tendsto_log_atTop).congr'
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with X hX
    dsimp
    have hx0 : X ≠ 0 := by linarith
    have hL := Real.log_pos hX
    rw [show -(1 / 4 : ℝ) = 3 / 4 - 1 by norm_num, Real.rpow_sub_one hL.ne']
    field_simp
    ring

/-- A two-term estimate in the norm index gives the eta-index estimate with
both coefficients multiplied by 12 and the unregularized logarithm. -/
theorem eta_expansion_reindex (H : ℝ → ℝ) (c b : ℝ)
    (h : (fun Y => H Y - (c * primaryScale Y - b * secondaryScale Y))
      =o[atTop] secondaryScale) :
    (fun X : ℝ => H (12 * X + 13) -
      ((12 * c) * (X / (Real.log X) ^ (1 / 2 : ℝ)) -
       (12 * b) * (X / (Real.log X) ^ (3 / 4 : ℝ)))) =o[atTop]
      (fun X : ℝ => X / (Real.log X) ^ (3 / 4 : ℝ)) := by
  let s (X : ℝ) := 12 * X + 13
  let P (X : ℝ) := X / (Real.log X) ^ (1 / 2 : ℝ)
  let Q (X : ℝ) := X / (Real.log X) ^ (3 / 4 : ℝ)
  have hs : Tendsto s atTop atTop := by
    apply tendsto_atTop_atTop.2
    intro y
    exact ⟨(y - 13) / 12, fun x hx => by dsimp [s]; linarith⟩
  have hp : (fun X => primaryScale (s X) - 12 * P X) =o[atTop] Q :=
    eta_log_scale_reindex (1 / 2) (by norm_num) (by norm_num)
  have hq : (fun X => secondaryScale (s X) - 12 * Q X) =o[atTop] Q :=
    eta_log_scale_reindex (3 / 4) (by norm_num) (by norm_num)
  have hbound : (secondaryScale ∘ s) =O[atTop] Q := by
    convert hq.isBigO.add ((isBigO_refl Q atTop).const_mul_left 12) using 1
    funext X
    exact (sub_add_cancel _ _).symm
  have herr := (h.comp_tendsto hs).trans_isBigO hbound
  convert (herr.add (hp.const_mul_left c)).sub (hq.const_mul_left b) using 1
  funext X
  change H (s X) - (12 * c * P X - 12 * b * Q X) =
    (H (s X) - (c * primaryScale (s X) - b * secondaryScale (s X)) +
    c * (primaryScale (s X) - 12 * P X)) - b * (secondaryScale (s X) - 12 * Q X)
  ring

end Eta26Support
