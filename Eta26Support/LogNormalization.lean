import Eta26Support.Cutoff

/-! Transferring estimates stated with ordinary logarithms to the positive
scales used for cutoffs as small as one. -/

open Filter Asymptotics
open scoped Topology

namespace Eta26Support

/-- The scale used in a Selberg–Delange estimate at infinity. -/
noncomputable def unshiftedLogarithmicScale (a Y : ℝ) : ℝ :=
  Y / (Real.log Y)^a

theorem unshiftedLogarithmicScale_isBigO {a : ℝ} (ha : 0 ≤ a) :
    unshiftedLogarithmicScale a =O[atTop] logarithmicScale a := by
  apply IsBigO.of_bound ((2 : ℝ)^a)
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1 : ℝ))] with Y hY hlog
  let L := Real.log Y
  let A := 1 + L
  have hL : 0 < L := by dsimp [L]; linarith
  have hA : 0 < A := by dsimp [A]; linarith
  have hA2 : A ≤ 2 * L := by dsimp [A, L]; linarith
  have hpow := Real.rpow_le_rpow hA.le hA2 ha
  rw [Real.mul_rpow (by norm_num) hL.le] at hpow
  have hY0 : 0 ≤ Y := by linarith
  have hLpow := Real.rpow_pos_of_pos hL a
  have hApow := Real.rpow_pos_of_pos hA a
  change ‖Y / L^a‖ ≤ 2^a * ‖Y / A^a‖
  rw [Real.norm_of_nonneg (div_nonneg hY0 hLpow.le), Real.norm_of_nonneg (div_nonneg hY0 hApow.le),
    ← mul_div_assoc]
  apply (div_le_div_iff₀ hLpow hApow).2
  calc
    Y * A^a ≤ Y * (2^a * L^a) := mul_le_mul_of_nonneg_left hpow hY0
    _ = 2^a * Y * L^a := by ring

/-- Adding one inside the logarithm changes a scale of exponent `a` by
at most the scale of exponent `a+1`, for `0≤a≤1`. -/
theorem unshifted_sub_logarithmicScale_isBigO {a : ℝ} (ha : 0 ≤ a) (ha₁ : a ≤ 1) :
    (fun Y => unshiftedLogarithmicScale a Y - logarithmicScale a Y) =O[atTop]
      logarithmicScale (a + 1) := by
  apply IsBigO.of_bound 2
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1 : ℝ))] with Y hY hlog
  let L := Real.log Y
  let A := 1 + L
  have hL : 0 < L := by dsimp [L]; linarith
  have hLA : L ≤ A := by dsimp [A]; linarith
  have hA := hL.trans_le hLA
  have hA2 : A ≤ 2 * L := by dsimp [A, L]; linarith
  have hY0 : 0 ≤ Y := by linarith
  have hApow := Real.rpow_pos_of_pos hA a
  have hLpow := Real.rpow_pos_of_pos hL a
  have hratio : 1 ≤ A / L := (one_le_div hL).2 hLA
  have hpowLower := Real.one_le_rpow hratio ha
  have hpowUpper := Real.rpow_le_self_of_one_le hratio ha₁
  have hdiff : (A / L)^a - 1 ≤ 2 / A := by
    calc
      _ ≤ A / L - 1 := sub_le_sub_right hpowUpper _
      _ = 1 / L := by dsimp [A]; field_simp [hL.ne']
      _ ≤ 2 / A := (div_le_div_iff₀ hL hA).2 (by simpa using hA2)
  have hrewrite : Y / L^a - Y / A^a = Y / A^a * ((A / L)^a - 1) := by
    rw [Real.div_rpow hA.le hL.le]
    field_simp [hApow.ne', hLpow.ne']
    ring
  change ‖Y / L^a - Y / A^a‖ ≤ 2 * ‖Y / A^(a+1)‖
  rw [hrewrite, Real.norm_of_nonneg (mul_nonneg (div_nonneg hY0 hApow.le) (sub_nonneg.mpr hpowLower)),
    Real.norm_of_nonneg (div_nonneg hY0 (Real.rpow_nonneg hA.le _))]
  calc
    _ ≤ Y / A^a * (2 / A) := mul_le_mul_of_nonneg_left hdiff (div_nonneg hY0 hApow.le)
    _ = _ := by
      rw [Real.rpow_add hA, Real.rpow_one]
      field_simp [hApow.ne', hA.ne']
      ring

/-- A classical count with its unshifted logarithm, expressed at the
regularized scale used by the finite cutoff argument. -/
theorem regularize_count_error {C : ℝ → ℝ} {c a b : ℝ} (ha : 0 ≤ a) (ha₁ : a ≤ 1)
    (hb : 0 ≤ b) (hab : b ≤ a + 1)
    (h : (fun Y => C Y - c * unshiftedLogarithmicScale a Y) =O[atTop]
      unshiftedLogarithmicScale b) :
    (fun Y => C Y - c * logarithmicScale a Y) =O[atTop] logarithmicScale b := by
  have hraw := h.trans (unshiftedLogarithmicScale_isBigO hb)
  have hcompare : logarithmicScale (a+1) =O[atTop] logarithmicScale b := by
    rcases hab.eq_or_lt with heq | hlt
    · rw [heq]; exact isBigO_refl _ _
    · exact (logarithmicScale_isLittleO hlt).isBigO
  have hshift := ((unshifted_sub_logarithmicScale_isBigO ha ha₁).trans hcompare).const_mul_left c
  convert hraw.add hshift using 1
  funext Y
  dsimp
  ring

end Eta26Support
