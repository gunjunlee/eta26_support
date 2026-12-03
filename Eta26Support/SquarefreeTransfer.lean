import Eta26Support.MobiusSquarefree

/-! A summable Möbius transform of the common-support asymptotic. -/

open Filter Asymptotics
open scoped BigOperators Topology

namespace Eta26Support

private noncomputable def moebiusAwaySix (d : ℕ) : ℝ :=
  if d.Coprime 6 then (ArithmeticFunction.moebius d : ℝ) else 0

@[simp] private theorem moebiusAwaySix_zero : moebiusAwaySix 0 = 0 := by
  rw [moebiusAwaySix, if_neg (by decide)]

private theorem norm_moebiusAwaySix_le_one (d : ℕ) : ‖moebiusAwaySix d‖ ≤ 1 := by
  unfold moebiusAwaySix
  split
  · rw [Real.norm_eq_abs, ← Int.cast_abs]
    exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d))
  · simp

/-- The correction from the common support to its squarefree split subset. -/
noncomputable def squarefreeCorrection : ℝ := ∑' d : ℕ, moebiusAwaySix d / (d : ℝ)^2

open scoped LSeries.notation

/-- At exponent two the Möbius correction away from two and three is
the reciprocal of the zeta value with those two Euler factors removed. -/
theorem squarefreeCorrection_eq : squarefreeCorrection = 9 / Real.pi^2 := by
  let χ := (1 : DirichletCharacter ℂ 6)
  have hs : (1 : ℝ) < (2 : ℂ).re := by norm_num
  have hprincipal : LSeries ↗χ (2 : ℂ) = ((Real.pi^2 / 9 : ℝ) : ℂ) := by
    dsimp [χ]
    rw [← DirichletCharacter.changeLevel_one (R := ℂ) (one_dvd 6),
      DirichletCharacter.LSeries_changeLevel _ _ hs]
    have h6 : (6 : ℕ).primeFactors = {2, 3} := by
      rw [show (6 : ℕ) = 2 * 3 by decide, Nat.primeFactors_mul (by decide) (by decide),
        (by decide : Nat.Prime 2).primeFactors, (by decide : Nat.Prime 3).primeFactors]
      rfl
    rw [h6, Finset.prod_pair (by decide : (2 : ℕ) ≠ 3)]
    rw [DirichletCharacter.modOne_eq_one, LSeries_one_eq_riemannZeta hs, riemannZeta_two]
    simp only [MulChar.one_apply (isUnit_of_subsingleton _), one_mul, Complex.cpow_neg,
      Complex.cpow_two, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_ofNat]
    ring_nf
  have hmu : (squarefreeCorrection : ℂ) =
      LSeries (↗χ * ↗ArithmeticFunction.moebius) (2 : ℂ) := by
    rw [squarefreeCorrection, Complex.ofReal_tsum, LSeries]
    apply tsum_congr
    intro d
    by_cases hd : d = 0
    · simp [hd]
    · rw [LSeries.term_of_ne_zero hd, Complex.cpow_two]
      by_cases hdc : d.Coprime 6
      · have hu := (ZMod.isUnit_iff_coprime d 6).mpr hdc
        rw [moebiusAwaySix, if_pos hdc]
        simp [χ, MulChar.one_apply hu, Complex.ofReal_div]
      · have hu : ¬ IsUnit (d : ZMod 6) := fun h => hdc ((ZMod.isUnit_iff_coprime d 6).mp h)
        rw [moebiusAwaySix, if_neg hdc]
        simp [χ, MulChar.map_nonunit _ hu, Complex.ofReal_div]
  have h := DirichletCharacter.LSeries.mul_mu_eq_one χ hs
  rw [hprincipal, ← hmu] at h
  have hreal : (Real.pi^2 / 9) * squarefreeCorrection = 1 := by exact_mod_cast h
  apply (eq_div_iff (pow_ne_zero _ Real.pi_ne_zero)).2
  nlinarith

/-- The exact Möbius transform transfers the common-support count to a
limit for its squarefree split subset. The normalized summands are dominated
by a multiple of the convergent series of `d ^ (-3/2)`. -/
theorem squarefree_limit_of_common_limit {b : ℝ}
    (hB : Tendsto (fun Y => cutoffCount commonSupport Y / secondaryScale Y) atTop (𝓝 b)) :
    Tendsto (fun Y => cutoffCount squarefreeSplit Y / secondaryScale Y)
      atTop (𝓝 (b * squarefreeCorrection)) := by
  classical
  obtain ⟨M, hM, hbound⟩ := cutoffCount_uniform_bound hB
  let term (Y : ℝ) (d : ℕ) : ℝ :=
    moebiusAwaySix d * (cutoffCount commonSupport (Y / (d : ℝ)^2) / secondaryScale Y)
  let majorant (d : ℕ) : ℝ := (M * 3) * (d : ℝ) ^ (-(3/2 : ℝ))
  have hsum : Summable majorant :=
    (Real.summable_nat_rpow.mpr (by norm_num : -(3/2 : ℝ) < -1)).mul_left _
  have hdom (Y : ℝ) (hY : 1 ≤ Y) (d : ℕ) : ‖term Y d‖ ≤ majorant d := by
    have hmajor : 0 ≤ majorant d := by dsimp [majorant]; positivity
    by_cases hd : d = 0
    · subst d; simpa [term] using hmajor
    · have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hd)
      have hde : (1 : ℝ) ≤ (d : ℝ)^2 := by nlinarith
      have hde0 : (0 : ℝ) < (d : ℝ)^2 := by linarith
      by_cases hy : (d : ℝ)^2 ≤ Y
      · have hw : 1 ≤ Y / (d : ℝ)^2 := (le_div_iff₀ hde0).2 (by simpa using hy)
        have hpow : ((d : ℝ)^2)^(-(3/4 : ℝ)) = (d : ℝ)^(-(3/2 : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
          norm_num
        unfold term
        rw [norm_mul, Real.norm_of_nonneg
          (div_nonneg (cutoffCount_nonneg _ _) (secondaryScale_pos hY).le)]
        calc
          _ ≤ cutoffCount commonSupport (Y / (d : ℝ)^2) / secondaryScale Y :=
            mul_le_of_le_one_left
              (div_nonneg (cutoffCount_nonneg _ _) (secondaryScale_pos hY).le)
              (norm_moebiusAwaySix_le_one d)
          _ ≤ (M * secondaryScale (Y / (d : ℝ)^2)) / secondaryScale Y :=
            div_le_div_of_nonneg_right (hbound _ hw) (secondaryScale_pos hY).le
          _ = M * (secondaryScale (Y / (d : ℝ)^2) / secondaryScale Y) :=
            mul_div_assoc ..
          _ ≤ majorant d := by
            unfold majorant
            rw [mul_assoc, ← hpow]
            exact mul_le_mul_of_nonneg_left (secondaryScale_div_bound hde hy) hM
      · have hz : Y / (d : ℝ)^2 < 1 := (div_lt_iff₀ hde0).2 (by simpa using lt_of_not_ge hy)
        simp [term, cutoffCount_of_lt_one _ hz, hmajor]
  have hlim (d : ℕ) : Tendsto (fun Y => term Y d) atTop
      (𝓝 (b * (moebiusAwaySix d / (d : ℝ)^2))) := by
    by_cases hd : d = 0
    · subst d
      simp [term]
    · have hd0 : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero hd
      have hde0 : (0 : ℝ) < (d : ℝ)^2 := sq_pos_of_pos hd0
      have hin : Tendsto (fun Y : ℝ => Y / (d : ℝ)^2) atTop atTop :=
        tendsto_id.atTop_div_const hde0
      have ht := ((hB.comp hin).mul (secondaryScale_div_tendsto hde0)).const_mul (moebiusAwaySix d)
      have hconst : moebiusAwaySix d * (b * (1 / (d : ℝ)^2)) =
          b * (moebiusAwaySix d / (d : ℝ)^2) := by ring
      rw [hconst] at ht
      apply ht.congr'
      filter_upwards [eventually_ge_atTop (max 1 ((d : ℝ)^2))] with Y hY
      have hw : 1 ≤ Y / (d : ℝ)^2 :=
        (le_div_iff₀ hde0).2 (by simpa using (le_max_right _ _).trans hY)
      dsimp [term]
      field_simp [(secondaryScale_pos hw).ne']
  have htotal : Tendsto (fun Y => ∑' d, term Y d) atTop (𝓝 (b * squarefreeCorrection)) := by
    unfold squarefreeCorrection
    rw [← tsum_mul_left]
    exact tendsto_tsum_of_dominated_convergence hsum hlim
      ((eventually_ge_atTop (1 : ℝ)).mono (fun Y hY d => hdom Y hY d))
  apply htotal.congr'
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with Y hY
  have hz (d : ℕ) (hd : d ∉ Finset.Icc 1 ⌊Y⌋₊) : term Y d = 0 := by
    by_cases hd0 : d = 0
    · simp [term, hd0]
    · have hd1 : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr hd0
      have hy : Y < d := by
        by_cases hn : (d : ℝ) ≤ Y
        · exact (hd (Finset.mem_Icc.mpr ⟨hd1, Nat.le_floor hn⟩)).elim
        · exact lt_of_not_ge hn
      have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd1
      have hdpos : (0 : ℝ) < (d : ℝ)^2 := by nlinarith
      have hdy : Y / (d : ℝ)^2 < 1 :=
        (div_lt_iff₀ hdpos).2 (by nlinarith)
      simp [term, cutoffCount_of_lt_one _ hdy]
  rw [tsum_eq_sum hz, cutoffCount_squarefreeSplit_moebius Y hY, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro d _
  by_cases hd : d.Coprime 6
  · simp only [term, moebiusAwaySix, if_pos hd, mul_div_assoc]
  · simp only [term, moebiusAwaySix, if_neg hd, zero_mul, zero_div]

/-- A single norm count supplies the unrestricted squarefree split limit.
The multiplier is the inverse principal L-value at two. -/
theorem squarefree_limit_from_common_count {b : ℝ}
    (hB : (fun Y => cutoffCount commonSupport Y - b * secondaryScale Y) =O[atTop]
      logarithmicScale (7/4 : ℝ)) :
    Tendsto (fun Y => cutoffCount squarefreeSplit Y / secondaryScale Y)
      atTop (𝓝 (b * (9 / Real.pi^2))) := by
  have herr := (hB.trans_isLittleO
    (logarithmicScale_isLittleO (by norm_num : (3/4 : ℝ) < 7/4))).tendsto_div_nhds_zero
  have hsum : Tendsto (fun Y => (cutoffCount commonSupport Y - b * secondaryScale Y) /
      secondaryScale Y + b) atTop (𝓝 b) := by
    simpa only [zero_add] using herr.add_const b
  have hlim : Tendsto (fun Y => cutoffCount commonSupport Y / secondaryScale Y) atTop (𝓝 b) := by
    apply hsum.congr'
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with Y hY
    rw [sub_div, mul_div_cancel_right₀ _ (secondaryScale_pos hY).ne', sub_add_cancel]
  simpa only [squarefreeCorrection_eq] using squarefree_limit_of_common_limit hlim

end Eta26Support
