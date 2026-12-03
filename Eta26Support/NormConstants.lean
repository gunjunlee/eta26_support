import Mathlib

/-! # Euler products for the three norm densities

The quadratic character of discriminant 12 is summed in consecutive blocks
of length 12 at s = 1. These blocks and the logarithms of all the Euler
products below are absolutely summable.
-/

namespace Eta26Support

open scoped BigOperators

/-- One complete residue period of the real character of discriminant 12 at 1. -/
noncomputable def chiTwelveBlock (n : ℕ) : ℝ :=
  1 / (12 * (n : ℝ) + 1) - 1 / (12 * n + 5) - 1 / (12 * n + 7) + 1 / (12 * n + 11)

/-- The value L(1,χ₁₂), with its natural residue-period grouping. -/
noncomputable def chiTwelveAtOne : ℝ := ∑' n, chiTwelveBlock n

/-- Euler factor product over the primes satisfying the indicated residue condition. -/
noncomputable def normEulerProduct (P : ℕ → Prop) (w : ℝ) : ℝ :=
  ∏' p : {p : ℕ // p.Prime ∧ P p}, (1 - 1 / (p.val : ℝ) ^ 2) ^ (-w)

noncomputable def gaussianNormConstant : ℝ :=
  (1 / Real.sqrt 2) * normEulerProduct (fun p => p % 4 = 3) (1 / 2)

noncomputable def eisensteinNormConstant : ℝ :=
  (1 / (Real.sqrt 2 * (3 : ℝ) ^ (1 / 4 : ℝ))) *
    normEulerProduct (fun p => p % 3 = 2) (1 / 2)

noncomputable def commonNormConstant : ℝ :=
  (1 / Real.Gamma (1 / 4)) *
    ((2 / 3 : ℝ) * (Real.pi / (3 * Real.sqrt 3)) * (Real.pi / 4) * chiTwelveAtOne *
      normEulerProduct (fun p => p % 12 = 5 ∨ p % 12 = 7 ∨ p % 12 = 11) 2) ^ (1 / 4 : ℝ)

private theorem chiTwelveBlock_split (n : ℕ) :
    chiTwelveBlock n = 4 / ((12 * (n : ℝ) + 1) * (12 * n + 5)) -
      4 / ((12 * n + 7) * (12 * n + 11)) := by
  unfold chiTwelveBlock
  field_simp
  ring

theorem chiTwelveBlock_pos (n : ℕ) : 0 < chiTwelveBlock n := by
  rw [chiTwelveBlock_split, sub_pos]
  apply div_lt_div_of_pos_left (by norm_num) (by positivity)
  nlinarith [Nat.cast_nonneg (α := ℝ) n]

theorem chiTwelveBlock_summable : Summable chiTwelveBlock := by
  have hs : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2) := by
    have h := (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).comp_injective
      Nat.succ_injective
    simpa [Function.comp_def] using h
  apply Summable.of_nonneg_of_le (fun n => (chiTwelveBlock_pos n).le) _ (hs.mul_left 4)
  intro n
  rw [chiTwelveBlock_split]
  calc
    _ ≤ 4 / ((12 * (n : ℝ) + 1) * (12 * n + 5)) := sub_le_self _ (by positivity)
    _ ≤ 4 / ((n : ℝ) + 1) ^ 2 := by
      apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
      nlinarith [Nat.cast_nonneg (α := ℝ) n, sq_nonneg (n : ℝ)]
    _ = _ := by ring

theorem chiTwelveAtOne_pos : 0 < chiTwelveAtOne :=
  chiTwelveBlock_summable.tsum_pos (fun n => (chiTwelveBlock_pos n).le) 0 (chiTwelveBlock_pos 0)

private theorem negative_log_bound {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1 / 2) :
    0 ≤ -Real.log (1 - x) ∧ -Real.log (1 - x) ≤ 2 * x := by
  have hy : 0 < 1 - x := by linarith
  refine ⟨neg_nonneg.2 (Real.log_nonpos hy.le (by linarith)), ?_⟩
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hy)
  rw [Real.log_inv] at h
  calc
    _ ≤ (1 - x)⁻¹ - 1 := h
    _ = x / (1 - x) := by field_simp
    _ ≤ x / (1 / 2) := div_le_div_of_nonneg_left hx (by norm_num) (by linarith)
    _ = _ := by ring

private theorem prime_reciprocal_bound {p : ℕ} (hp : p.Prime) :
    1 / (p : ℝ) ^ 2 ≤ 1 / 2 := by
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
  nlinarith [sq_nonneg ((p : ℝ) - 1)]

/-- Absolute summability of the real logarithms of the Euler factors, for
any subset of primes and nonnegative weight. -/
theorem normEulerLog_summable (P : ℕ → Prop) {w : ℝ} (hw : 0 ≤ w) :
    Summable (fun p : {p : ℕ // p.Prime ∧ P p} =>
      Real.log (1 - 1 / (p.val : ℝ) ^ 2) * (-w)) := by
  have hs := (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).subtype
    {p : ℕ | p.Prime ∧ P p}
  apply Summable.of_nonneg_of_le _ _ (hs.mul_left (2 * w))
  · intro p
    have h := (negative_log_bound (by positivity) (prime_reciprocal_bound p.2.1)).1
    nlinarith [mul_nonneg h hw]
  · intro p
    have h := (negative_log_bound (by positivity) (prime_reciprocal_bound p.2.1)).2
    change _ ≤ 2 * w * (1 / (p.val : ℝ) ^ 2)
    nlinarith [mul_le_mul_of_nonneg_right h hw]

/-- The indicated Euler product converges to an exponential of a finite real sum. -/
theorem normEulerFactors_hasProd (P : ℕ → Prop) {w : ℝ} (hw : 0 ≤ w) :
    HasProd (fun p : {p : ℕ // p.Prime ∧ P p} => (1 - 1 / (p.val : ℝ) ^ 2) ^ (-w))
      (Real.exp (∑' p : {p : ℕ // p.Prime ∧ P p}, Real.log (1 - 1 / (p.val : ℝ) ^ 2) * (-w))) := by
  convert (normEulerLog_summable P hw).hasSum.rexp using 1
  funext p
  exact Real.rpow_def_of_pos (by linarith [prime_reciprocal_bound p.2.1]) _

theorem normEulerProduct_pos (P : ℕ → Prop) {w : ℝ} (hw : 0 ≤ w) : 0 < normEulerProduct P w := by
  rw [normEulerProduct, (normEulerFactors_hasProd P hw).tprod_eq]
  exact Real.exp_pos _

theorem gaussianNormConstant_pos : 0 < gaussianNormConstant := by
  unfold gaussianNormConstant
  exact mul_pos (by positivity) (normEulerProduct_pos _ (by norm_num))

theorem eisensteinNormConstant_pos : 0 < eisensteinNormConstant := by
  unfold eisensteinNormConstant
  exact mul_pos (by positivity) (normEulerProduct_pos _ (by norm_num))

theorem commonNormConstant_pos : 0 < commonNormConstant := by
  unfold commonNormConstant
  apply mul_pos (one_div_pos.2 (Real.Gamma_pos_of_pos (by norm_num)))
  apply Real.rpow_pos_of_pos
  apply mul_pos _ (normEulerProduct_pos _ (by norm_num))
  exact mul_pos (by positivity) chiTwelveAtOne_pos

end Eta26Support
