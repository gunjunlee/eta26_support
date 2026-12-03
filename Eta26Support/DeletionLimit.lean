import Eta26Support.Cutoff

/-! One-prime deletion for a squarefree counting function. -/

namespace Eta26Support

open Filter
open scoped Topology

/-- A bounded nonnegative error with an eventually contracting shifted
recurrence and a vanishing inhomogeneous term tends to zero. -/
private theorem shifted_contraction (e h shift : ℝ → ℝ) (ρ M : ℝ)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (he : ∀ Y, 0 ≤ e Y)
    (hbound : ∀ᶠ Y in atTop, e Y ≤ M)
    (hshift : Tendsto shift atTop atTop) (hh : Tendsto h atTop (𝓝 0))
    (hstep : ∀ᶠ Y in atTop, e Y ≤ h Y + ρ * e (shift Y)) :
    Tendsto e atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have herr : ∀ᶠ Y in atTop, h Y < (1-ρ)*(ε/2) :=
    hh.eventually_lt_const (mul_pos (sub_pos.mpr hρ1) (by positivity))
  have hiter (k : ℕ) : ∀ᶠ Y in atTop, e Y ≤ ε/2 + ρ^k * M := by
    induction k with
    | zero =>
        filter_upwards [hbound] with Y hY
        simp only [pow_zero, one_mul]
        linarith
    | succ k ih =>
        filter_upwards [hstep, herr, hshift.eventually ih] with Y hY hsmall hprev
        calc
          e Y ≤ h Y + ρ * e (shift Y) := hY
          _ ≤ (1-ρ)*(ε/2) + ρ*(ε/2 + ρ^k * M) :=
            add_le_add hsmall.le (mul_le_mul_of_nonneg_left hprev hρ0)
          _ = _ := by rw [pow_succ]; ring
  have hgeom : Tendsto (fun k : ℕ => ρ^k*M) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).mul_const M
  obtain ⟨k,hk⟩ := (hgeom.eventually_lt_const (show 0 < ε/2 by positivity)).exists
  filter_upwards [hiter k] with Y hY
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (he Y)]
  linarith

/-- In the one-prime deletion recurrence, the limit of the undeleted count
determines that of the deleted count whenever the normalization rescales by `1/p`. -/
theorem one_prime_deletion_limit_of_scale_ratio (A B : ℝ → ℝ) {p c : ℝ}
    (hp : 1 < p) (hA : Tendsto (fun Y => A Y / secondaryScale Y) atTop (𝓝 c))
    (hrec : ∀ᶠ Y in atTop, A Y = B Y + B (Y/p))
    (hB : ∀ᶠ Y in atTop, 0 ≤ B Y ∧ B Y ≤ A Y)
    (hscale : Tendsto (fun Y => secondaryScale (Y/p) / secondaryScale Y) atTop (𝓝 (1/p))) :
    Tendsto (fun Y => B Y / secondaryScale Y) atTop (𝓝 (c / (1+1/p))) := by
  let d := c/(1+1/p)
  let ρ := (1+1/p)/2
  let R := fun Y => secondaryScale (Y/p) / secondaryScale Y
  let b := fun Y => B Y / secondaryScale Y
  let h := fun Y => |A Y / secondaryScale Y - d*(1+R Y)|
  let e := fun Y => |b Y-d|
  have hp0 : 0 < p := by linarith
  have hu0 : 0 < 1/p := by positivity
  have hu1 : 1/p < 1 := (div_lt_one hp0).mpr hp
  have hρ0 : 0 ≤ ρ := by dsimp [ρ]; positivity
  have hρ1 : ρ < 1 := by dsimp [ρ]; linarith
  have huρ : 1/p < ρ := by dsimp [ρ]; linarith
  have hd : d*(1+1/p) = c := div_mul_cancel₀ _ (by positivity)
  have hlim : Tendsto h atTop (𝓝 0) := by
    have hcenter := hA.sub (((tendsto_const_nhds (x := (1:ℝ))).add hscale).const_mul d)
    simpa only [h, R, hd, sub_self, abs_zero] using hcenter.abs
  have hbnd : ∀ᶠ Y in atTop, e Y ≤ c+1+|d| := by
    filter_upwards [hB, hA.eventually_lt_const (show c < c+1 by linarith),
      eventually_ge_atTop (1:ℝ)] with Y hBY hAY hY
    have hs := (secondaryScale_pos hY).le
    have hb0 : 0 ≤ b Y := div_nonneg hBY.1 hs
    calc
      e Y ≤ |b Y| + |d| := abs_sub _ _
      _ ≤ _ := by
        rw [abs_of_nonneg hb0]
        exact add_le_add_right ((div_le_div_of_nonneg_right hBY.2 hs).trans hAY.le) _
  have hshift : Tendsto (fun Y : ℝ => Y/p) atTop atTop :=
    tendsto_id.atTop_div_const hp0
  have hstep : ∀ᶠ Y in atTop, e Y ≤ h Y + ρ * e (Y/p) := by
    filter_upwards [hrec, hscale.eventually_lt_const huρ, eventually_ge_atTop (1:ℝ),
      hshift.eventually (eventually_ge_atTop (1:ℝ))] with Y hrecY hrho hY hW
    have hS := secondaryScale_pos hY
    have hT := secondaryScale_pos hW
    have hRpos : 0 ≤ R Y := div_nonneg hT.le hS.le
    have heq : b Y-d = (A Y / secondaryScale Y - d*(1+R Y)) - R Y * (b (Y/p)-d) := by
      dsimp [b, R]
      rw [hrecY]
      field_simp [hS.ne', hT.ne']
      ring
    calc
      e Y = |(A Y / secondaryScale Y - d*(1+R Y)) - R Y * (b (Y/p)-d)| := congrArg abs heq
      _ ≤ h Y + |R Y * (b (Y/p)-d)| := abs_sub _ _
      _ ≤ h Y + ρ * e (Y/p) := by
        rw [abs_mul, abs_of_nonneg hRpos]
        exact add_le_add_left (mul_le_mul_of_nonneg_right hrho.le (abs_nonneg _)) _
  have hzero := shifted_contraction e h _ ρ _ hρ0 hρ1 (fun Y => abs_nonneg _) hbnd hshift hlim hstep
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  exact hzero.eventually_lt_const hε

/-- Removing the numbers divisible by one squarefree prime changes the
asymptotic constant by the inverse of its Euler factor at 1. -/
theorem one_prime_deletion_limit (A B : ℝ → ℝ) {p c : ℝ} (hp : 1 < p)
    (hA : Tendsto (fun Y => A Y / secondaryScale Y) atTop (𝓝 c))
    (hrec : ∀ᶠ Y in atTop, A Y = B Y + B (Y/p))
    (hB : ∀ᶠ Y in atTop, 0 ≤ B Y ∧ B Y ≤ A Y) :
    Tendsto (fun Y => B Y / secondaryScale Y) atTop (𝓝 (c/(1+1/p))) :=
  one_prime_deletion_limit_of_scale_ratio A B hp hA hrec hB
    (secondaryScale_div_tendsto (by linarith))

end Eta26Support
