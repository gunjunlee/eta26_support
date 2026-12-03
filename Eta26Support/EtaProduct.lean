import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.GeomSum
import Mathlib.Algebra.Polynomial.Div

/-! Integer coefficients of the formal Euler product for the 26th eta power. -/

namespace Eta26Support

open Polynomial

/-- The finite Euler product through the factor of index `N`. -/
noncomputable def etaProduct (N : ℕ) : ℤ[X] :=
  ∏ j ∈ Finset.Icc 1 N, (1 - X^j)^26

/-- The signed coefficient of degree `n` in the 26th power of Euler's
product, before the fractional eta prefactor. -/
noncomputable def etaCoefficient (n : ℕ) : ℤ := (etaProduct n).coeff n

private theorem coeff_mul_eta_factor (P : ℤ[X]) {n j : ℕ} (hnj : n < j) :
    (P * (1 - X^j)^26).coeff n = P.coeff n := by
  have hf : (X : ℤ[X])^j ∣ (1 - X^j)^26 - 1 := by
    simpa using sub_dvd_pow_sub_pow (1 - (X : ℤ[X])^j) 1 26
  have hd : (X : ℤ[X])^j ∣ P * (1 - X^j)^26 - P := by
    simpa only [mul_sub, mul_one] using dvd_mul_of_dvd_right hf P
  exact sub_eq_zero.mp (by simpa only [coeff_sub] using X_pow_dvd_iff.mp hd n hnj)

/-- Every cutoff at least `n` gives the same degree-`n` coefficient. -/
theorem etaCoefficient_cutoff {n N : ℕ} (h : n ≤ N) :
    (etaProduct N).coeff n = etaCoefficient n := by
  induction N, h using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    have hsucc : etaProduct (k+1) = etaProduct k * (1 - X^(k+1))^26 :=
      Finset.prod_Icc_succ_top (by omega) _
    rw [hsucc, coeff_mul_eta_factor _ (by omega : n < k+1), ih]

@[simp] theorem etaCoefficient_zero : etaCoefficient 0 = 1 := by
  simp [etaCoefficient, etaProduct]

end Eta26Support
