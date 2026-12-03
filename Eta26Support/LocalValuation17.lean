import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-! The residue criterion for the sign of the difference of the two CM valuations at 17. -/

namespace Eta26Support

/-- On the Eisenstein norm-one subgroup of order 18, the twelfth power
cannot be minus one in odd characteristic. -/
theorem eisenstein_norm_one {K : Type*} [Field K] [NeZero (2 : K)]
    (r : K) (h : r ^ 18 = 1) : r ^ 12 ≠ -1 := by
  intro hr
  have h36 : r ^ 36 = 1 := by rw [show 36 = 18 * 2 by decide, pow_mul, h, one_pow]
  have hc : (-1 : K) ^ 3 = 1 := by
    rw [← hr, ← pow_mul]
    exact h36
  have : (2 : K) = 0 := by linear_combination -hc
  exact (NeZero.ne _) this

/-- In the residue field, an Eisenstein trace is a unit whenever the ratio of
the conjugate residues belongs to the norm-one group. -/
theorem eisenstein_trace_ne_zero {K : Type*} [Field K] [NeZero (2 : K)]
    (a b : K) (hb : b ≠ 0) (h : (a / b) ^ 18 = 1) :
    a ^ 12 + b ^ 12 ≠ 0 := by
  intro heq
  apply eisenstein_norm_one _ h
  rw [div_pow, div_eq_iff (pow_ne_zero 12 hb)]
  linear_combination heq

/-- For every nonzero element of the residue field of size 17², the sum of
the twelfth powers of the element and its Frobenius conjugate is nonzero. -/
theorem eisenstein_frobenius_trace {K : Type*} [Field K] [Fintype K] [NeZero (2 : K)]
    (hK : Fintype.card K = 289) (a : K) (ha : a ≠ 0) :
    a ^ 12 + (a ^ 17) ^ 12 ≠ 0 := by
  apply eisenstein_trace_ne_zero _ _ (pow_ne_zero _ ha)
  have h288 : a ^ 288 = 1 := by
    simpa [hK] using FiniteField.pow_card_sub_one_eq_one a ha
  rw [div_pow, div_eq_one_iff_eq (pow_ne_zero _ (pow_ne_zero _ ha)), ← pow_mul]
  change a ^ 18 = a ^ (18 + 288)
  rw [pow_add, h288, mul_one]

/-- For two units modulo 17, vanishing of their twelfth-power trace is
equivalent to the twelfth-power congruence on their quotient. -/
theorem gaussian_residue_trace_iff (A C : (ZMod 17)ˣ) :
    (A : ZMod 17)^12 + (C : ZMod 17)^12 = 0 ↔
      ((↑(A/C) : ZMod 17)^12 = -1) := by
  haveI : Fact (Nat.Prime 17) := ⟨by decide⟩
  rw [Units.val_div_eq_div_val, div_pow, div_eq_iff (pow_ne_zero 12 C.ne_zero)]
  constructor <;> intro h <;> linear_combination h

/-- On a jointly split prime, the integral traces are nonzero. Their displayed
residue formulas imply that the Eisenstein valuation is zero, while a positive
difference is characterized by the Gaussian unit-ratio congruence. -/
theorem local_valuation_seventeen {K R k : Type*} [Field K] [CommRing R] [Field k]
    [Fintype k] [NeZero (2:k)] (hcard : Fintype.card k = 289) (w : K → ℤ)
    (ι : R →+* K) (red : R →+* k) (σ : ZMod 17 →+* k)
    (hint : ∀ x : R, ι x ≠ 0 → 0 ≤ w (ι x))
    (hunit : ∀ x : R, ι x ≠ 0 → (w (ι x) = 0 ↔ red x ≠ 0))
    (e g : R) (he : ι e ≠ 0) (hg : ι g ≠ 0)
    (epsE epsG a : k) (hE : epsE ≠ 0) (hG : epsG ≠ 0) (ha : a ≠ 0)
    (A C : (ZMod 17)ˣ)
    (heform : red e = epsE * (a^12 + (a^17)^12))
    (hgform : red g = epsG * ((σ (A : ZMod 17))^12 + (σ (C : ZMod 17))^12)) :
    0 ≤ w (ι g) - w (ι e) ∧
      (0 < w (ι g) - w (ι e) ↔ (↑(A/C) : ZMod 17)^12 = -1) := by
  haveI : Fact (Nat.Prime 17) := ⟨by decide⟩
  have heunit : w (ι e) = 0 := (hunit e he).2 (heform ▸
    mul_ne_zero hE (eisenstein_frobenius_trace hcard a ha))
  rw [heunit, sub_zero]
  have hgn := hint g hg
  refine ⟨hgn, ?_⟩
  have hpos : 0 < w (ι g) ↔ red g = 0 := by
    have hu := hunit g hg
    by_cases h : red g = 0
    · have hz : w (ι g) ≠ 0 := fun hzero => hu.mp hzero h
      exact iff_of_true (by omega) h
    · exact iff_of_false (by rw [hu.mpr h]; omega) h
  rw [hpos, hgform, mul_eq_zero, or_iff_right hG,
    ← map_pow, ← map_pow, ← map_add, map_eq_zero]
  exact gaussian_residue_trace_iff A C

end Eta26Support
