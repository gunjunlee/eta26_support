import Mathlib

/-! # Counting the support of the twenty-sixth eta power

The CM decomposition supplies two coefficient functions. The finite identities below
apply to their difference and to the additive valuations on their common support.
-/

namespace Eta26Support

open Finset Filter Asymptotics
open scoped BigOperators

/-- Nonzero differences, common support, and actual cancellations account exactly
for the contributions of the two individual supports on any finite interval. -/
theorem support_count {ι R : Type*} [Zero R] [DecidableEq R]
    (s : Finset ι) (E G : ι → R) :
    (s.filter fun n => E n ≠ G n).card +
      (s.filter fun n => E n ≠ 0 ∧ G n ≠ 0).card +
      (s.filter fun n => E n ≠ 0 ∧ E n = G n).card =
      (s.filter fun n => E n ≠ 0).card + (s.filter fun n => G n ≠ 0).card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    by_cases he : E x = 0 <;> by_cases hg : G x = 0 <;> by_cases h : E x = G x <;>
      simp_all [filter_insert] <;> omega

/-- At a split prime, reducing the Hecke prime-power sum modulo one of the
two prime ideals leaves the twelfth-power character value from the other ideal. -/
theorem split_coefficient_ne_zero {R k : Type*} [CommRing R] [Field k]
    (f : R →+* k) (A C : R) (hA : f A = 0) (hC : f C ≠ 0) (n : ℕ) :
    ∑ j ∈ range (n + 1), A ^ j * C ^ (n - j) ≠ 0 := by
  intro h
  have hz := congrArg f h
  simp [map_sum, map_mul, map_pow, hA, sum_range_succ', hC] at hz

/-- The four Gaussian residue classes contributing a positive valuation at 17. -/
theorem gaussian_roots_mod_seventeen :
    (univ.filter fun r : ZMod 17 => r ^ 12 = -1) = {2, 8, 9, 15} := by
  decide

/-- Every Gaussian root is simple, the hypothesis for unique Hensel lifting. -/
theorem gaussian_roots_simple (r : ZMod 17) (hr : r ^ 12 = -1) :
    12 * r ^ 11 ≠ 0 := by
  letI : Fact (Nat.Prime 17) := ⟨by decide⟩
  have hn : r ≠ 0 := by
    rintro rfl
    norm_num at hr
  exact mul_ne_zero (by decide) (pow_ne_zero _ hn)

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

/-- If the total valuation difference vanishes, the powerful part bounds the
number of prime factors of the squarefree part with positive valuation. -/
theorem positive_factor_bound {ι : Type*} (r : Finset ι) (v : ι → ℤ) (w : ℤ)
    (hv : ∀ p ∈ r, 0 ≤ v p) (hcancel : w + ∑ p ∈ r, v p = 0) :
    ((r.filter fun p => 0 < v p).card : ℤ) ≤ -w := by
  classical
  have hpoint (p) (hp : p ∈ r) : (if 0 < v p then (1 : ℤ) else 0) ≤ v p := by
    specialize hv p hp
    split <;> omega
  have hsum := Finset.sum_le_sum hpoint
  simpa [Finset.sum_boole, show -w = ∑ p ∈ r, v p by omega] using hsum

/-- Inclusion-exclusion transfers the three component asymptotics and the
cancellation estimate to the two-term expansion, at the smaller scale. -/
theorem two_term_expansion {ι : Type*} (l : Filter ι)
    (H G E B C main secondary : ι → ℝ) (g e b : ℝ)
    (hcount : ∀ x, H x + B x + C x = G x + E x)
    (hG : (fun x => G x - g * main x) =o[l] secondary)
    (hE : (fun x => E x - e * main x) =o[l] secondary)
    (hB : (fun x => B x - b * secondary x) =o[l] secondary)
    (hC : C =o[l] secondary) :
    (fun x => H x - ((g + e) * main x - b * secondary x)) =o[l] secondary := by
  convert ((hG.add hE).sub hB).sub hC using 1
  funext x
  dsimp
  linear_combination hcount x

end Eta26Support
