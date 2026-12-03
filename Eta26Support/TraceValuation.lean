import Eta26Support.Valuation
import Mathlib.Data.Nat.Factorization.Induction

/-! Valuations of multiplicative CM trace coefficients on their nonzero support. -/

namespace Eta26Support

variable {K : Type*} [Field K]

private theorem valuation_prod_ne_zero {ι : Type*} (s : Finset ι) (g : ι → K) (w : K → ℤ)
    (hw : ∀ x y, x ≠ 0 → y ≠ 0 → w (x*y) = w x + w y) (hn : ∏ i ∈ s, g i ≠ 0) :
    w (∏ i ∈ s, g i) = ∑ i ∈ s, w (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h := hw 1 1 one_ne_zero one_ne_zero
    simp only [one_mul] at h
    simp only [Finset.prod_empty, Finset.sum_empty]
    omega
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi] at hn ⊢
    rw [Finset.sum_insert hi, hw _ _ (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn),
      ih (right_ne_zero_of_mul hn)]

/-- A nonzero multiplicative trace has valuation equal to the sum of the
valuations of its exact prime-power coefficients. No value of `w 0` is used. -/
theorem trace_valuation_factorization (f : ℕ → K) (w : K → ℤ) (hf1 : f 1 = 1)
    (hf : ∀ a b : ℕ, a.Coprime b → f (a*b) = f a * f b)
    (hw : ∀ x y, x ≠ 0 → y ≠ 0 → w (x*y) = w x + w y)
    {n : ℕ} (hn : n ≠ 0) (hfn : f n ≠ 0) :
    w (f n) = ∑ p ∈ n.primeFactors, w (f (p^(n.factorization p))) := by
  have hprod : f n = ∏ p ∈ n.primeFactors, f (p^(n.factorization p)) :=
    Nat.multiplicative_factorization f hf hf1 hn
  rw [hprod] at hfn ⊢
  exact valuation_prod_ne_zero _ _ _ hw hfn

/-- Equality of two nonzero CM traces forces the sum of their prime-power
valuation differences to vanish. -/
theorem valuationSum_eq_zero_of_traces_eq (E G : ℕ → K) (w : K → ℤ)
    (hE1 : E 1 = 1) (hG1 : G 1 = 1)
    (hE : ∀ a b : ℕ, a.Coprime b → E (a*b) = E a * E b)
    (hG : ∀ a b : ℕ, a.Coprime b → G (a*b) = G a * G b)
    (hw : ∀ x y, x ≠ 0 → y ≠ 0 → w (x*y) = w x + w y)
    {n : ℕ} (hn : n ≠ 0) (hEn : E n ≠ 0) (heq : E n = G n) :
    valuationSum (fun p k => w (G (p^k)) - w (E (p^k))) n = 0 := by
  have hGn : G n ≠ 0 := heq ▸ hEn
  rw [valuationSum, Finset.sum_sub_distrib,
    ← trace_valuation_factorization G w hG1 hG hw hn hGn,
    ← trace_valuation_factorization E w hE1 hE hw hn hEn, heq, sub_self]

end Eta26Support
