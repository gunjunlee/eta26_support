import Eta26Support.Squarefull

/-! The common CM support and the additive prime-power valuation obstruction. -/

namespace Eta26Support

/-- Away from 2 and 3, every prime outside the jointly split class has even
exponent on the common support. -/
def commonSupport : Set ℕ := {n | n ≠ 0 ∧ ¬ 2 ∣ n ∧ ¬ 3 ∣ n ∧
  ∀ p ∈ n.primeFactors, p % 12 ≠ 1 → Even (n.factorization p)}

/-- The possible squarefree components on the common support. -/
def squarefreeSplit : Set ℕ := {r | Squarefree r ∧ ∀ p ∈ r.primeFactors, p % 12 = 1}

/-- Given the difference of valuations at each prime power, sum the
contributions of all prime powers exactly dividing the integer. -/
def valuationSum (v : ℕ → ℕ → ℤ) (n : ℕ) : ℤ :=
  ∑ p ∈ n.primeFactors, v p (n.factorization p)

/-- The primes of the squarefree part having positive valuation difference. -/
def distinguishedFactors (v : ℕ → ℕ → ℤ) (r : ℕ) : Finset ℕ :=
  r.primeFactors.filter (fun p => 0 < v p 1)

/-- Valuation sums are additive over coprime products. -/
theorem valuationSum_coprime_mul (v : ℕ → ℕ → ℤ) {a b : ℕ} (hc : a.Coprime b) :
    valuationSum v (a*b) = valuationSum v a + valuationSum v b := by
  unfold valuationSum
  rw [hc.primeFactors_mul, Finset.sum_union hc.disjoint_primeFactors]
  congr 1
  · refine Finset.sum_congr rfl fun p hp => ?_
    rw [Nat.factorization_eq_of_coprime_left hc (Nat.mem_primeFactors_iff_mem_primeFactorsList.mp hp)]
  · refine Finset.sum_congr rfl fun p hp => ?_
    rw [Nat.factorization_eq_of_coprime_right hc (Nat.mem_primeFactors_iff_mem_primeFactorsList.mp hp)]

private theorem distinguished_card_le (v : ℕ → ℕ → ℤ)
    (hv : ∀ p, Nat.Prime p → p % 12 = 1 → 0 ≤ v p 1) {r : ℕ}
    (hr : r ∈ squarefreeSplit) : ((distinguishedFactors v r).card : ℤ) ≤ valuationSum v r := by
  have h (p : ℕ) (hp : p ∈ r.primeFactors) :
      (if 0 < v p 1 then (1 : ℤ) else 0) ≤ v p (r.factorization p) := by
    have hprime := Nat.prime_of_mem_primeFactors hp
    rw [Nat.factorization_eq_one_of_squarefree hr.1 hprime (Nat.dvd_of_mem_primeFactors hp)]
    have := hv p hprime (hr.2 p hp)
    split_ifs <;> omega
  simpa [distinguishedFactors, valuationSum, Finset.sum_boole] using Finset.sum_le_sum h

/-- Every zero of the total valuation on the common support is accounted for
by a squarefull component and a squarefree split component with only a bounded
number of distinguished prime factors. -/
theorem valuation_zero_cover (v : ℕ → ℕ → ℤ) (hv : ∀ p, Nat.Prime p → p%12=1 → 0≤v p 1)
    {n : ℕ} (hn : n ∈ commonSupport) (hzero : valuationSum v n = 0) :
    ∃ s r : ℕ, n=s*r ∧ Squarefull s ∧ r ∈ squarefreeSplit ∧
      (distinguishedFactors v r).card ≤ Int.toNat (-valuationSum v s) := by
  obtain ⟨s, r, h, hs, hr, hc⟩ := exists_squarefull_mul_squarefree hn.1
  have hsplit : r ∈ squarefreeSplit := by
    refine ⟨hr, fun p hp => ?_⟩
    by_contra hmod
    have hpn : p ∈ n.primeFactors := by
      rw [h, hc.primeFactors_mul]
      exact Finset.mem_union_right _ hp
    have heven := hn.2.2.2 p hpn hmod
    rw [h, Nat.factorization_eq_of_coprime_right hc (Nat.mem_primeFactors_iff_mem_primeFactorsList.mp hp),
      Nat.factorization_eq_one_of_squarefree hr (Nat.prime_of_mem_primeFactors hp)
        (Nat.dvd_of_mem_primeFactors hp)] at heven
    exact (by decide : ¬Even (1:ℕ)) heven
  refine ⟨s, r, h, hs, hsplit, ?_⟩
  rw [h, valuationSum_coprime_mul v hc] at hzero
  have hbound := distinguished_card_le v hv hsplit
  omega

end Eta26Support
