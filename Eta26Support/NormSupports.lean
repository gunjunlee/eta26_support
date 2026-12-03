import Eta26Support.Valuation

/-! The two projected norm supports and their intersection on the progression
used by the eta coefficient. -/

namespace Eta26Support

open Finset
open scoped BigOperators

/-- The Gaussian norm support on the progression `1 mod 12`. -/
def gaussianSupport : Set ℕ := {n | n % 12 = 1 ∧
  ∀ p ∈ n.primeFactors, p % 4 = 3 → Even (n.factorization p)}

/-- The Eisenstein norm support on the same progression. -/
def eisensteinSupport : Set ℕ := {n | n % 12 = 1 ∧
  ∀ p ∈ n.primeFactors, p % 3 = 2 → Even (n.factorization p)}

private theorem residues_of_coprime_six {p : ℕ} (h2 : ¬ 2 ∣ p) (h3 : ¬ 3 ∣ p) :
    p % 12 = 1 ∨ p % 12 = 5 ∨ p % 12 = 7 ∨ p % 12 = 11 := by
  have h2' : p % 12 % 2 ≠ 0 := by
    rw [Nat.mod_mod_of_dvd p (by decide : 2 ∣ 12)]
    exact fun h => h2 (Nat.dvd_of_mod_eq_zero h)
  have h3' : p % 12 % 3 ≠ 0 := by
    rw [Nat.mod_mod_of_dvd p (by decide : 3 ∣ 12)]
    exact fun h => h3 (Nat.dvd_of_mod_eq_zero h)
  have h := Nat.mod_lt p (by decide : 0 < 12)
  interval_cases p % 12 <;> norm_num at *

/-- The exponent conditions on the common support imply the progression condition. -/
theorem commonSupport_mod_twelve {n : ℕ} (hn : n ∈ commonSupport) : n % 12 = 1 := by
  obtain ⟨hn0, hn2, hn3, heven⟩ := hn
  have hpower (p : ℕ) (hp : p ∈ n.primeFactors) :
      p^(n.factorization p) % 12 = 1 := by
    have hd := Nat.dvd_of_mem_primeFactors hp
    have hres := residues_of_coprime_six (fun h => hn2 (h.trans hd)) (fun h => hn3 (h.trans hd))
    by_cases h1 : p % 12 = 1
    · have hcong : p ≡ 1 [MOD 12] := h1
      simpa [Nat.ModEq] using hcong.pow (n.factorization p)
    · obtain ⟨a, ha⟩ := heven p hp h1
      have hsquare : p^2 ≡ 1 [MOD 12] := by
        change p^2 % 12 = 1
        rw [Nat.pow_mod]
        rcases hres with h | h | h | h <;> rw [h]
      rw [ha, ← two_mul, pow_mul]
      simpa [Nat.ModEq] using hsquare.pow a
  have hprod : (∏ p ∈ n.primeFactors, p^n.factorization p) = n :=
    Nat.factorization_prod_pow_eq_self hn0
  calc
    n % 12 = (∏ p ∈ n.primeFactors, p^n.factorization p) % 12 := congrArg (· % 12) hprod.symm
    _ = (∏ p ∈ n.primeFactors, p^n.factorization p % 12) % 12 :=
      Finset.prod_nat_mod _ _ _
    _ = 1 := by rw [Finset.prod_eq_one hpower]; decide

/-- The intersection of the two projected supports is exactly the common support. -/
theorem gaussianSupport_inter_eisensteinSupport :
    gaussianSupport ∩ eisensteinSupport = commonSupport := by
  ext n
  constructor
  · rintro ⟨⟨hres, hg⟩, ⟨_, he⟩⟩
    have hn2 : ¬ 2 ∣ n := by omega
    have hn3 : ¬ 3 ∣ n := by omega
    refine ⟨by omega, hn2, hn3, ?_⟩
    intro p hp h1
    have hd := Nat.dvd_of_mem_primeFactors hp
    have hres' := residues_of_coprime_six (fun h => hn2 (h.trans hd)) (fun h => hn3 (h.trans hd))
    have h3 : p % 12 % 3 = p % 3 := Nat.mod_mod_of_dvd _ (by decide)
    have h4 : p % 12 % 4 = p % 4 := Nat.mod_mod_of_dvd _ (by decide)
    rcases hres' with h | h | h | h
    · exact (h1 h).elim
    · exact he p hp (by rw [← h3, h])
    · exact hg p hp (by rw [← h4, h])
    · exact hg p hp (by rw [← h4, h])
  · intro hn
    have hres := commonSupport_mod_twelve hn
    obtain ⟨_, _, _, heven⟩ := hn
    constructor
    · refine ⟨hres, fun p hp h => heven p hp ?_⟩
      intro h1
      have h4 : p % 12 % 4 = p % 4 := Nat.mod_mod_of_dvd _ (by decide)
      omega
    · refine ⟨hres, fun p hp h => heven p hp ?_⟩
      intro h1
      have h3 : p % 12 % 3 = p % 3 := Nat.mod_mod_of_dvd _ (by decide)
      omega

/-- At primes away from the discriminant, the allowed norm exponents give
the geometric series in `x` at split primes and in `x²` at inert primes. -/
noncomputable def normLocalFactor (split : Bool) (x : ℝ) : ℝ :=
  if split then (1-x)⁻¹ else (1-x^2)⁻¹

/-- Squaring a quadratic norm factor extracts the local zeta factor and the
quadratic character factor. An inert prime contributes one further even-power factor. -/
theorem normLocalFactor_sq (split : Bool) (x : ℝ) :
    (normLocalFactor split x)^2 =
       (1-x)⁻¹ * (1-(if split then 1 else -1)*x)⁻¹ *
         (if split then 1 else (1-x^2)⁻¹) := by
  cases split
  · simp only [normLocalFactor, Bool.false_eq_true, ↓reduceIte, neg_one_mul, sub_neg_eq_add]
    rw [show 1-x^2 = (1-x)*(1+x) by ring, mul_inv_rev]
    ring
  · simp [normLocalFactor, pow_two]

/-- Fourth-power comparison of the common-support Euler factor with the four
characters modulo 12, at a prime away from 2 and 3. -/
theorem commonSupport_local_euler (p : ℕ) (h2 : ¬ 2 ∣ p) (h3 : ¬ 3 ∣ p) (x : ℝ) :
    (normLocalFactor (decide (p % 12 = 1)) x)^4 =
      (1-x)⁻¹ *
      (1 - (if p % 4 = 1 then 1 else -1)*x)⁻¹ *
      (1 - (if p % 3 = 1 then 1 else -1)*x)⁻¹ *
      (1 - ((if p % 4 = 1 then 1 else -1)*(if p % 3 = 1 then 1 else -1))*x)⁻¹ *
      (if p % 12 = 1 then 1 else ((1-x^2)⁻¹)^2) := by
  have h4 : p % 12 % 4 = p % 4 := Nat.mod_mod_of_dvd _ (by decide)
  have hthree : p % 12 % 3 = p % 3 := Nat.mod_mod_of_dvd _ (by decide)
  rw [← h4, ← hthree]
  rcases residues_of_coprime_six h2 h3 with h | h | h | h <;>
    rw [h] <;> norm_num [normLocalFactor] <;>
    simp only [show 1-x^2 = (1-x)*(1+x) by ring, ← inv_pow, mul_inv_rev] <;> ring

/-- Removing the ramified and inert Euler factors at 2 and 3 from the two
quadratic norm series, and removing the omitted local factors in the
fourth-power comparison, gives the three rational corrections at 1. -/
theorem normSupport_small_prime_corrections :
    ((1-(1/2:ℝ))*(1-(1/3:ℝ)^2) = 4/9) ∧
    ((1-(1/2:ℝ)^2)*(1-(1/3:ℝ)) = 1/2) ∧
    ((1-(1/2:ℝ)^2)*(1-(1/3:ℝ)^2) = 2/3) := by
  norm_num

end Eta26Support
