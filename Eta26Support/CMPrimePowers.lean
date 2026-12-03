import Eta26Support.NormSupports
import Mathlib.Data.Nat.Factorization.Induction

/-! Local CM trace formulas and the exact support of their multiplicative coefficients. -/

namespace Eta26Support

open Finset

universe u
variable {K : Type u} [Field K]

/-- At a split prime, reducing the Hecke prime-power sum modulo one of the
two prime ideals leaves the twelfth-power character value from the other ideal. -/
theorem split_coefficient_ne_zero {R k : Type*} [CommRing R] [Field k]
    (f : R →+* k) (A C : R) (hA : f A = 0) (hC : f C ≠ 0) (n : ℕ) :
    ∑ j ∈ range (n + 1), A ^ j * C ^ (n - j) ≠ 0 := by
  intro h
  have hz := congrArg f h
  simp [map_sum, map_mul, map_pow, hA, sum_range_succ', hC] at hz

/-- At a split prime, the two character values lie in an integral coefficient
ring. Reduction at one of the primes kills exactly one value. The embedding
compares the character sum in that ring with the given trace. -/
structure CMSplitWitness (f : ℕ → K) (p : ℕ) where
  R : Type u
  [ringR : CommRing R]
  k : Type u
  [fieldk : Field k]
  embed : R →+* K
  injective : Function.Injective embed
  reduce : R →+* k
  A : R
  C : R
  reduce_A : reduce A = 0
  reduce_C : reduce C ≠ 0
  trace : ∀ e : ℕ, f (p^e) = embed (∑ j ∈ range (e+1), A^j * C^(e-j))

attribute [instance] CMSplitWitness.ringR CMSplitWitness.fieldk

/-- In the residue field only the term with zero exponent of `A` survives. -/
theorem CMSplitWitness.nonzero {f : ℕ → K} {p : ℕ} (W : CMSplitWitness f p) (e : ℕ) :
    f (p^e) ≠ 0 := by
  rw [W.trace]
  intro hz
  exact split_coefficient_ne_zero W.reduce W.A W.C W.reduce_A W.reduce_C e
    (W.injective (hz.trans W.embed.map_zero.symm))

/-- Prime-power data at the good primes, before any multiplicative extension.
The odd powers of an inert prime vanish, its even powers are powers of a
nonzero scalar, and every split prime has a residue-field witness. -/
structure CMPrimePowerLaws (f : ℕ → K) (inert : ℕ → Prop) : Prop where
  inert_trace : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 3 → inert p →
    ∃ c : K, c ≠ 0 ∧ ∀ e : ℕ, f (p^(2*e)) = c^e ∧ f (p^(2*e+1)) = 0
  split_trace : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 3 → ¬inert p →
    Nonempty (CMSplitWitness f p)

/-- At a good prime, an inert prime contributes to the support exactly at
even exponents and a split prime contributes at every exponent. -/
theorem CMPrimePowerLaws.nonzero_prime_pow {f : ℕ → K} {inert : ℕ → Prop}
    (L : CMPrimePowerLaws f inert) {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hp3 : p ≠ 3) (e : ℕ) :
    f (p^e) ≠ 0 ↔ (inert p → Even e) := by
  by_cases hi : inert p
  · obtain ⟨c, hc, he⟩ := L.inert_trace p hp hp2 hp3 hi
    constructor
    · intro hn _
      by_contra hOdd
      have he' : e = 2*(e/2)+1 := by rw [Nat.even_iff] at hOdd; omega
      exact hn (he' ▸ (he (e/2)).2)
    · intro h
      obtain ⟨b,hb⟩ := h hi
      rw [hb, ← two_mul, (he b).1]
      exact pow_ne_zero _ hc
  · obtain ⟨W⟩ := L.split_trace p hp hp2 hp3 hi
    exact ⟨fun _ h => (hi h).elim, fun _ => W.nonzero e⟩

/-- The inert trace formulas also follow from the zero prime trace and the
two-step Hecke recurrence at that prime. -/
theorem inert_prime_power_recurrence (f : ℕ → K) (p : ℕ) (c : K)
    (h1 : f 1 = 1) (hp : f p = 0)
    (hrec : ∀ k : ℕ, f (p^(k+2)) = c * f (p^k)) (e : ℕ) :
    f (p^(2*e)) = c^e ∧ f (p^(2*e+1)) = 0 := by
  induction e with
  | zero => simp [h1, hp]
  | succ e ih =>
    rw [show 2*(e+1) = 2*e+2 by omega, show 2*e+2+1 = (2*e+1)+2 by omega,
      hrec, hrec, ih.1, ih.2, pow_succ, mul_comm]
    simp

/-- Global support follows by multiplying the local traces and using their
characterizations at all prime factors. -/
theorem cm_trace_nonzero (f : ℕ → K) (h1 : f 1 = 1)
    (hmult : ∀ a b : ℕ, a.Coprime b → f (a*b) = f a*f b) {inert : ℕ → Prop}
    (L : CMPrimePowerLaws f inert) (n : ℕ) (hn : n%12 = 1) :
    f n ≠ 0 ↔ ∀ p ∈ n.primeFactors, inert p → Even (n.factorization p) := by
  have hn0 : n ≠ 0 := by omega
  have hf : f n = ∏ p ∈ n.primeFactors, f (p^(n.factorization p)) :=
    Nat.multiplicative_factorization f hmult h1 hn0
  rw [hf, Finset.prod_ne_zero_iff]
  apply forall_congr'
  intro p
  apply forall_congr'
  intro hp
  have hd := Nat.dvd_of_mem_primeFactors hp
  have h2 : p ≠ 2 := by rintro rfl; omega
  have h3 : p ≠ 3 := by rintro rfl; omega
  exact L.nonzero_prime_pow (Nat.prime_of_mem_primeFactors hp) h2 h3 _

/-- The Gaussian component has exactly the projected Gaussian norm support. -/
theorem gaussian_trace_support (G : ℕ → K) (h1 : G 1 = 1)
    (hmult : ∀ a b : ℕ, a.Coprime b → G (a*b) = G a*G b)
    (hlocal : CMPrimePowerLaws G (fun p => p%4 = 3)) (n : ℕ) (hn : n%12 = 1) :
    G n ≠ 0 ↔ n ∈ gaussianSupport := by
  simpa [gaussianSupport, hn] using cm_trace_nonzero G h1 hmult hlocal n hn

/-- The Eisenstein component has exactly the projected Eisenstein norm support. -/
theorem eisenstein_trace_support (E : ℕ → K) (h1 : E 1 = 1)
    (hmult : ∀ a b : ℕ, a.Coprime b → E (a*b) = E a*E b)
    (hlocal : CMPrimePowerLaws E (fun p => p%3 = 2)) (n : ℕ) (hn : n%12 = 1) :
    E n ≠ 0 ↔ n ∈ eisensteinSupport := by
  simpa [eisensteinSupport, hn] using cm_trace_nonzero E h1 hmult hlocal n hn

end Eta26Support
