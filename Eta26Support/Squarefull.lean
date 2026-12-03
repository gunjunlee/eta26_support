import Mathlib.Data.Nat.Squarefree
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Tactic

/-! The squarefull part of an integer and its summable contribution to the
common-support cancellation estimate. -/

namespace Eta26Support

/-- A positive integer is squarefull when no prime has exponent exactly one. -/
def Squarefull (n : ℕ) : Prop := n ≠ 0 ∧ ∀ p : ℕ, n.factorization p ≠ 1

instance (n : ℕ) : Decidable (Squarefull n) :=
  decidable_of_iff (n ≠ 0 ∧ ∀ p ∈ n.primeFactors, n.factorization p ≠ 1) <| by
    constructor
    · rintro ⟨hn, h⟩
      refine ⟨hn, fun p he => h p ?_ he⟩
      change p ∈ n.factorization.support
      exact Finsupp.mem_support_iff.mpr (he ▸ one_ne_zero)
    · exact fun h => ⟨h.1, fun p _ => h.2 p⟩

private theorem factor_subproduct (n : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    ∃ x : ℕ, x ≠ 0 ∧ ∀ p, x.factorization p = if P p then n.factorization p else 0 := by
  let e := n.factorization.filter P
  have hprime : ∀ p ∈ e.support, Nat.Prime p := by
    intro p hp
    apply Nat.prime_of_mem_primeFactors (n := n)
    exact (Finset.mem_filter.mp hp).1
  refine ⟨e.prod (· ^ ·), ?_, ?_⟩
  · exact (Nat.prod_pow_pos_of_zero_not_mem_support (fun h => Nat.not_prime_zero (hprime 0 h))).ne'
  · rw [Nat.prod_pow_factorization_eq_self hprime]
    intro p
    exact Finsupp.filter_apply _ _ _

/-- Splitting prime exponents equal to one from the higher exponents produces
coprime squarefull and squarefree factors. -/
theorem exists_squarefull_mul_squarefree {n : ℕ} (hn : n ≠ 0) :
    ∃ s r : ℕ, n = s*r ∧ Squarefull s ∧ Squarefree r ∧ s.Coprime r := by
  obtain ⟨s, hs, es⟩ := factor_subproduct n (fun p => n.factorization p ≠ 1)
  obtain ⟨r, hr, er⟩ := factor_subproduct n (fun p => n.factorization p = 1)
  refine ⟨s, r, ?_, ⟨hs, ?_⟩, Nat.squarefree_of_factorization_le_one hr ?_, ?_⟩
  · apply Nat.eq_of_factorization_eq hn (mul_ne_zero hs hr)
    intro p
    simp only [Nat.factorization_mul hs hr, Finsupp.add_apply, es, er]
    split_ifs <;> omega
  · intro p
    rw [es]
    split_ifs <;> omega
  · intro p
    rw [er]
    split_ifs <;> omega
  · apply Nat.coprime_of_dvd
    intro p hp hps hpr
    have h₁ := (hp.dvd_iff_one_le_factorization hs).1 hps
    have h₂ := (hp.dvd_iff_one_le_factorization hr).1 hpr
    rw [es] at h₁
    rw [er] at h₂
    by_cases h : n.factorization p = 1 <;> simp [h] at *

/-- The squarefree component contains precisely the primes of exponent one. -/
theorem squarefree_part_exponent {n s r : ℕ} (h : n = s*r) (hs : Squarefull s)
    (hr : Squarefree r) (hc : s.Coprime r) (p : ℕ) :
    r.factorization p = if n.factorization p = 1 then 1 else 0 := by
  have hadd : n.factorization p = s.factorization p + r.factorization p := by
    rw [h, Nat.factorization_mul_apply_of_coprime hc]
  have hs' := hs.2 p
  have hr' := hr.natFactorization_le_one p
  have disj : s.factorization p = 0 ∨ r.factorization p = 0 := by
    by_contra! hd
    have hp : p.Prime := Nat.prime_of_mem_primeFactors (n := s) (Finsupp.mem_support_iff.mpr hd.1)
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p, hp,
      (hp.dvd_iff_one_le_factorization hs.1).2 (by omega),
      (hp.dvd_iff_one_le_factorization hr.ne_zero).2 (by omega)⟩) hc
  split_ifs <;> omega

/-- The coprime decomposition into squarefull and squarefree parts is unique. -/
theorem squarefull_mul_squarefree_unique {n s r t u : ℕ}
    (h : n = s*r) (hs : Squarefull s) (hr : Squarefree r) (hc : s.Coprime r)
    (h' : n = t*u) (ht : Squarefull t) (hu : Squarefree u) (hc' : t.Coprime u) :
    s = t ∧ r = u := by
  have heq : r = u := Nat.eq_of_factorization_eq hr.ne_zero hu.ne_zero fun p =>
    (squarefree_part_exponent h hs hr hc p).trans (squarefree_part_exponent h' ht hu hc' p).symm
  subst u
  exact ⟨Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hr.ne_zero) (h.symm.trans h'), rfl⟩

/-- Every squarefull integer is a square times a cube with squarefree cube
base. In the usual square-times-squarefree representation, squarefullness
forces the squarefree factor to divide the square root. -/
theorem Squarefull.exists_sq_mul_cube {s : ℕ} (hs : Squarefull s) :
    ∃ a b : ℕ, s = a^2 * b^3 ∧ Squarefree b := by
  obtain ⟨b, x, hx, hb⟩ := Nat.sq_mul_squarefree s
  have hx0 : x ≠ 0 := by rintro rfl; simp at hx; exact hs.1 hx.symm
  have hd : b ∣ x := by
    apply (Nat.factorization_le_iff_dvd hb.ne_zero hx0).1
    intro p
    have hone := hb.natFactorization_le_one p
    have h := hs.2 p
    rw [← hx, Nat.factorization_mul (pow_ne_zero _ hx0) hb.ne_zero,
      Nat.factorization_pow, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at h
    omega
  obtain ⟨a, rfl⟩ := hd
  exact ⟨a, b, by rw [← hx]; ring, hb⟩

/-- A summable majorant for the squarefull tail. -/
theorem summable_squarefull_rpow :
    Summable (fun n : ℕ => if Squarefull n then (n : ℝ) ^ (-(3/4 : ℝ)) else 0) := by
  classical
  let S := {n : ℕ | Squarefull n}
  have rep (n : S) : ∃ v : ℕ × ℕ, n.val = v.1^2 * v.2^3 := by
    obtain ⟨a, b, h, _⟩ := n.property.exists_sq_mul_cube
    exact ⟨(a,b), h⟩
  choose f hf using rep
  have inj : Function.Injective f := by
    intro i j h
    apply Subtype.ext
    rw [hf i, h, ← hf j]
  have h₂ := Real.summable_nat_rpow.mpr (by norm_num : -(3 / 2 : ℝ) < -1)
  have h₃ := Real.summable_nat_rpow.mpr (by norm_num : -(9 / 4 : ℝ) < -1)
  have hprod := h₂.mul_of_nonneg h₃ (fun _ => by positivity) (fun _ => by positivity)
  have hsub : Summable (fun n : S => (n.val : ℝ)^(-(3/4 : ℝ))) := by
    apply (hprod.comp_injective inj).congr
    intro n
    change ((f n).1 : ℝ)^(-(3/2:ℝ)) * ((f n).2 : ℝ)^(-(9/4:ℝ)) = (n.val : ℝ)^(-(3/4:ℝ))
    rw [hf n, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Real.mul_rpow (by positivity) (by positivity)]
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      ← Real.rpow_mul (by positivity)]
    norm_num
  exact (summable_subtype_iff_indicator (s := S) (f := fun n : ℕ => (n : ℝ)^(-(3/4:ℝ)))).mp hsub |>.congr fun n => by
    by_cases h : Squarefull n <;> simp [S, Set.indicator, h]

end Eta26Support
