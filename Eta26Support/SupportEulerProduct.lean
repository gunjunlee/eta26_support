import Eta26Support.Valuation
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries

/-! Absolutely convergent Dirichlet series and their Euler products on the
common CM support and its squarefree split part. -/

namespace Eta26Support

open Complex
open scoped BigOperators

/-- The Dirichlet series of the indicator of an arithmetic support. -/
noncomputable def supportDirichletSeries (S : Set ℕ) (s : ℂ) : ℂ :=
  ∑' n : ℕ, S.indicator (fun n : ℕ => (n:ℂ)^(-s)) n

/-- Absolute convergence on the open half-plane of the Euler products. -/
theorem supportDirichletSeries_summable (S : Set ℕ) {s : ℂ} (hs : 1 < s.re) :
    Summable (fun n : ℕ => ‖S.indicator (fun n : ℕ => (n:ℂ)^(-s)) n‖) := by
  apply (summable_riemannZetaSummand hs).of_nonneg_of_le (fun _ => norm_nonneg _)
  intro n
  by_cases hn : n ∈ S
  · rw [Set.indicator_of_mem hn]; rfl
  · simp [Set.indicator_of_not_mem hn]

private theorem support_euler (S : Set ℕ) (h1 : 1 ∈ S)
    (hm : ∀ {a b : ℕ}, a.Coprime b → (a*b ∈ S ↔ a ∈ S ∧ b ∈ S))
    {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun p : Nat.Primes => ∑' k : ℕ,
      S.indicator (riemannZetaSummandHom (ne_zero_of_one_lt_re hs)) ((p:ℕ)^k))
      (supportDirichletSeries S s) := by
  let z := riemannZetaSummandHom (ne_zero_of_one_lt_re hs)
  apply EulerProduct.eulerProduct_hasProd (f := S.indicator z)
  · simp [h1, z]
  · intro a b hab
    by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;>
      simp [Set.indicator, hm hab, ha, hb]
  · exact supportDirichletSeries_summable S hs
  · by_cases h : 0 ∈ S <;> simp [Set.indicator, h, z]

theorem commonSupport_coprime_mul_iff {a b : ℕ} (hab : a.Coprime b) :
    a*b ∈ commonSupport ↔ a ∈ commonSupport ∧ b ∈ commonSupport := by
  have hfac₁ (p : ℕ) (hp : p ∈ a.primeFactors) := Nat.factorization_eq_of_coprime_left hab
    (Nat.mem_primeFactors_iff_mem_primeFactorsList.mp hp)
  have hfac₂ (p : ℕ) (hp : p ∈ b.primeFactors) := Nat.factorization_eq_of_coprime_right hab
    (Nat.mem_primeFactors_iff_mem_primeFactorsList.mp hp)
  simp only [commonSupport, Set.mem_setOf_eq, Nat.prime_two.dvd_mul, Nat.prime_three.dvd_mul,
    hab.primeFactors_mul, Finset.mem_union, not_or, mul_ne_zero_iff]
  constructor
  · rintro ⟨⟨ha,hb⟩, ⟨h2a,h2b⟩, ⟨h3a,h3b⟩, he⟩
    exact ⟨⟨ha,h2a,h3a, fun p hp hz => hfac₁ p hp ▸ he p (.inl hp) hz⟩,
      ⟨hb,h2b,h3b,fun p hp hz => hfac₂ p hp ▸ he p (.inr hp) hz⟩⟩
  · rintro ⟨⟨ha,h2a,h3a,hea⟩,⟨hb,h2b,h3b,heb⟩⟩
    refine ⟨⟨ha,hb⟩,⟨h2a,h2b⟩,⟨h3a,h3b⟩,?_⟩
    rintro p (hpa|hpb) hz
    · rw [hfac₁ p hpa]; exact hea p hpa hz
    · rw [hfac₂ p hpb]; exact heb p hpb hz

private theorem common_prime_pow {p k : ℕ} (hp : p.Prime) (hk : k ≠ 0) :
    p^k ∈ commonSupport ↔ p ≠ 2 ∧ p ≠ 3 ∧ (p % 12 ≠ 1 → Even k) := by
  have hdiv {t : ℕ} (ht : t.Prime) : t ∣ p^k ↔ p = t := by
    constructor
    · intro h
      exact ((Nat.prime_dvd_prime_iff_eq ht hp).mp (ht.dvd_of_dvd_pow h)).symm
    · rintro rfl; exact dvd_pow_self _ hk
  change (p^k ≠ 0 ∧ ¬ 2 ∣ p^k ∧ ¬ 3 ∣ p^k ∧
    ∀ q ∈ (p^k).primeFactors, q % 12 ≠ 1 → Even ((p^k).factorization q)) ↔ _
  rw [hdiv Nat.prime_two, hdiv Nat.prime_three, Nat.primeFactors_prime_pow hk hp, hp.factorization_pow]
  simp only [pow_ne_zero _ hp.ne_zero, not_false_eq_true, true_and, Finset.mem_singleton,
    forall_eq, Finsupp.single_eq_same]
  exact ⟨And.right, fun h => ⟨pow_ne_zero _ hp.ne_zero, h⟩⟩

private theorem one_common : 1 ∈ commonSupport := by simp [commonSupport]

private theorem even_geometric {x : ℂ} (hx : ‖x‖ < 1) :
    (∑' k : ℕ, if Even k then x^k else 0) = (1-x^2)⁻¹ := by
  have hx2 : ‖x^2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hx (by decide)
  have he : HasSum (fun k : ℕ => if Even (2*k) then x^(2*k) else 0) ((1-x^2)⁻¹) := by
    simpa [pow_mul] using hasSum_geometric_of_norm_lt_one hx2
  have ho : HasSum (fun k : ℕ => if Even (2*k+1) then x^(2*k+1) else 0) 0 := by
    simpa using (hasSum_zero : HasSum (fun _ : ℕ => (0:ℂ)) 0)
  simpa only [add_zero] using (HasSum.even_add_odd (f := fun k : ℕ => if Even k then x^k else 0) he ho).tsum_eq

/-- Euler factor for the common CM support. At a nonsplit good prime only
even exponents occur. The two bad primes contribute the identity. -/
noncomputable def commonDirichletFactor (p : ℕ) (s : ℂ) : ℂ :=
  if p = 2 ∨ p = 3 then 1 else if p % 12 = 1 then (1-(p:ℂ)^(-s))⁻¹
  else (1-((p:ℂ)^(-s))^2)⁻¹

/-- Global Euler product of the common-support indicator, for complex `Re s>1`. -/
theorem commonSupport_dirichlet_hasProd {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun p : Nat.Primes => commonDirichletFactor p s) (supportDirichletSeries commonSupport s) := by
  classical
  let z := riemannZetaSummandHom (ne_zero_of_one_lt_re hs)
  have h := support_euler commonSupport one_common (fun hc => commonSupport_coprime_mul_iff hc) hs
  convert h using 1
  funext p
  let t : ℕ := p
  have hp : t.Prime := p.prop
  change commonDirichletFactor t s = ∑' k : ℕ, commonSupport.indicator z (t^k)
  have ht : ‖z t‖ < 1 :=
    (summable_riemannZetaSummand hs).of_norm.norm_lt_one (f := z.toMonoidHom) hp.one_lt
  by_cases hb : t = 2 ∨ t = 3
  · rw [tsum_eq_single 0]
    · simp [commonDirichletFactor, hb, one_common, z]
    · intro k hk
      apply Set.indicator_of_not_mem
      intro hmem
      obtain ⟨h2,h3,_⟩ := (common_prime_pow hp hk).mp hmem
      tauto
  · have h2 : t ≠ 2 := fun h2 => hb (.inl h2)
    have h3 : t ≠ 3 := fun h3 => hb (.inr h3)
    by_cases h1 : t%12 = 1
    · have hall (k : ℕ) : t^k ∈ commonSupport := by
        by_cases hk : k = 0
        · simpa [hk] using one_common
        · exact (common_prime_pow hp hk).mpr ⟨h2,h3,by simp [h1]⟩
      simp only [commonDirichletFactor, hb, h1, if_false, if_true, Set.indicator_of_mem (hall _), map_pow]
      exact (hasSum_geometric_of_norm_lt_one ht).tsum_eq.symm
    · have hloc (k : ℕ) : commonSupport.indicator z (t^k) = if Even k then z t ^ k else 0 := by
        by_cases hk : k = 0
        · simp [hk, one_common, z]
        · by_cases he : Even k <;> simp [Set.indicator, common_prime_pow hp hk, h1, h2, h3, he]
      simp only [commonDirichletFactor, hb, h1, if_false, hloc]
      exact (even_geometric ht).symm

private theorem squarefreeSplit_coprime_mul_iff {a b : ℕ} (hab : a.Coprime b) :
    a*b ∈ squarefreeSplit ↔ a ∈ squarefreeSplit ∧ b ∈ squarefreeSplit := by
  simp only [squarefreeSplit, Set.mem_setOf_eq, Nat.squarefree_mul hab, hab.primeFactors_mul,
    Finset.mem_union]
  constructor
  · rintro ⟨⟨ha,hb⟩, h⟩
    exact ⟨⟨ha,fun p hp => h p (.inl hp)⟩, ⟨hb,fun p hp => h p (.inr hp)⟩⟩
  · rintro ⟨⟨ha, hfa⟩,⟨hb,hfb⟩⟩
    exact ⟨⟨ha,hb⟩,fun p hp => hp.elim (hfa p) (hfb p)⟩

private theorem squarefreeSplit_prime_pow {p k : ℕ} (hp : p.Prime) (hk : k ≠ 0) :
    p^k ∈ squarefreeSplit ↔ k = 1 ∧ p % 12 = 1 := by
  change (Squarefree (p^k) ∧ ∀ q ∈ (p^k).primeFactors, q % 12 = 1) ↔ _
  rw [Nat.primeFactors_prime_pow hk hp, Nat.squarefree_pow_iff hp.ne_one hk]
  simp [hp.squarefree]

/-- Global Euler product of the squarefree split indicator in the open
half-plane of absolute convergence. -/
theorem squarefreeSplit_dirichlet_hasProd {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun p : Nat.Primes => if (p:ℕ)%12=1 then 1+(p:ℂ)^(-s) else 1)
      (supportDirichletSeries squarefreeSplit s) := by
  classical
  let z := riemannZetaSummandHom (ne_zero_of_one_lt_re hs)
  have h1 : 1 ∈ squarefreeSplit := by
    refine ⟨squarefree_one, ?_⟩
    simp only [Nat.primeFactors_one, Finset.not_mem_empty, false_implies, implies_true]
  have h := support_euler squarefreeSplit h1 (fun hc => squarefreeSplit_coprime_mul_iff hc) hs
  convert h using 1
  funext p
  change (if (p:ℕ)%12=1 then 1+z p else 1) =
    ∑' k : ℕ, squarefreeSplit.indicator z ((p:ℕ)^k)
  have hsumm : Summable (fun k : ℕ => squarefreeSplit.indicator z ((p:ℕ)^k)) :=
    (supportDirichletSeries_summable squarefreeSplit hs).of_norm.comp_injective
      (Nat.pow_right_injective p.prop.one_lt)
  rw [hsumm.tsum_eq_zero_add, tsum_eq_single 0]
  · have hprime : (p:ℕ) ∈ squarefreeSplit ↔ (p:ℕ)%12 = 1 := by
      simpa using squarefreeSplit_prime_pow p.prop (k := 1) (by decide)
    by_cases hp : (p:ℕ)%12 = 1 <;> simp [Set.indicator, h1, hprime, hp, z]
  · intro k hk
    apply Set.indicator_of_not_mem
    intro hmem
    have := ((squarefreeSplit_prime_pow p.prop (Nat.succ_ne_zero k)).mp hmem).1
    omega

open scoped LSeries.notation

/-- The principal character modulo 6 supplies exactly the square factors away
from 2 and 3 in the complex Dirichlet series of the common support. -/
theorem squarefreeSplit_mul_principal_LSeries {s : ℂ} (hs : 1 < s.re) :
    supportDirichletSeries squarefreeSplit s * LSeries ↗(1 : DirichletCharacter ℂ 6) (2*s) =
      supportDirichletSeries commonSupport s := by
  let χ := (1 : DirichletCharacter ℂ 6)
  have hs2 : 1 < (2*s).re := by rw [two_mul, Complex.add_re]; linarith
  have hprod := (squarefreeSplit_dirichlet_hasProd hs).mul (χ.LSeries_eulerProduct_hasProd hs2)
  apply HasProd.unique (f := fun p : Nat.Primes => commonDirichletFactor p s) _ (commonSupport_dirichlet_hasProd hs)
  apply hprod.congr_fun
  intro p
  let t : ℕ := p
  have hp : t.Prime := p.prop
  let x := (t:ℂ)^(-s)
  have hpow : (t:ℂ)^(-(2*s)) = x^2 := by
    rw [← mul_neg]
    exact Complex.cpow_nat_mul _ 2 _
  change commonDirichletFactor t s =
    (if t%12=1 then 1+x else 1)*(1-χ t*(t:ℂ)^(-(2*s)))⁻¹
  rw [hpow]
  by_cases hb : t=2 ∨ t=3
  · have hnunit : ¬ IsUnit (t : ZMod 6) := by
      rw [ZMod.isUnit_iff_coprime]
      rcases hb with h | h <;> rw [h] <;> decide
    have hmod : t%12 ≠ 1 := by rcases hb with h | h <;> rw [h] <;> decide
    simp [commonDirichletFactor, hb, hmod, MulChar.map_nonunit χ hnunit]
  · have hcop : t.Coprime 6 := by
      rw [hp.coprime_iff_not_dvd, show 6 = 2*3 by decide, hp.dvd_mul,
        Nat.prime_dvd_prime_iff_eq hp Nat.prime_two, Nat.prime_dvd_prime_iff_eq hp Nat.prime_three]
      exact hb
    have hχ : χ (t:ZMod 6) = 1 := MulChar.one_apply ((ZMod.isUnit_iff_coprime t 6).mpr hcop)
    by_cases hmod : t%12 = 1
    · have hx : ‖x‖ < 1 := (summable_riemannZetaSummand hs).of_norm.norm_lt_one
          (f := (riemannZetaSummandHom (ne_zero_of_one_lt_re hs)).toMonoidHom) hp.one_lt
      have hx1 : 1+x ≠ 0 := by
        intro hz
        have he : x = -1 := by linear_combination hz
        simp [he] at hx
      simp only [commonDirichletFactor, hb, hmod, if_false, if_true, hχ, one_mul]
      change (1-x)⁻¹ = (1+x)*(1-x^2)⁻¹
      rw [show 1-x^2 = (1-x)*(1+x) by ring, mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ hx1,
        one_mul]
    · simp [commonDirichletFactor, hb, hmod, hχ, x]

end Eta26Support
