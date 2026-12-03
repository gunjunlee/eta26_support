import Eta26Support.CMPrimePowers
import Eta26Support.CMRayBridge
import Eta26Support.FiniteDeletion
import Eta26Support.LogNormalization
import Eta26Support.NormConstants
import Eta26Support.SquarefreeTransfer
import Eta26Support.SupportEulerProduct
import Eta26Support.EtaProduct
import Eta26Support.GaussianRatios
import Eta26Support.NormSupports
import Eta26Support.PrimeDensity
import Eta26Support.Reindex
import Eta26Support.TraceValuation

/-! # Counting the support of the twenty-sixth eta power

The CM decomposition supplies two coefficient functions. The finite identities below
apply to their difference and to the additive valuations on their common support.
-/

namespace Eta26Support

open Finset Filter Asymptotics
open scoped BigOperators Topology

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

private theorem cutoffCount_filter (S : Set ℕ) [DecidablePred (· ∈ S)] (Y : ℝ) :
    ((cutoff Set.univ Y).filter (fun n => n ∈ S)) = cutoff S Y := by
  classical
  ext n
  simp [cutoff]

private theorem trace_count_identity {K : Type*} [Field K]
    (E G : ℕ → K)
    (hEs : ∀ n, E n ≠ 0 ↔ n ∈ eisensteinSupport)
    (hGs : ∀ n, G n ≠ 0 ↔ n ∈ gaussianSupport) (Y : ℝ) :
    cutoffCount {n | E n ≠ G n} Y + cutoffCount commonSupport Y +
      cutoffCount {n | E n ≠ 0 ∧ E n = G n} Y =
      cutoffCount eisensteinSupport Y + cutoffCount gaussianSupport Y := by
  classical
  have hEset : {n | E n ≠ 0} = eisensteinSupport := Set.ext hEs
  have hGset : {n | G n ≠ 0} = gaussianSupport := Set.ext hGs
  have hBoth : {n | E n ≠ 0 ∧ G n ≠ 0} = commonSupport := by
    rw [← gaussianSupport_inter_eisensteinSupport]
    ext n
    simp only [Set.mem_setOf_eq, Set.mem_inter_iff, hEs, hGs, and_comm]
  have h := support_count (cutoff Set.univ Y) E G
  change
    ((cutoff Set.univ Y).filter (fun n => n ∈ {a | E a ≠ G a})).card +
      ((cutoff Set.univ Y).filter (fun n => n ∈ {a | E a ≠ 0 ∧ G a ≠ 0})).card +
      ((cutoff Set.univ Y).filter (fun n => n ∈ {a | E a ≠ 0 ∧ E a = G a})).card =
    ((cutoff Set.univ Y).filter (fun n => n ∈ {a | E a ≠ 0})).card +
      ((cutoff Set.univ Y).filter (fun n => n ∈ {a | G a ≠ 0})).card at h
  simp only [cutoffCount_filter, hEset, hGset, hBoth] at h
  unfold cutoffCount
  exact_mod_cast h

/-- The expansion on the CM index. The common-support estimate also gives the
squarefree and finite-deletion limits. The positive-valuation prime sum then
implies that cancellations are negligible at the intersection scale. -/
theorem trace_two_term_expansion {K : Type*} [Field K]
    (E G : ℕ → K) (v : ℕ → ℕ → ℤ)
    (hEs : ∀ n, E n ≠ 0 ↔ n ∈ eisensteinSupport)
    (hGs : ∀ n, G n ≠ 0 ↔ n ∈ gaussianSupport)
    (hval : ∀ n ∈ commonSupport, E n = G n → valuationSum v n = 0)
    (hv : ∀ p, p.Prime → p % 12 = 1 → 0 ≤ v p 1)
    (KG KE KB : ℝ)
    (hE : (fun Y => cutoffCount eisensteinSupport Y - (1/4 : ℝ) * KE * primaryScale Y) =O[atTop]
      logarithmicScale 1)
    (hG : (fun Y => cutoffCount gaussianSupport Y - (2/9 : ℝ) * KG * primaryScale Y) =O[atTop]
      logarithmicScale 1)
    (hB : (fun Y => cutoffCount commonSupport Y - KB * secondaryScale Y) =O[atTop]
      logarithmicScale (7/4))
    (hrecip : Tendsto (fun j => ∑ p ∈ positivePrimeWindow v j, 1 / (p : ℝ)) atTop atTop) :
    (fun Y => cutoffCount {n | E n ≠ G n} Y -
        (((2/9 : ℝ) * KG + (1/4 : ℝ) * KE) * primaryScale Y - KB * secondaryScale Y))
      =o[atTop] secondaryScale := by
  have hfree := squarefree_limit_from_common_count hB
  have hnonneg : 0 ≤ KB * (9 / Real.pi^2) := by
    apply ge_of_tendsto hfree
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with Y hY
    exact div_nonneg (cutoffCount_nonneg _ _) (secondaryScale_pos hY).le
  have hdeletion := finiteDeletionEstimates_of_squarefree_limit v hfree
  have hcanc : cutoffCount {n | E n ≠ 0 ∧ E n = G n} =o[atTop] secondaryScale := by
    apply cancellation_isLittleO v hnonneg hv _ hdeletion hrecip
    intro n hn
    have hg : G n ≠ 0 := hn.2 ▸ hn.1
    have hb := (hGs n).mp hg
    have he := (hEs n).mp hn.1
    have hcommon : n ∈ commonSupport :=
      gaussianSupport_inter_eisensteinSupport ▸ ⟨hb, he⟩
    exact ⟨hcommon, hval n hcommon hn.2⟩
  have h1 : logarithmicScale 1 =o[atTop] secondaryScale :=
    logarithmicScale_isLittleO (by norm_num : (3/4 : ℝ) < 1)
  have h2 : logarithmicScale (7/4) =o[atTop] secondaryScale :=
    logarithmicScale_isLittleO (by norm_num : (3/4 : ℝ) < 7/4)
  have hE' := hE.trans_isLittleO h1
  have hG' := hG.trans_isLittleO h1
  have hB' := hB.trans_isLittleO h2
  convert ((hG'.add hE').sub hB').sub hcanc using 1
  funext Y
  dsimp
  linear_combination trace_count_identity E G hEs hGs Y

/-- Number of nonzero eta coefficients through the real cutoff. -/
noncomputable def etaNonzeroCount (X : ℝ) : ℝ := by
  classical
  exact (((Finset.range (⌊X⌋₊ + 1)).filter (fun n => etaCoefficient n ≠ 0)).card : ℝ)

/-- The difference of valuations of the two raw CM coefficients at a prime power. -/
def tracePrimeValuation {K : Type*} (E G : ℕ → K) (w : K → ℤ) (p a : ℕ) : ℤ :=
  w (G (p^a)) - w (E (p^a))

/-- The expansion for the actual eta coefficients given the CM coefficient
identity and prime-power laws, the valuation and prime distribution data,
and Selberg–Delange estimates for the three norm counts. -/
theorem two_term_expansion {K R k : Type*} [Field K] [CharZero K]
    [CommRing R] [Field k] [Fintype k]
    (E G : ℕ → K) (w : K → ℤ)
    (hcm : ∀ n, (16308864 : K) * (etaCoefficient n : K) = E (12*n+13) - G (12*n+13))
    (hE1 : E 1 = 1) (hG1 : G 1 = 1)
    (hEmul : ∀ a b, a.Coprime b → E (a*b) = E a * E b)
    (hGmul : ∀ a b, a.Coprime b → G (a*b) = G a * G b)
    (hw : ∀ x y, x ≠ 0 → y ≠ 0 → w (x*y) = w x + w y)
    (hElocal : CMPrimePowerLaws E (fun p => p % 3 = 2))
    (hGlocal : CMPrimePowerLaws G (fun p => p % 4 = 3))
    (ray : GaussianRayDistribution)
    (residues : CMResiduesAtSeventeen (R := R) (k := k) E G w ray.base)
    (hE : (fun Y => cutoffCount eisensteinSupport Y -
      (1/4 : ℝ) * eisensteinNormConstant * unshiftedLogarithmicScale (1/2) Y) =O[atTop]
      unshiftedLogarithmicScale 1)
    (hG : (fun Y => cutoffCount gaussianSupport Y -
      (2/9 : ℝ) * gaussianNormConstant * unshiftedLogarithmicScale (1/2) Y) =O[atTop]
      unshiftedLogarithmicScale 1)
    (hB : (fun Y => cutoffCount commonSupport Y -
      commonNormConstant * unshiftedLogarithmicScale (3/4) Y) =O[atTop]
      unshiftedLogarithmicScale (7/4)) :
    (fun X : ℝ => etaNonzeroCount X -
      (((8/3 : ℝ) * gaussianNormConstant + 3 * eisensteinNormConstant) *
        (X / (Real.log X) ^ (1/2 : ℝ)) -
        (12 * commonNormConstant) * (X / (Real.log X) ^ (3/4 : ℝ)))) =o[atTop]
      (fun X => X / (Real.log X) ^ (3/4 : ℝ)) := by
  classical
  have hEs := eisenstein_trace_support E hE1 hEmul hElocal
  have hGs := gaussian_trace_support G hG1 hGmul hGlocal
  let E₁ : ℕ → K := fun n => if n % 12 = 1 then E n else 0
  let G₁ : ℕ → K := fun n => if n % 12 = 1 then G n else 0
  let v := tracePrimeValuation E G w
  have hE₁ : ∀ n, E₁ n ≠ 0 ↔ n ∈ eisensteinSupport := by
    intro n
    by_cases hn : n % 12 = 1
    · simpa only [E₁, if_pos hn] using hEs n hn
    · simp [E₁, eisensteinSupport, hn]
  have hG₁ : ∀ n, G₁ n ≠ 0 ↔ n ∈ gaussianSupport := by
    intro n
    by_cases hn : n % 12 = 1
    · simpa only [G₁, if_pos hn] using hGs n hn
    · simp [G₁, gaussianSupport, hn]
  have hval : ∀ n ∈ commonSupport, E₁ n = G₁ n → valuationSum v n = 0 := by
    intro n hn heq
    have hm := commonSupport_mod_twelve hn
    have he : n ∈ eisensteinSupport :=
      ((show n ∈ gaussianSupport ∩ eisensteinSupport from
        gaussianSupport_inter_eisensteinSupport.symm ▸ hn)).2
    have hEne := (hEs _ hm).2 he
    have h := valuationSum_eq_zero_of_traces_eq E G w hE1 hG1 hEmul hGmul hw hn.1 hEne
      (by simpa only [E₁, G₁, if_pos hm] using heq)
    exact h
  have hlocal (p : ℕ) (hp : p.Prime) (hm : p % 12 = 1) :
      0 ≤ v p 1 ∧ (gaussianRootTest (ray.base p) ↔ 0 < v p 1) := by
    have hmod3 : p % 3 = 1 := by omega
    have hmod4 : p % 4 = 1 := by omega
    have hEp : E p ≠ 0 := (hEs p hm).2 (by
      refine ⟨hm, ?_⟩
      intro q hq hqmod
      rw [hp.primeFactors, Finset.mem_singleton] at hq
      subst q
      omega)
    have hGp : G p ≠ 0 := (hGs p hm).2 (by
      refine ⟨hm, ?_⟩
      intro q hq hqmod
      rw [hp.primeFactors, Finset.mem_singleton] at hq
      subst q
      omega)
    simpa only [v, tracePrimeValuation, pow_one] using
      residues.valuation_and_root hp hm hEp hGp
  have hprimeDensity := positivePrimeWindow_density_of_ray_classes
    (v := v) ⟨ray, fun p hp hm => (hlocal p hp hm).2⟩
  have hv₁ (p : ℕ) (hp : p.Prime) (hm : p % 12 = 1) : 0 ≤ v p 1 :=
    (hlocal p hp hm).1
  have hrecip : Tendsto (fun j => ∑ p ∈ positivePrimeWindow v j, 1 / (p : ℝ)) atTop atTop :=
    prime_reciprocal_diverges_of_relative_density
      (fun p => p.Prime ∧ p % 12 = 1 ∧ 0 < v p 1) (1/16 : ℝ) (by norm_num) hprimeDensity
  have hEreg := regularize_count_error (a := (1/2 : ℝ)) (b := (1 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hE
  have hGreg := regularize_count_error (a := (1/2 : ℝ)) (b := (1 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hG
  have hBreg := regularize_count_error (a := (3/4 : ℝ)) (b := (7/4 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hB
  have hexp := trace_two_term_expansion E₁ G₁ v hE₁ hG₁ hval hv₁
    gaussianNormConstant eisensteinNormConstant commonNormConstant hEreg hGreg hBreg hrecip
  have haff := eta_expansion_reindex _ _ _ hexp
  have hset : {u | E₁ u ≠ G₁ u} = {u | u % 12 = 1 ∧ E u ≠ G u} := by
    ext u
    by_cases hu : u % 12 = 1 <;> simp [E₁, G₁, hu]
  have hcount (X : ℝ) (hX : 0 ≤ X) :
      cutoffCount {u | E₁ u ≠ G₁ u} (12*X+13) = etaNonzeroCount X := by
    rw [hset, cutoffCount_eta_coefficients E G (fun n => (etaCoefficient n : K))
      16308864 (by norm_num) (hE1.trans hG1.symm) hcm hX]
    simp [etaNonzeroCount]
  apply haff.congr' _ (EventuallyEq.rfl)
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with X hX
  rw [hcount X hX]
  ring

end Eta26Support
