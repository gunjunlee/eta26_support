import Eta26Support.Cancellation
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

/-- The expansion on the CM index. The three norm-count errors and the
finite-deletion limits are the inputs from Selberg–Delange. Cancellation at the
intersection scale follows from the positive-valuation prime sum. -/
theorem trace_two_term_expansion {K : Type*} [Field K]
    (E G : ℕ → K) (v : ℕ → ℕ → ℤ)
    (hEs : ∀ n, E n ≠ 0 ↔ n ∈ eisensteinSupport)
    (hGs : ∀ n, G n ≠ 0 ↔ n ∈ gaussianSupport)
    (hval : ∀ n ∈ commonSupport, E n = G n → valuationSum v n = 0)
    (hv : ∀ p, p.Prime → p % 12 = 1 → 0 ≤ v p 1)
    (KG KE KB c : ℝ) (hc : 0 ≤ c)
    (hE : (fun Y => cutoffCount eisensteinSupport Y - (1/4 : ℝ) * KE * primaryScale Y) =O[atTop]
      logarithmicScale 1)
    (hG : (fun Y => cutoffCount gaussianSupport Y - (2/9 : ℝ) * KG * primaryScale Y) =O[atTop]
      logarithmicScale 1)
    (hB : (fun Y => cutoffCount commonSupport Y - KB * secondaryScale Y) =O[atTop]
      logarithmicScale (7/4))
    (hd : FiniteDeletionEstimates v c)
    (hrecip : Tendsto (fun j => ∑ p ∈ positivePrimeWindow v j, 1 / (p : ℝ)) atTop atTop) :
    (fun Y => cutoffCount {n | E n ≠ G n} Y -
        (((2/9 : ℝ) * KG + (1/4 : ℝ) * KE) * primaryScale Y - KB * secondaryScale Y))
      =o[atTop] secondaryScale := by
  have hcanc : cutoffCount {n | E n ≠ 0 ∧ E n = G n} =o[atTop] secondaryScale := by
    apply cancellation_isLittleO v hc hv _ hd hrecip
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

/-- The claimed expansion for the actual eta coefficients. Its inputs are
the CM coefficient and support identities, local valuation data, the prime
distribution, and Selberg–Delange estimates for the norm and deletion counts. -/
theorem two_term_expansion {K : Type*} [Field K] [CharZero K]
    (E G : ℕ → K) (w : K → ℤ)
    (hcm : ∀ n, (16308864 : K) * (etaCoefficient n : K) = E (12*n+13) - G (12*n+13))
    (hE1 : E 1 = 1) (hG1 : G 1 = 1)
    (hEmul : ∀ a b, a.Coprime b → E (a*b) = E a * E b)
    (hGmul : ∀ a b, a.Coprime b → G (a*b) = G a * G b)
    (hw : ∀ x y, x ≠ 0 → y ≠ 0 → w (x*y) = w x + w y)
    (hEs : ∀ n, n % 12 = 1 → (E n ≠ 0 ↔ n ∈ eisensteinSupport))
    (hGs : ∀ n, n % 12 = 1 → (G n ≠ 0 ↔ n ∈ gaussianSupport))
    (hv : ∀ p, p.Prime → p % 12 = 1 → 0 ≤ w (G p) - w (E p))
    (KG KE KB c : ℝ) (hc : 0 ≤ c)
    (hE : (fun Y => cutoffCount eisensteinSupport Y - (1/4 : ℝ) * KE * primaryScale Y) =O[atTop]
      logarithmicScale 1)
    (hG : (fun Y => cutoffCount gaussianSupport Y - (2/9 : ℝ) * KG * primaryScale Y) =O[atTop]
      logarithmicScale 1)
    (hB : (fun Y => cutoffCount commonSupport Y - KB * secondaryScale Y) =O[atTop]
      logarithmicScale (7/4))
    (hd : FiniteDeletionEstimates (tracePrimeValuation E G w) c)
    (hprimeDensity : Tendsto (fun j =>
      ((positivePrimeWindow (tracePrimeValuation E G w) j).card : ℝ) /
        (primeCountWindow Nat.Prime j).card) atTop (𝓝 (1/16 : ℝ))) :
    (fun X : ℝ => etaNonzeroCount X -
      (((8/3 : ℝ) * KG + 3 * KE) * (X / (Real.log X) ^ (1/2 : ℝ)) -
        (12 * KB) * (X / (Real.log X) ^ (3/4 : ℝ)))) =o[atTop]
      (fun X => X / (Real.log X) ^ (3/4 : ℝ)) := by
  classical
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
  have hv₁ : ∀ p, p.Prime → p % 12 = 1 → 0 ≤ v p 1 := by
    intro p hp hm
    simpa [v, tracePrimeValuation] using hv p hp hm
  have hrecip : Tendsto (fun j => ∑ p ∈ positivePrimeWindow v j, 1 / (p : ℝ)) atTop atTop :=
    prime_reciprocal_diverges_of_relative_density
      (fun p => p.Prime ∧ p % 12 = 1 ∧ 0 < v p 1) (1/16 : ℝ) (by norm_num) hprimeDensity
  have hexp := trace_two_term_expansion E₁ G₁ v hE₁ hG₁ hval hv₁ KG KE KB c hc hE hG hB hd hrecip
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
