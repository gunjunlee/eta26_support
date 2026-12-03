import Eta26Support.Cancellation
import Eta26Support.GaussianRatios
import Eta26Support.PrimeDensity

/-! # Passing from Gaussian ray classes to rational prime counts

Each jointly split prime has two prime ideals and four Gaussian units per
ideal. Equidistribution counts the eight labelled choices with multiplicity.
The Gaussian root condition is invariant under all of them.
-/

namespace Eta26Support

open Filter Finset
open scoped BigOperators Topology

abbrev GaussianPair17 := (ZMod 17)ˣ × (ZMod 17)ˣ
abbrev GaussianChoice := Bool × Fin 4

private instance : Fact (Nat.Prime 17) := ⟨by decide⟩

/-- Under the split embedding, the two coordinates of i are 4 and -4. -/
private def gaussianI17 : (ZMod 17)ˣ := Units.mkOfMulEqOne 4 13 (by decide)

/-- Swap the split coordinates under conjugation, then multiply by a power of i. -/
def gaussianChoiceCoordinates (z : GaussianPair17) (choice : GaussianChoice) : GaussianPair17 :=
  let w := if choice.1 then z.swap else z
  (gaussianI17 ^ choice.2.val * w.1, (-gaussianI17) ^ choice.2.val * w.2)

def gaussianRootTest (z : GaussianPair17) : Prop :=
  ((z.1 / z.2 : (ZMod 17)ˣ) : ZMod 17) ^ 12 = -1

instance (z : GaussianPair17) : Decidable (gaussianRootTest z) :=
  inferInstanceAs (Decidable (_ = _))

private theorem gaussian_test_trace (z : GaussianPair17) :
    gaussianRootTest z ↔ (z.1 : ZMod 17) ^ 12 + (z.2 : ZMod 17) ^ 12 = 0 := by
  unfold gaussianRootTest
  rw [Units.val_div_eq_div_val, div_pow, div_eq_iff (pow_ne_zero _ z.2.ne_zero), neg_one_mul]
  exact eq_neg_iff_add_eq_zero

/-- Multiplying by any Gaussian unit and choosing either prime ideal leave
the trace test unchanged. -/
theorem gaussianRootTest_choice (z : GaussianPair17) (choice : GaussianChoice) :
    gaussianRootTest (gaussianChoiceCoordinates z choice) ↔ gaussianRootTest z := by
  have hpow (w : (ZMod 17)ˣ) (n : ℕ) (hw : (w : ZMod 17) ^ 12 = 1) :
      ((w ^ n : (ZMod 17)ˣ) : ZMod 17) ^ 12 = 1 := by
    rw [Units.val_pow_eq_pow_val, ← pow_mul, Nat.mul_comm, pow_mul, hw, one_pow]
  have hp := hpow gaussianI17 choice.2.val (by decide)
  have hm := hpow (-gaussianI17) choice.2.val (by decide)
  rw [gaussian_test_trace, gaussian_test_trace]
  rcases choice with ⟨b,i⟩
  cases b <;> simp [gaussianChoiceCoordinates, mul_pow, ← Units.val_pow_eq_pow_val, hp, hm, add_comm] at *

/-- Rational primes through N which split in both CM fields. -/
def jointSplitPrimeWindow (N : ℕ) : Finset ℕ :=
  primeCountWindow (fun p => p.Prime ∧ p % 12 = 1) N

/-- Number of labelled choices with a prescribed residue pair. Repetitions of
a residue pair for the same prime count once per choice that realizes it. -/
def gaussianRayPairHits (base : ℕ → GaussianPair17) (N : ℕ) (z : GaussianPair17) : ℕ :=
  (((jointSplitPrimeWindow N) ×ˢ (univ : Finset GaussianChoice)).filter fun pc =>
    gaussianChoiceCoordinates (base pc.1) pc.2 = z).card

/-- Arithmetic inputs at modulus 17. The ray-class prime theorem concerns
all generators of both prime ideals, encoded by their eight labelled choices. -/
structure GaussianRayDistribution where
  base : ℕ → GaussianPair17
  equidistributed : ∀ z, Tendsto (fun N => (gaussianRayPairHits base N z : ℝ) /
    (8 * (jointSplitPrimeWindow N).card)) atTop (𝓝 (1 / 256 : ℝ))
  split_density : Tendsto (fun N => ((jointSplitPrimeWindow N).card : ℝ) /
    (primeCountWindow Nat.Prime N).card) atTop (𝓝 (1 / 4 : ℝ))

/-- Identify the local root test with positivity of the valuation at a split prime. -/
structure GaussianRayClassData (v : ℕ → ℕ → ℤ) extends GaussianRayDistribution where
  detects : ∀ p, p.Prime → p % 12 = 1 → (gaussianRootTest (base p) ↔ 0 < v p 1)

private theorem mem_positive_iff {v : ℕ → ℕ → ℤ} {p N : ℕ} :
    p ∈ positivePrimeWindow v N ↔ p ∈ jointSplitPrimeWindow N ∧ 0 < v p 1 := by
  simp only [positivePrimeWindow, jointSplitPrimeWindow, primeCountWindow, mem_filter]
  tauto

/-- Summing the successful residue classes counts each positive-valuation
rational prime precisely eight times. -/
theorem gaussianRayPairHits_total {v : ℕ → ℕ → ℤ} (base : ℕ → GaussianPair17)
    (hdet : ∀ p, p.Prime → p % 12 = 1 → (gaussianRootTest (base p) ↔ 0 < v p 1))
    (N : ℕ) :
    (∑ z ∈ univ.filter gaussianRootTest, gaussianRayPairHits base N z) =
      8 * (positivePrimeWindow v N).card := by
  let allLabels := jointSplitPrimeWindow N ×ˢ (univ : Finset GaussianChoice)
  let posLabels := positivePrimeWindow v N ×ˢ (univ : Finset GaussianChoice)
  let f (pc : ℕ × GaussianChoice) := gaussianChoiceCoordinates (base pc.1) pc.2
  have htest {pc : ℕ × GaussianChoice} (hp : pc ∈ allLabels) :
      gaussianRootTest (f pc) ↔ 0 < v pc.1 1 := by
    have h := (mem_product.1 hp).1
    have hp' := (mem_filter.1 h).2
    exact (gaussianRootTest_choice ..).trans (hdet _ hp'.1 hp'.2)
  have hlabels (pc : ℕ × GaussianChoice) :
      pc ∈ posLabels ↔ pc ∈ allLabels ∧ gaussianRootTest (f pc) := by
    simp only [posLabels, allLabels, mem_product, mem_univ, and_true, mem_positive_iff]
    exact and_congr_right fun hp => (htest (mem_product.2 ⟨hp, mem_univ _⟩)).symm
  have hfib (z : GaussianPair17) (hz : z ∈ univ.filter gaussianRootTest) :
      gaussianRayPairHits base N z = (posLabels.filter fun pc => f pc = z).card := by
    unfold gaussianRayPairHits
    apply congrArg Finset.card
    ext pc
    change (pc ∈ allLabels.filter fun x => f x = z) ↔ _
    simp only [mem_filter, hlabels]
    constructor
    · rintro ⟨hp, he⟩
      exact ⟨⟨hp, he ▸ (mem_filter.1 hz).2⟩, he⟩
    · tauto
  calc
    _ = ∑ z ∈ univ.filter gaussianRootTest, (posLabels.filter fun pc => f pc = z).card :=
      sum_congr rfl hfib
    _ = posLabels.card := (card_eq_sum_card_fiberwise (fun pc hp =>
      mem_filter.2 ⟨mem_univ _, ((hlabels pc).1 hp).2⟩)).symm
    _ = _ := by
      simp [posLabels, GaussianChoice, mul_comm]

private theorem successful_pair_count : (univ.filter gaussianRootTest).card = 64 := by
  have h := gaussian_ratio_count 1 (by decide)
  norm_num [Nat.totient_prime (by decide : Nat.Prime 17)] at h
  exact h

/-- The finite residue frequencies and the density of the jointly split primes
give density 1/16 among all rational primes for the actual valuation test. -/
theorem positivePrimeWindow_density_of_ray_classes {v : ℕ → ℕ → ℤ} (h : GaussianRayClassData v) :
    Tendsto (fun N => ((positivePrimeWindow v N).card : ℝ) /
      (primeCountWindow Nat.Prime N).card) atTop (𝓝 (1 / 16 : ℝ)) := by
  have hsum : Tendsto (fun N => ∑ z ∈ univ.filter gaussianRootTest,
      (gaussianRayPairHits h.base N z : ℝ) / (8 * (jointSplitPrimeWindow N).card)) atTop
      (𝓝 (∑ _z ∈ univ.filter gaussianRootTest, (1 / 256 : ℝ))) :=
    tendsto_finset_sum _ (fun z _ => h.equidistributed z)
  have hrel : Tendsto (fun N => ((positivePrimeWindow v N).card : ℝ) /
      (jointSplitPrimeWindow N).card) atTop (𝓝 (1 / 4 : ℝ)) := by
    have hc : (∑ _z ∈ univ.filter gaussianRootTest, (1 / 256 : ℝ)) = 1 / 4 := by
      simp [successful_pair_count]
      norm_num
    rw [hc] at hsum
    apply hsum.congr
    intro N
    rw [← sum_div, ← Nat.cast_sum, gaussianRayPairHits_total h.base h.detects, Nat.cast_mul]
    exact mul_div_mul_left _ _ (by norm_num : (8 : ℝ) ≠ 0)
  have ht := hrel.mul h.split_density
  norm_num at ht
  apply ht.congr'
  filter_upwards [eventually_ge_atTop 13] with N hN
  have h13 : 13 ∈ jointSplitPrimeWindow N := by
    apply mem_filter.2
    exact ⟨mem_range.2 (by omega), by decide⟩
  have hj : (((jointSplitPrimeWindow N).card : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (card_pos.2 ⟨13, h13⟩).ne'
  field_simp

end Eta26Support
