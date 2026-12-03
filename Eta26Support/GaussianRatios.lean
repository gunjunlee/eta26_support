import Eta26Support.GaussianLifts

/-! # Gaussian ratios in split residue coordinates

The ratio map on a pair of units has fibers of constant size. For the four
Gaussian roots this yields the exact local factor in the ray-class count.
-/

namespace Eta26Support

open Finset
open scoped Classical

/-- For any subset of a finite group, the number of pairs with ratio in the
subset is its cardinality times the group order. -/
theorem ratio_fiber_count {G : Type*} [Group G] [Fintype G] [DecidableEq G] (S : Finset G) :
    (univ.filter fun z : G × G => z.1 / z.2 ∈ S).card = S.card * Fintype.card G := by
  calc
    _ = (S ×ˢ (univ : Finset G)).card := by
      refine Finset.card_bij' (fun z _ => (z.1 / z.2, z.2)) (fun z _ => (z.1 * z.2, z.2))
        ?_ ?_ ?_ ?_
      · intro z hz
        simpa using hz
      · intro z hz
        simpa using hz
      · intro z _
        simp
      · intro z _
        simp
    _ = _ := by simp

/-- Each root of the Gaussian congruence is already a unit. -/
private theorem gaussian_unit_root_count (a : ℕ) (ha : 0 < a) :
    (univ.filter fun u : (ZMod (17 ^ a))ˣ => (u : ZMod (17 ^ a)) ^ 12 = -1).card = 4 := by
  rw [← gaussian_roots_prime_power a ha]
  refine Finset.card_bij
    (s := univ.filter fun u : (ZMod (17 ^ a))ˣ => (u : ZMod (17 ^ a)) ^ 12 = -1)
    (t := univ.filter fun r : ZMod (17 ^ a) => r ^ 12 = -1)
    (fun u _ => (u : ZMod (17 ^ a))) ?_ ?_ ?_
  · intro u hu
    simpa using hu
  · intro _ _ _ _ heq
    exact Units.ext heq
  · intro r hr
    have h := (mem_filter.1 hr).2
    have hu : IsUnit r := (isUnit_pow_iff (by decide : 12 ≠ 0)).1 (by rw [h]; simp)
    exact ⟨hu.unit, mem_filter.2 ⟨mem_univ _, by simpa using h⟩, hu.unit_spec⟩

/-- The Gaussian root test on a pair of invertible split coordinates admits
exactly four choices of numerator for every choice of denominator. -/
theorem gaussian_ratio_count (a : ℕ) (ha : 0 < a) :
    (univ.filter fun z : (ZMod (17 ^ a))ˣ × (ZMod (17 ^ a))ˣ =>
      (((z.1 / z.2 : (ZMod (17 ^ a))ˣ) : ZMod (17 ^ a)) ^ 12 = -1)).card =
      4 * Nat.totient (17 ^ a) := by
  let S := univ.filter fun u : (ZMod (17 ^ a))ˣ => (u : ZMod (17 ^ a)) ^ 12 = -1
  have hcard : S.card = 4 := gaussian_unit_root_count a ha
  simpa [S, ZMod.card_units_eq_totient] using (ratio_fiber_count S).trans
    (congrArg (fun n => n * Fintype.card (ZMod (17 ^ a))ˣ) hcard)

/-- Relative frequency of the Gaussian test on all pairs of split unit
coordinates. This is the finite group calculation used by ray-class equidistribution. -/
theorem gaussian_ratio_frequency (a : ℕ) (ha : 0 < a) :
    ((univ.filter fun z : (ZMod (17 ^ a))ˣ × (ZMod (17 ^ a))ˣ =>
      (((z.1 / z.2 : (ZMod (17 ^ a))ˣ) : ZMod (17 ^ a)) ^ 12 = -1)).card : ℚ) /
      Fintype.card ((ZMod (17 ^ a))ˣ × (ZMod (17 ^ a))ˣ) =
      1 / (4 * (17 : ℚ) ^ (a - 1)) := by
  rw [gaussian_ratio_count a ha, Fintype.card_prod, ZMod.card_units_eq_totient,
    Nat.totient_prime_pow (by decide : Nat.Prime 17) ha]
  norm_num
  field_simp
  ring

end Eta26Support
