import Mathlib.NumberTheory.SumPrimeReciprocals
import Mathlib.Tactic

/-! Positive relative prime density implies divergence of the reciprocal sum. -/

namespace Eta26Support

open Filter Finset
open scoped BigOperators Topology

/-- The members of a predicate through the inclusive cutoff `N`. -/
def primeCountWindow (P : ℕ → Prop) [DecidablePred P] (N : ℕ) : Finset ℕ :=
  (Finset.range (N+1)).filter P

private noncomputable def windowCount (P : ℕ → Prop) [DecidablePred P] (N : ℕ) : ℝ :=
  (primeCountWindow P N).card

private noncomputable def windowReciprocal (P : ℕ → Prop) [DecidablePred P] (N : ℕ) : ℝ :=
  ∑ p ∈ primeCountWindow P N, 1/(p:ℝ)

private theorem primeCountWindow_succ (P : ℕ → Prop) [DecidablePred P] (N : ℕ) :
    primeCountWindow P (N+1) =
      if P (N+1) then insert (N+1) (primeCountWindow P N) else primeCountWindow P N := by
  unfold primeCountWindow
  rw [Finset.range_add_one (n := N+1), Finset.filter_insert]

private theorem succ_not_mem_countWindow (P : ℕ → Prop) [DecidablePred P] (N : ℕ) :
    N+1 ∉ primeCountWindow P N := by simp [primeCountWindow]

private theorem windowCount_succ (P : ℕ → Prop) [DecidablePred P] (N : ℕ) :
    windowCount P (N+1) = windowCount P N + (if P (N+1) then 1 else 0) := by
  unfold windowCount
  rw [primeCountWindow_succ]
  split_ifs <;> simp [succ_not_mem_countWindow]

private theorem windowReciprocal_succ (P : ℕ → Prop) [DecidablePred P] (N : ℕ) :
    windowReciprocal P (N+1) = windowReciprocal P N +
      (if P (N+1) then 1 else 0)/((N:ℝ)+1) := by
  unfold windowReciprocal
  rw [primeCountWindow_succ]
  split_ifs <;> simp [succ_not_mem_countWindow, add_comm]

private theorem all_prime_reciprocal_tendsto : Tendsto (windowReciprocal Nat.Prime) atTop atTop := by
  have h := (not_summable_iff_tendsto_nat_atTop_of_nonneg
    (f := Set.indicator {p : ℕ | p.Prime} (fun p => 1/(p:ℝ)))
    (fun p => Set.indicator_nonneg (fun _ _ => by positivity) _)).mp not_summable_one_div_on_primes
  have hstep : Tendsto (fun N : ℕ => N+1) atTop atTop :=
    tendsto_atTop_mono (fun N => Nat.le_succ N) tendsto_id
  convert h.comp hstep using 1
  ext N
  simp [windowReciprocal, primeCountWindow, Finset.sum_filter, Set.indicator, Function.comp_def]

/-- Abel summation transfers an eventual positive lower bound on relative
prime counts to divergence of the reciprocal sum. -/
theorem prime_reciprocal_diverges_of_count_lower (P : ℕ → Prop) [DecidablePred P]
    (δ : ℝ) (hδ : 0 < δ)
    (hlower : ∀ᶠ N : ℕ in atTop,
      δ * (primeCountWindow Nat.Prime N).card ≤ ((primeCountWindow P N).card : ℝ)) :
    Tendsto (fun N => ∑ p ∈ primeCountWindow P N, 1/(p:ℝ)) atTop atTop := by
  let D : ℕ → ℝ := fun N => windowCount P N - δ*windowCount Nat.Prime N
  let H : ℕ → ℝ := fun N => windowReciprocal P N - δ*windowReciprocal Nat.Prime N
  let U : ℕ → ℝ := fun N => H N - D N/((N:ℝ)+1)
  obtain ⟨K,hK⟩ := eventually_atTop.mp hlower
  have hD (N : ℕ) (hN : K ≤ N) : 0 ≤ D N := sub_nonneg.mpr (hK N hN)
  have hInc (N : ℕ) : H (N+1)-H N = (D (N+1)-D N)/((N:ℝ)+1) := by
    simp only [D, H, windowReciprocal_succ, windowCount_succ]
    ring
  have hmono (N : ℕ) (hN : K ≤ N) : U N ≤ U (N+1) := by
    have hstep := hInc N
    have hdecr : D (N+1)/((N:ℝ)+2) ≤ D (N+1)/((N:ℝ)+1) :=
      div_le_div_of_nonneg_left (hD _ (by omega)) (by positivity) (by linarith)
    dsimp only [U]
    push_cast
    rw [show (N:ℝ)+1+1 = (N:ℝ)+2 by ring]
    rw [sub_div] at hstep
    linarith
  have hbound (N : ℕ) (hN : K ≤ N) : U K ≤ H N := by
    have hU : U K ≤ U N := by
      induction N, hN using Nat.le_induction with
      | base => rfl
      | succ N hN ih => exact ih.trans (hmono N hN)
    exact hU.trans (sub_le_self _ (div_nonneg (hD N hN) (by positivity)))
  have hbig : Tendsto (fun N => U K + δ*windowReciprocal Nat.Prime N) atTop atTop :=
    tendsto_atTop_add_const_left _ _ (all_prime_reciprocal_tendsto.const_mul_atTop hδ)
  apply tendsto_atTop_mono' _ _ hbig
  filter_upwards [eventually_ge_atTop K] with N hN
  have hb := hbound N hN
  dsimp only [H] at hb
  change U K + δ*windowReciprocal Nat.Prime N ≤ windowReciprocal P N
  linarith

/-- A positive limit for the relative prime count supplies the eventual lower bound. -/
theorem prime_reciprocal_diverges_of_relative_density (P : ℕ → Prop) [DecidablePred P]
    (d : ℝ) (hd : 0 < d)
    (hdensity : Tendsto (fun N => ((primeCountWindow P N).card : ℝ) /
      (primeCountWindow Nat.Prime N).card) atTop (𝓝 d)) :
    Tendsto (fun N => ∑ p ∈ primeCountWindow P N, 1/(p:ℝ)) atTop atTop := by
  apply prime_reciprocal_diverges_of_count_lower P (d/2) (by positivity)
  filter_upwards [hdensity.eventually_const_lt (show d/2 < d by linarith),
    eventually_ge_atTop 2] with N hlt hN
  have hmem : 2 ∈ primeCountWindow Nat.Prime N := by
    simp [primeCountWindow, Nat.prime_two, Finset.mem_range, hN]
    omega
  have hpos : 0 < ((primeCountWindow Nat.Prime N).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨2, hmem⟩
  exact ((lt_div_iff₀ hpos).mp hlt).le

end Eta26Support
