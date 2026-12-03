import Mathlib

/-! # Lifting the Gaussian congruence

For every positive exponent there are exactly four roots of
`r ^ 12 = -1` modulo `17 ^ a`. The proof counts fibers of the reduction
map by solving for the next base-17 digit.
-/

namespace Eta26Support

open Finset

private instance : Fact (Nat.Prime 17) := ⟨by decide⟩

/-- After division by the old modulus, the new root condition is linear in
the next digit. The quadratic remainder vanishes modulo 17. -/
private theorem digit_condition (q r t k : ℕ) (hq : 0 < q) (hd : 17 ∣ q)
    (hr : r ^ 12 + 1 = q * k) :
    q * 17 ∣ (r + q * t) ^ 12 + 1 ↔
      (k : ZMod 17) + 12 * (r : ZMod 17) ^ 11 * (t : ZMod 17) = 0 := by
  obtain ⟨z, hz⟩ := Polynomial.powAddExpansion r (q * t) 12
  change (r + q * t) ^ 12 = r ^ 12 + 12 * r ^ 11 * (q * t) + z * (q * t) ^ 2 at hz
  have hpoly : (r + q * t) ^ 12 + 1 = q * (k + 12 * r ^ 11 * t + q * z * t ^ 2) := by
    calc
      _ = (r ^ 12 + 1) + 12 * r ^ 11 * (q * t) + z * (q * t) ^ 2 := by rw [hz]; ring
      _ = _ := by rw [hr]; ring
  have hqz := (ZMod.natCast_zmod_eq_zero_iff_dvd q 17).2 hd
  rw [hpoly, Nat.mul_dvd_mul_iff_left hq, ← ZMod.natCast_zmod_eq_zero_iff_dvd]
  simp [hqz]

/-- Each root modulo a positive multiple of 17 lifts uniquely when a
single base-17 digit is appended. -/
theorem gaussian_unique_next_digit (q r : ℕ) (hq : 0 < q) (hd : 17 ∣ q)
    (hr : q ∣ r ^ 12 + 1) :
    ∃! t : ℕ, t < 17 ∧ q * 17 ∣ (r + q * t) ^ 12 + 1 := by
  have hrz := (ZMod.natCast_zmod_eq_zero_iff_dvd _ 17).2 (hd.trans hr)
  have hr0 : (r : ZMod 17) ≠ 0 := by
    intro he
    simp [he] at hrz
  let d : ZMod 17 := 12 * (r : ZMod 17) ^ 11
  have hd0 : d ≠ 0 := mul_ne_zero (by decide) (pow_ne_zero _ hr0)
  obtain ⟨k, hk⟩ := hr
  let x : ZMod 17 := -(k : ZMod 17) / d
  have hx : (k : ZMod 17) + d * x = 0 := by
    dsimp [x]
    field_simp
    ring
  refine ⟨x.val, ⟨x.val_lt, (digit_condition q r _ k hq hd hk).2 ?_⟩, ?_⟩
  · simpa only [ZMod.natCast_zmod_val] using hx
  · intro t ht
    have ht' := (digit_condition q r t k hq hd hk).1 ht.2
    change (k : ZMod 17) + d * (t : ZMod 17) = 0 at ht'
    have heq : (t : ZMod 17) = x := by
      apply mul_left_cancel₀ hd0
      exact add_left_cancel (ht'.trans hx.symm)
    simpa [ZMod.val_natCast_of_lt ht.1] using congrArg ZMod.val heq

/-- Natural representatives in the half-open interval from zero to the modulus. -/
private def rootRepresentatives (q : ℕ) : Finset ℕ :=
  (range q).filter fun r => q ∣ r ^ 12 + 1

private theorem mem_representatives {q r : ℕ} :
    r ∈ rootRepresentatives q ↔ r < q ∧ q ∣ r ^ 12 + 1 := by
  simp [rootRepresentatives]

private theorem reduce_representative {q r : ℕ} (hq : 0 < q)
    (hr : r ∈ rootRepresentatives (q * 17)) :
    r % q ∈ rootRepresentatives q := by
  have h := ((Nat.mod_modEq r q).pow 12).add_right 1
  exact mem_representatives.2 ⟨Nat.mod_lt _ hq,
    (h.dvd_iff dvd_rfl).2 ((dvd_mul_right q 17).trans (mem_representatives.1 hr).2)⟩

private theorem count_lifts (q : ℕ) (hq : 0 < q) (hd : 17 ∣ q) :
    (rootRepresentatives (q * 17)).card = (rootRepresentatives q).card := by
  apply Finset.card_bij (fun r _ => r % q) (fun _ hr => reduce_representative hq hr)
  · intro x hx y hy heq
    have hbase := (mem_representatives.1 (reduce_representative hq hx)).2
    have h := gaussian_unique_next_digit q (x % q) hq hd hbase
    have hdigit (n : ℕ) (hn : n ∈ rootRepresentatives (q * 17)) :
        n / q < 17 ∧ q * 17 ∣ (n % q + q * (n / q)) ^ 12 + 1 := by
      have hn' := mem_representatives.1 hn
      exact ⟨(Nat.div_lt_iff_lt_mul hq).2 (by simpa [mul_comm] using hn'.1),
        by simpa only [Nat.mod_add_div] using hn'.2⟩
    have he := h.unique (hdigit x hx) (heq.symm ▸ hdigit y hy)
    calc
      x = x % q + q * (x / q) := (Nat.mod_add_div ..).symm
      _ = y % q + q * (y / q) := by rw [heq, he]
      _ = y := Nat.mod_add_div ..
  · intro r hr
    obtain ⟨hrq, hroot⟩ := mem_representatives.1 hr
    obtain ⟨t, ⟨ht, htroot⟩, _⟩ := gaussian_unique_next_digit q r hq hd hroot
    refine ⟨r + q * t, mem_representatives.2 ⟨?_, htroot⟩, ?_⟩
    · calc
        r + q * t < q + q * t := Nat.add_lt_add_right hrq _
        _ = q * (t + 1) := by ring
        _ ≤ q * 17 := Nat.mul_le_mul_left q ht
    · simp [Nat.add_mod, Nat.mod_eq_of_lt hrq]

private theorem gaussian_representatives_count (a : ℕ) (ha : 0 < a) :
    (rootRepresentatives (17 ^ a)).card = 4 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  induction n with
  | zero => decide
  | succ n ih =>
    rw [pow_succ, count_lifts _ (by positivity) (dvd_pow_self 17 (by omega))]
    exact ih (by omega)

/-- Exactly four residues solve the Gaussian congruence at every positive level. -/
theorem gaussian_roots_prime_power (a : ℕ) (ha : 0 < a) :
    (univ.filter fun r : ZMod (17 ^ a) => r ^ 12 = -1).card = 4 := by
  let q := 17 ^ a
  have hq : 0 < q := by dsimp [q]; positivity
  letI : NeZero q := ⟨hq.ne'⟩
  change (univ.filter fun r : ZMod q => r ^ 12 = -1).card = 4
  have hdvd (n : ℕ) : q ∣ n ^ 12 + 1 ↔ (n : ZMod q) ^ 12 = -1 := by
    rw [← ZMod.natCast_zmod_eq_zero_iff_dvd]
    push_cast
    exact add_eq_zero_iff_eq_neg
  calc
    _ = (rootRepresentatives q).card := by
      apply Finset.card_bij (fun r _ => r.val)
      · intro r hr
        refine mem_representatives.2 ⟨r.val_lt, (hdvd _).2 ?_⟩
        simpa only [ZMod.natCast_zmod_val] using (mem_filter.1 hr).2
      · intro x _ y _ h
        exact ZMod.val_injective q h
      · intro n hn
        obtain ⟨hnq, hroot⟩ := mem_representatives.1 hn
        exact ⟨n, mem_filter.2 ⟨mem_univ _, (hdvd n).1 hroot⟩,
          ZMod.val_natCast_of_lt hnq⟩
    _ = 4 := gaussian_representatives_count a ha

end Eta26Support
