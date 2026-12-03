import Eta26Support.Cutoff
import Eta26Support.Valuation
import Mathlib.Data.Nat.Factorization.Root
import Mathlib.NumberTheory.ArithmeticFunction

/-! Möbius extraction of squarefree integers from the joint CM support. -/

namespace Eta26Support

open Finset ArithmeticFunction

private theorem coprime_six_iff (n : ℕ) : n.Coprime 6 ↔ ¬2 ∣ n ∧ ¬3 ∣ n := by
  rw [show 6 = 2*3 by decide, Nat.coprime_mul_iff_right,
    Nat.coprime_comm (n := n) (m := 2), Nat.coprime_comm (n := n) (m := 3), Nat.prime_two.coprime_iff_not_dvd,
    Nat.prime_three.coprime_iff_not_dvd]

private theorem commonSupport_iff (n : ℕ) : n ∈ commonSupport ↔ n ≠ 0 ∧ n.Coprime 6 ∧
    ∀ p, p % 12 ≠ 1 → Even (n.factorization p) := by
  rw [coprime_six_iff]
  constructor
  · rintro ⟨h0, h2, h3, h⟩
    refine ⟨h0, ⟨h2,h3⟩, fun p hp => ?_⟩
    by_cases hd : p ∈ n.factorization.support
    · exact h p hd hp
    · simp [Finsupp.not_mem_support_iff.mp hd]
  · rintro ⟨h0, ⟨h2,h3⟩, h⟩
    exact ⟨h0, h2, h3, fun p _ => h p⟩

/-- A square factor affects the joint-support condition only through the bad
primes 2 and 3. -/
theorem sq_mul_mem_commonSupport {d r : ℕ} (hd : d ≠ 0) :
    d^2*r ∈ commonSupport ↔ d.Coprime 6 ∧ r ∈ commonSupport := by
  by_cases hr : r = 0
  · simp [hr, commonSupport_iff]
  simp only [commonSupport_iff, mul_ne_zero (pow_ne_zero 2 hd) hr, hr, ne_eq, not_false_eq_true,
    true_and, Nat.coprime_mul_iff_left, Nat.coprime_pow_left_iff (by decide : 0 < 2),
    Nat.factorization_mul (pow_ne_zero _ hd) hr, Nat.factorization_pow, Finsupp.add_apply,
    Finsupp.smul_apply, smul_eq_mul, Nat.even_add, even_two_mul, true_iff, and_assoc]

private theorem squarefreeSplit_iff (n : ℕ) :
    n ∈ squarefreeSplit ↔ n ∈ commonSupport ∧ Squarefree n := by
  constructor
  · rintro ⟨hsq,h⟩
    have h2 : ¬2 ∣ n := fun hd => by
      have := h 2 (Nat.mem_primeFactors.mpr ⟨Nat.prime_two,hd,hsq.ne_zero⟩)
      omega
    have h3 : ¬3 ∣ n := fun hd => by
      have := h 3 (Nat.mem_primeFactors.mpr ⟨Nat.prime_three,hd,hsq.ne_zero⟩)
      omega
    exact ⟨⟨hsq.ne_zero,h2,h3,fun p hp hmod => (hmod (h p hp)).elim⟩,hsq⟩
  · rintro ⟨hn,hsq⟩
    refine ⟨hsq,fun p hp => ?_⟩
    by_contra hmod
    have he := hn.2.2.2 p hp hmod
    rw [Nat.factorization_eq_one_of_squarefree hsq (Nat.prime_of_mem_primeFactors hp)
      (Nat.dvd_of_mem_primeFactors hp)] at he
    exact (by decide : ¬Even (1:ℕ)) he

private theorem floorRoot_two_eq_one_iff (n : ℕ) : Nat.floorRoot 2 n = 1 ↔ Squarefree n := by
  constructor
  · intro h d hd
    rw [← sq, Nat.pow_dvd_iff_dvd_floorRoot, h, Nat.dvd_one] at hd
    simp [hd]
  · intro hs
    exact Nat.isUnit_iff.mp (hs _ (by simpa [sq] using (Nat.floorRoot_pow_dvd (n := 2) (a := n))))

private theorem sum_moebius_sq_divisors {n B : ℕ} (hn : 0 < n) (hB : n ≤ B) :
    (∑ d ∈ Icc 1 B, if d^2 ∣ n then (moebius d : ℝ) else 0) =
      if Squarefree n then 1 else 0 := by
  classical
  have heq : (Icc 1 B).filter (fun d : ℕ => d^2 ∣ n) = (Nat.floorRoot 2 n).divisors := by
    ext d
    simp only [mem_filter, mem_Icc, Nat.mem_divisors, ← Nat.pow_dvd_iff_dvd_floorRoot]
    have hroot := Nat.floorRoot_ne_zero.mpr ⟨(by decide : 2 ≠ 0),hn.ne'⟩
    constructor
    · exact fun h => ⟨h.2,hroot⟩
    · rintro ⟨hd,_⟩
      have hp : d ≠ 0 := by rintro rfl; simp [hn.ne'] at hd
      have hle := Nat.le_of_dvd hn hd
      exact ⟨⟨by omega, le_trans (Nat.le_self_pow (by decide : 2 ≠ 0) d) (hle.trans hB)⟩, hd⟩
  rw [← sum_filter, heq]
  have h := @coe_zeta_mul_apply ℤ _ (f := moebius) (x := Nat.floorRoot 2 n)
  simp only [coe_zeta_mul_moebius, one_apply, floorRoot_two_eq_one_iff] at h
  by_cases hs : Squarefree n <;> simp [hs] at h ⊢ <;> exact_mod_cast h.symm

private theorem cutoff_square_dvd_count (Y : ℝ) (hY : 0 ≤ Y) (d : ℕ) (hd : 0 < d) :
    (((cutoff commonSupport Y).filter (fun n => d^2 ∣ n)).card : ℝ) =
      if d.Coprime 6 then cutoffCount commonSupport (Y / (d:ℝ)^2) else 0 := by
  classical
  have hpos : 0 < (d:ℝ)^2 := by positivity
  have hquot : 0 ≤ Y / (d:ℝ)^2 := div_nonneg hY hpos.le
  by_cases hc : d.Coprime 6
  · rw [if_pos hc, cutoffCount]
    congr 1
    symm
    apply Finset.card_bij (fun r _ => d^2*r)
    · intro r hr
      obtain ⟨hrpos, hsize, hrS⟩ := (mem_cutoff hquot).mp hr
      have hnr : (↑(d^2*r) : ℝ) ≤ Y := by
        simpa [mul_comm] using (le_div_iff₀ hpos).mp hsize
      exact mem_filter.mpr ⟨(mem_cutoff hY).mpr ⟨Nat.mul_pos (pow_pos hd 2) hrpos, hnr,
        (sq_mul_mem_commonSupport hd.ne').mpr ⟨hc, hrS⟩⟩, dvd_mul_right _ _⟩
    · intro a _ b _ h
      exact Nat.eq_of_mul_eq_mul_left (pow_pos hd 2) h
    · intro n hn
      obtain ⟨hcN,r,rfl⟩ := mem_filter.mp hn
      obtain ⟨hnpos,hsize,hnS⟩ := (mem_cutoff hY).mp hcN
      have hrpos : 0 < r := Nat.pos_of_mul_pos_left hnpos
      have hrs : (r:ℝ) ≤ Y / (d:ℝ)^2 := (le_div_iff₀ hpos).mpr (by simpa [mul_comm] using hsize)
      exact ⟨r,(mem_cutoff hquot).mpr ⟨hrpos,hrs,((sq_mul_mem_commonSupport hd.ne').mp hnS).2⟩,rfl⟩
  · rw [if_neg hc]
    suffices hempty : ((cutoff commonSupport Y).filter (fun n => d^2 ∣ n)) = ∅ by simp [hempty]
    apply Finset.eq_empty_iff_forall_not_mem.mpr
    intro n hn
    obtain ⟨hn,r,rfl⟩ := mem_filter.mp hn
    exact hc (((sq_mul_mem_commonSupport hd.ne').mp ((mem_cutoff hY).mp hn).2.2).1)

/-- The exact Möbius inversion that removes square factors from the two-field
support. At fixed `d`, multiplication by `d²` identifies the relevant fiber
with a rescaled common-support cutoff. -/
theorem cutoffCount_squarefreeSplit_moebius (Y : ℝ) (hY : 1 ≤ Y) :
    cutoffCount squarefreeSplit Y = ∑ d ∈ Icc 1 ⌊Y⌋₊,
      if d.Coprime 6 then (moebius d : ℝ) * cutoffCount commonSupport (Y / (d:ℝ)^2) else 0 := by
  classical
  have hY0 : 0 ≤ Y := by linarith
  have hs : cutoff squarefreeSplit Y = (cutoff commonSupport Y).filter Squarefree := by
    ext n
    simp [mem_cutoff hY0, squarefreeSplit_iff, and_assoc]
  calc
    cutoffCount squarefreeSplit Y = ∑ n ∈ cutoff commonSupport Y, if Squarefree n then 1 else 0 := by
      simp [cutoffCount, hs, Finset.sum_boole]
    _ = ∑ n ∈ cutoff commonSupport Y, ∑ d ∈ Icc 1 ⌊Y⌋₊,
        if d^2 ∣ n then (moebius d : ℝ) else 0 := by
      apply Finset.sum_congr rfl
      intro n hn
      obtain ⟨hnpos,hnsize,_⟩ := (mem_cutoff hY0).mp hn
      exact (sum_moebius_sq_divisors hnpos (Nat.le_floor hnsize)).symm
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro d hd
      have hdpos := (mem_Icc.mp hd).1
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, cutoff_square_dvd_count Y hY0 d hdpos]
      split_ifs <;> ring

end Eta26Support
