import Eta26Support.LocalValuation17
import Eta26Support.RayClassCounts

/-! Local trace formulas over the residue field at 17, with the same
Gaussian coordinates that enter the ray-class count. -/

namespace Eta26Support

/-- Integral models and the reduction of the two normalized traces at a
jointly split prime. The Gaussian coordinate pair is the representative
before averaging over conjugation and the Gaussian units. -/
structure CMResiduesAtSeventeen {K R k : Type*} [Field K] [CommRing R] [Field k] [Fintype k]
    (E G : ℕ → K) (w : K → ℤ) (base : ℕ → GaussianPair17) where
  incl : R →+* K
  red : R →+* k
  primeField : ZMod 17 →+* k
  residueCard : Fintype.card k = 289
  two_ne_zero : (2 : k) ≠ 0
  integral_nonneg : ∀ x, incl x ≠ 0 → 0 ≤ w (incl x)
  unit_iff : ∀ x, incl x ≠ 0 → (w (incl x) = 0 ↔ red x ≠ 0)
  traces : ∀ p, p.Prime → p % 12 = 1 →
    ∃ e g : R, incl e = E p ∧ incl g = G p ∧
      ∃ εE εG a : k, εE ≠ 0 ∧ εG ≠ 0 ∧ a ≠ 0 ∧
        red e = εE * (a^12 + (a^17)^12) ∧
        red g = εG *
          ((primeField ((base p).1 : ZMod 17))^12 + (primeField ((base p).2 : ZMod 17))^12)

/-- The residue formulas give both the required valuation inequality and the
criterion used for the ray-class count. -/
theorem CMResiduesAtSeventeen.valuation_and_root
    {K R k : Type*} [Field K] [CommRing R] [Field k] [Fintype k]
    {E G : ℕ → K} {w : K → ℤ} {base : ℕ → GaussianPair17}
    (h : CMResiduesAtSeventeen (R := R) (k := k) E G w base)
    {p : ℕ} (hp : p.Prime) (hmod : p % 12 = 1) (hE : E p ≠ 0) (hG : G p ≠ 0) :
    0 ≤ w (G p) - w (E p) ∧ (gaussianRootTest (base p) ↔ 0 < w (G p) - w (E p)) := by
  obtain ⟨e, g, he, hg, εE, εG, a, hεE, hεG, ha, hEred, hGred⟩ := h.traces p hp hmod
  letI : NeZero (2 : k) := ⟨h.two_ne_zero⟩
  have hEne : h.incl e ≠ 0 := by simpa only [he] using hE
  have hGne : h.incl g ≠ 0 := by simpa only [hg] using hG
  have hl := local_valuation_seventeen h.residueCard w h.incl h.red h.primeField
    h.integral_nonneg h.unit_iff e g hEne hGne εE εG a hεE hεG ha
    (base p).1 (base p).2 hEred hGred
  exact ⟨by simpa only [he, hg] using hl.1, by simpa only [gaussianRootTest, he, hg] using hl.2.symm⟩

end Eta26Support
