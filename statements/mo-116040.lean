import Mathlib

/-!
# An invariant analytic Jordan curve meeting a Julia set

Source: https://mathoverflow.net/questions/116040 (Alexandre Eremenko).
Credit: @bUbUsHeD
-/

noncomputable section

open Set Filter
open scoped Topology OnePoint

namespace OMA.S_mo_116040

abbrev Sphere := OnePoint ℂ

/-- The value of a rational function on the Riemann sphere. The numerator and
denominator of a `RatFunc` are already reduced. -/
def sphereMap (f : RatFunc ℂ) (z : Sphere) : Sphere :=
  z.elim
    (if f.denom.natDegree < f.num.natDegree then ∞
     else if f.num.natDegree < f.denom.natDegree then OnePoint.some 0
     else OnePoint.some (f.num.leadingCoeff / f.denom.leadingCoeff))
    (fun w ↦ if f.denom.eval w = 0 then ∞
             else OnePoint.some (f.num.eval w / f.denom.eval w))

/-- The inverse coordinate chart at infinity sends zero to infinity. -/
def fromReciprocalChart (w : ℂ) : Sphere :=
  if w = 0 then ∞ else OnePoint.some w⁻¹

/-- A regular real-analytic parametrization in one of the sphere's two standard
charts, injective modulo its period. Its image is an analytic Jordan curve. -/
def AnalyticJordanCurve (C : Set Sphere) : Prop :=
  ∃ γ : ℝ → Sphere, range γ = C ∧
    (∀ s t, γ s = γ t ↔ ∃ k : ℤ, s = t + k * (2 * Real.pi)) ∧
    ∀ t, ∃ w : ℝ → ℂ, AnalyticAt ℝ w t ∧ deriv w t ≠ 0 ∧
      ((∀ᶠ u in 𝓝 t, γ u = OnePoint.some (w u)) ∨
       (∀ᶠ u in 𝓝 t, γ u = fromReciprocalChart (w u)))

/-- A round circle on the sphere is a Euclidean circle or a straight line
completed by the point at infinity. -/
def GeneralizedCircle (C : Set Sphere) : Prop :=
  (∃ (a : ℂ) (r : ℝ), 0 < r ∧ C = OnePoint.some '' Metric.sphere a r) ∨
  (∃ a v : ℂ, v ≠ 0 ∧ C = insert ∞ (range (fun t : ℝ ↦ OnePoint.some (a + t • v))))

/-- The Julia set is the complement of the open set where the iterates are
locally equicontinuous in the unique uniformity on the compact sphere. -/
def juliaSet (f : Sphere → Sphere) : Set Sphere :=
  letI : UniformSpace Sphere := uniformSpaceOfCompactR1
  {z | ¬ ∃ U : Set Sphere, IsOpen U ∧ z ∈ U ∧
    ∀ w ∈ U, EquicontinuousAt (fun n : ℕ ↦ f^[n]) w}

/-- Can a rational map of degree at least two carry an analytic Jordan curve
homeomorphically onto itself if the curve meets the Julia set and is not a
generalized circle? -/
theorem main :
    ∃ (f : RatFunc ℂ) (C : Set Sphere),
      2 ≤ max f.num.natDegree f.denom.natDegree ∧
      AnalyticJordanCurve C ∧ ¬ GeneralizedCircle C ∧
      (C ∩ juliaSet (sphereMap f)).Nonempty ∧
      ∃ h : C ≃ₜ C, ∀ z : C, (h z : Sphere) = sphereMap f z := by
  sorry

end OMA.S_mo_116040
