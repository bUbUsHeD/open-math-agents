import Mathlib

/-!
MathOverflow 491098: continuity from flat distance to smooth distance under
planar curve shortening flow.
Source: https://mathoverflow.net/questions/491098

We use the closed-curve setting of the question's extinction-time formulation.
A curve is a regular, one-periodic parametrization that is injective modulo
integers. Positive orientation selects the usual boundary current of its
bounded Jordan domain. The flat norm is its standard dual definition on smooth
compactly supported one-forms, with both the form and its exterior derivative
bounded by one. No graphical-closeness assumption is imposed on the initial
curves.

The geometric flow equation specifies only normal velocity, so tangential
reparametrization is unrestricted. A flow is followed to its extinction point;
this prevents an arbitrary truncation of its lifetime. Smooth closeness means
closeness in every finite C^m neighborhood, modulo smooth circle
reparametrization, which is the C^infinity topology on unparametrized curves.
The conclusion also requires the comparison curve to survive until time T.
-/

namespace OMA.S_mo_491098

open Set MeasureTheory
open scoped ContDiff InnerProductSpace

abbrev Plane := EuclideanSpace ℝ (Fin 2)
abbrev Curve := ℝ → Plane
abbrev OneForm := Plane → Plane →L[ℝ] ℝ

/-- Positively oriented smooth embedded closed curves, parametrized with period one. -/
def IsEmbeddedClosedCurve (c : Curve) : Prop :=
  ContDiff ℝ ∞ c ∧ Function.Periodic c 1 ∧
  (∀ s, deriv c s ≠ 0) ∧
  (∀ s t, c s = c t ↔ ∃ k : ℤ, s - t = k) ∧
  0 < ∫ s in (0 : ℝ)..1,
    (c s) 0 * (deriv c s) 1 - (c s) 1 * (deriv c s) 0

/-- Coefficient of dx ∧ dy in the exterior derivative of a one-form. -/
noncomputable def curl (w : OneForm) (x : Plane) : ℝ :=
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  (fderiv ℝ w x (e 0)) (e 1) - (fderiv ℝ w x (e 1)) (e 0)

def IsFlatTest (w : OneForm) : Prop :=
  ContDiff ℝ ∞ w ∧ HasCompactSupport w ∧
  (∀ x, ‖w x‖ ≤ 1) ∧ (∀ x, |curl w x| ≤ 1)

noncomputable def current (c : Curve) (w : OneForm) : ℝ :=
  ∫ s in (0 : ℝ)..1, w (c s) (deriv c s)

/-- Flat distance of the two oriented boundary currents. -/
noncomputable def flatDistance (c d : Curve) : ℝ :=
  sSup {r : ℝ | ∃ w : OneForm, IsFlatTest w ∧ r = |current c w - current d w|}

/-- Orthogonal projection to the line normal to the tangent at parameter s. -/
noncomputable def normalPart (c : Curve) (s : ℝ) (v : Plane) : Plane :=
  v - (⟪v, deriv c s⟫_ℝ / ‖deriv c s‖ ^ 2) • deriv c s

noncomputable def curvatureVector (c : Curve) (s : ℝ) : Plane :=
  (‖deriv c s‖ ^ 2)⁻¹ • normalPart c s (deriv (deriv c) s)

/-- A smooth geometric curve-shortening flow up to its finite extinction time. -/
def IsExtinguishingFlow (Γ : ℝ → Curve) (τ : ℝ) : Prop :=
  0 < τ ∧
  ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => Γ q.1 q.2) (Ico 0 τ ×ˢ univ) ∧
  (∀ t ∈ Ico 0 τ, IsEmbeddedClosedCurve (Γ t)) ∧
  (∀ t ∈ Ioo 0 τ, ∀ s,
    normalPart (Γ t) s (deriv (fun u => Γ u s) t) = curvatureVector (Γ t) s) ∧
  ∃ p : Plane, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ t, 0 ≤ t → τ - δ < t → t < τ → ∀ s ∈ Icc (0 : ℝ) 1, dist (Γ t s) p < ε

/-- A finite-order smooth neighborhood of an unparametrized oriented curve. -/
def SmoothClose (m : ℕ) (ε : ℝ) (c d : Curve) : Prop :=
  ∃ φ : ℝ ≃ₜ ℝ, ContDiff ℝ ∞ φ ∧ ContDiff ℝ ∞ φ.symm ∧
    (∀ s, φ (s + 1) = φ s + 1) ∧
    ∀ j ≤ m, ∀ s ∈ Icc (0 : ℝ) 1,
      ‖iteratedDeriv j (d ∘ φ) s - iteratedDeriv j c s‖ < ε

/-- Positive-time curve shortening is continuous from flat to smooth topology. -/
theorem main :
    ∀ (Γ : ℝ → Curve) (τ T : ℝ), IsExtinguishingFlow Γ τ →
      0 < T → T < τ → ∀ (m : ℕ) (ε₀ : ℝ), 0 < ε₀ →
        ∃ ε₁ : ℝ, 0 < ε₁ ∧
          ∀ (S : ℝ → Curve) (σ : ℝ), IsExtinguishingFlow S σ →
            flatDistance (Γ 0) (S 0) < ε₁ →
              T < σ ∧ SmoothClose m ε₀ (Γ T) (S T) := by
  sorry

end OMA.S_mo_491098
