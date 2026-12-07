import Mathlib

/-!
# Factorization of derivations of smooth functions into the dual

Source: https://mathoverflow.net/questions/80189
Credit: @bUbUsHeD
-/

noncomputable section

open scoped Manifold ContDiff

namespace OMA.S_mo_80189

abbrev Model (n : ℕ) := EuclideanSpace ℝ (Fin n)

variable (n : ℕ) (M : Type*) [TopologicalSpace M] [ChartedSpace (Model n) M]

/-- An oriented choice of charts: every transition has positive Jacobian determinant
on the overlap. The model is Euclidean space, so the manifold has no boundary. -/
def PositiveCharts : Prop :=
  ∀ (x y : M) (z : Model n), z ∈ (chartAt (Model n) x).target →
    (chartAt (Model n) x).symm z ∈ (chartAt (Model n) y).source →
    0 < LinearMap.det
      (fderiv ℝ ((chartAt (Model n) y) ∘ (chartAt (Model n) x).symm) z).toLinearMap

/-- The real algebra of smooth functions. -/
abbrev Smooth := C^∞⟮𝓘(ℝ, Model n), M; 𝓘(ℝ), ℝ⟯

/-- The `j`th derivative in a chart, restricted to `K`, with uniform convergence
on `K` as its target topology. -/
def chartJet (x : M) (j : ℕ) (K : Set (Model n)) (f : Smooth n M) :
    UniformFun K (ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ Model n) ℝ) :=
  UniformFun.ofFun fun z ↦
    iteratedFDeriv ℝ j (fun t ↦ f ((chartAt (Model n) x).symm t)) (z : Model n)

/-- The usual smooth compact-open topology: all derivatives converge uniformly
on every compact subset of each chart target. On compact manifolds this is the
usual Frechet topology on `C^∞(M)`. -/
instance smoothTopology : TopologicalSpace (Smooth n M) :=
  ⨅ (x : M) (j : ℕ) (K : Set (Model n)) (_hK : IsCompact K)
    (_hsub : K ⊆ (chartAt (Model n) x).target),
    TopologicalSpace.induced (chartJet n M x j K) inferInstance

/-- A jointly continuous bilinear form satisfying the dual-module Leibniz rule. -/
def IsDualDerivation (D : Smooth n M →ₗ[ℝ] Smooth n M →ₗ[ℝ] ℝ) : Prop :=
  Continuous (fun p : Smooth n M × Smooth n M ↦ D p.1 p.2) ∧
    ∀ f g h, D (f * g) h = D g (h * f) + D f (g * h)

/-- The requested single derivation and single continuous functional factorization. -/
def HasFactorization (D : Smooth n M →ₗ[ℝ] Smooth n M →ₗ[ℝ] ℝ) : Prop :=
  ∃ (δ : Smooth n M →L[ℝ] Smooth n M) (Ψ : Smooth n M →L[ℝ] ℝ),
    (∀ f g, δ (f * g) = f * δ g + g * δ f) ∧
      ∀ a b, D a b = Ψ (b * δ a)

/-- Every continuous derivation from `C^∞(M)` to its strong dual has the stated
factorization. We use the source's equivalent jointly continuous bilinear form
formulation. The charts are chosen compatibly with the orientation. -/
theorem main :
    ∀ (n : ℕ) (M : Type*) [TopologicalSpace M] [T2Space M]
      [SecondCountableTopology M] [CompactSpace M] [ConnectedSpace M]
      [ChartedSpace (Model n) M] [IsManifold 𝓘(ℝ, Model n) ∞ M],
      PositiveCharts n M →
      ∀ D : Smooth n M →ₗ[ℝ] Smooth n M →ₗ[ℝ] ℝ,
        IsDualDerivation n M D → HasFactorization n M D := by
  sorry

end OMA.S_mo_80189
