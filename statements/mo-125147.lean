import Mathlib

/-!
# Special coordinates for a periodic Riemannian metric

Source: https://mathoverflow.net/questions/125147
Credit: @bUbUsHeD
-/

noncomputable section

open Bundle Manifold
open scoped ContDiff ENNReal NNReal Manifold

namespace OMA.S_mo_125147

abbrev Cover (n : ℕ) := Fin n → ℝ

abbrev IntegerVector (n : ℕ) := Fin n → ℤ

def lattice {n : ℕ} (a : IntegerVector n) : Cover n := fun i ↦ (a i : ℝ)

abbrev SmoothMetric (n : ℕ) :=
  ContMDiffRiemannianMetric 𝓘(ℝ, Cover n) ∞ (Cover n)
    (fun x : Cover n ↦ TangentSpace 𝓘(ℝ, Cover n) x)

/-- Use the norm from the chosen metric in Mathlib's path-length distance. -/
def metricDist {n : ℕ} (g : SmoothMetric n) (x y : Cover n) : ℝ≥0∞ :=
  letI : ∀ p : Cover n, ENorm (TangentSpace 𝓘(ℝ, Cover n) p) :=
    fun p ↦ ⟨fun v ↦ ENNReal.ofReal (Real.sqrt (g.inner p v v))⟩
  riemannianEDist 𝓘(ℝ, Cover n) x y

/-- The metric tensor in the usual affine coordinates is invariant under every
integer translation. -/
def PeriodicMetric {n : ℕ} (g : SmoothMetric n) : Prop :=
  ∀ (a : IntegerVector n) (x v w : Cover n),
    g.inner (x + lattice a) v w = g.inner x v w

/-- The distance on the quotient torus takes the infimum over lattice translates
of a lift of the second point. Its diameter takes the supremum over pairs. -/
def torusDiameter {n : ℕ} (d : Cover n → Cover n → ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ (x : Cover n) (y : Cover n), ⨅ a : IntegerVector n, d x (y + lattice a)

/-- Membership in the closed Voronoi cell of zero allows ties. For each of its
vectors, bound displacement everywhere on the cover by the quotient diameter
times a common finite constant. -/
def Balanced {n : ℕ} (k : ℝ≥0) (d : Cover n → Cover n → ℝ≥0∞) : Prop :=
  ∀ v : Cover n, (∀ a : IntegerVector n, d v 0 ≤ d v (lattice a)) →
    ∀ p : Cover n, d p (p + v) ≤ (k : ℝ≥0∞) * torusDiameter d

/-- The author's revised question asks for a dimension-only balance constant.
A periodic coordinate diffeomorphism commutes with the integer translations.
The distance for its pullback metric is `d(φ x, φ y)`. -/
theorem main :
    ∀ n : ℕ, 2 < n → ∃ k : ℝ≥0, ∀ g : SmoothMetric n, PeriodicMetric g →
      ∃ φ : Cover n ≃ Cover n, ContDiff ℝ ∞ φ ∧ ContDiff ℝ ∞ φ.symm ∧
        (∀ (a : IntegerVector n) (x : Cover n), φ (x + lattice a) = φ x + lattice a) ∧
        Balanced k (fun x y ↦ metricDist g (φ x) (φ y)) := by
  sorry

end OMA.S_mo_125147
