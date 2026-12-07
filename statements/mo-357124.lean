import Mathlib

/-!
# Comparing planar convex regions of equal perimeter and area

Source: https://mathoverflow.net/questions/357124
Conjectured answer to Question 1: https://mathoverflow.net/a/357130
Credit: @bUbUsHeD

The author proposes a symmetric circular lens and a body of constant width as a
maximizing pair, and explicitly restricts this proposal to areas for which a
constant-width body exists. Question 2 asks for a maximizing pair with a further
diameter constraint and gives no conjectured answer.
-/

noncomputable section

open Set Metric MeasureTheory
open scoped ENNReal

namespace OMA.S_mo_357124

abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- Convex regions of the given area and perimeter one. The one-dimensional
Hausdorff measure of the boundary is the perimeter of a planar convex body. -/
def Admissible (a : ℝ≥0∞) (K : Set Plane) : Prop :=
  IsCompact K ∧ Convex ℝ K ∧ (interior K).Nonempty ∧
    volume K = a ∧ Measure.hausdorffMeasure 1 (frontier K) = 1

/-- An intersection of two congruent closed disks. Equal centers allow the
round disk, the limiting case of two semicircular arcs. -/
def IsLens (K : Set Plane) : Prop :=
  ∃ (p q : Plane) (r : ℝ), 0 < r ∧ K = closedBall p r ∩ closedBall q r

/-- Every unit direction gives the same distance between supporting lines:
this distance is the diameter of the orthogonal projection onto that axis. -/
def HasConstantWidth (K : Set Plane) : Prop :=
  ∃ w : ℝ, ∀ u : Plane, ‖u‖ = 1 →
    diam ((fun x : Plane ↦ inner ℝ u x) '' K) = w

/-- The least Hausdorff distance up to translations, rotations and reflections. -/
def difference (K L : Set Plane) : ℝ :=
  ⨅ g : Plane ≃ᵢ Plane, hausdorffDist K (g '' L)

/-- The author's conjectured maximizing pair in Question 1, for each
prescribed area admitting a constant-width competitor of unit perimeter. -/
theorem main : ∀ a : ℝ≥0∞, (∃ K, Admissible a K ∧ HasConstantWidth K) →
    ∃ L W, Admissible a L ∧ IsLens L ∧ Admissible a W ∧ HasConstantWidth W ∧
      ∀ K₁ K₂, Admissible a K₁ → Admissible a K₂ →
        difference K₁ K₂ ≤ difference L W := by
  sorry

end OMA.S_mo_357124
