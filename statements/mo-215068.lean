import Mathlib

/-!
# The limiting convex hull of a tetrahedron's incenter tree

Source: https://mathoverflow.net/questions/215068
Credit: @bUbUsHeD
-/

noncomputable section

namespace OMA.S_mo_215068

abbrev Space := EuclideanSpace ℝ (Fin 3)

abbrev Tetrahedron := Affine.Simplex ℝ Space 3

/-- Choose one of the four children, retaining the opposite triangular face. -/
def child (s : Tetrahedron) (i : Fin 4) : Tetrahedron where
  points := Function.update s.points i s.incenter
  independent := by
    apply s.independent.affineIndependent_update_of_notMem_affineSpan
    have h : {j : Fin 4 | j ≠ i} = ({i} : Set (Fin 4))ᶜ := by ext j; simp
    rw [h, ← s.range_faceOpposite_points]
    exact s.incenter_notMem_affineSpan_faceOpposite i

/-- Each path is a finite sequence of subdivisions. The empty path gives the
original tetrahedron, so its incenter is the root of the tree. -/
def centers (s : Tetrahedron) : Set Space :=
  Set.range fun path : List (Fin 4) ↦ (path.foldl child s).incenter

/-- O'Rourke asks which shape the increasing finite hulls approach and proposes
a tetrahedron. Their limit is the closure of the convex hull of all centers.
Including the segments joining a parent center to a child center yields the
same convex hull. -/
theorem main : ∀ s : Tetrahedron, ∃ t : Tetrahedron,
    closure (convexHull ℝ (centers s)) = convexHull ℝ (Set.range t.points) := by
  sorry

end OMA.S_mo_215068
