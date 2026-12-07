import Mathlib

/-!
# Can a simplicial polytope fail to have a self-indexing shelling?

Source: https://mathoverflow.net/questions/200264

We represent a convex polytope in its affine dimension by a finite list of
labelled vertices. A facet is specified by its vertices on a supporting
hyperplane. The shelling condition is combinatorial and ranges over all
orders of the facets of the boundary, as requested in the source.
-/

namespace OMA.S_mo_200264

variable {d m : ℕ} {V : Type} [Fintype V] [DecidableEq V]

/-- Labels on the face exposed by the functional with coefficient vector `a`. -/
noncomputable def maximizers (p : V → Fin d → ℝ) (a : Fin d → ℝ) : Finset V := by
  classical
  exact Finset.univ.filter fun i ↦ ∀ j, dotProduct a (p j) ≤ dotProduct a (p i)

/-- `K` lists the facets of the full-dimensional simplicial polytope with
vertex coordinates `p`. Each listed set is an exposed simplex of codimension
one, and every proper exposed face lies inside a listed facet. Requiring every
label to occur in a facet makes the labels precisely the polytope's vertices. -/
def IsSimplicialRealization (p : V → Fin d → ℝ) (K : Finset (Finset V)) : Prop :=
  affineSpan ℝ (Set.range p) = ⊤ ∧
  (∀ i : V, ∃ F ∈ K, i ∈ F) ∧
  (∀ F ∈ K, F.card = d ∧ AffineIndependent ℝ (fun i : F ↦ p i.val) ∧
    ∃ a : Fin d → ℝ, a ≠ 0 ∧ maximizers p a = F) ∧
  (∀ a : Fin d → ℝ, a ≠ 0 → ∃ F ∈ K, maximizers p a ⊆ F)

/-- Every face shared with an earlier facet lies in a ridge of the new facet
that was already present. This is the pure simplicial shelling criterion. -/
def IsShelling (s : Fin m → Finset V) : Prop :=
  ∀ j i : Fin m, i < j → ∃ k : Fin m, k < j ∧ ∃ v ∈ s j,
    s i ∩ s j ⊆ (s j).erase v ∧ (s j).erase v ⊆ s k

/-- The restriction face consists of the vertices opposite the ridges that
are contained in earlier facets. It is empty for the first facet. -/
def restriction (s : Fin m → Finset V) (j : Fin m) : Finset V :=
  (s j).filter fun v ↦ ∃ k : Fin m, k < j ∧ (s j).erase v ⊆ s k

/-- A shelling whose successive restriction faces have nondecreasing sizes. -/
def HasSelfIndexingShelling (K : Finset (Finset V)) : Prop :=
  ∃ f : Fin K.card ≃ ↥K,
    IsShelling (fun j ↦ (f j).val) ∧
    Monotone (fun j ↦ (restriction (fun i ↦ (f i).val) j).card)

theorem main :
    ∃ (d : ℕ) (V : Type) (vfin : Fintype V) (veq : DecidableEq V)
      (p : V → Fin d → ℝ) (K : Finset (Finset V)),
      letI := vfin
      letI := veq
      IsSimplicialRealization p K ∧ ¬ HasSelfIndexingShelling K := by
  sorry

end OMA.S_mo_200264
