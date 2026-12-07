import Mathlib

/-!
# Small cardinals related to topological convergence

Source: https://mathoverflow.net/questions/287711
Credit: @bUbUsHeD
-/

open Set Filter Topology
open scoped Cardinal

namespace OMA.S_mo_287711

universe u

/-- An infinite maximal almost disjoint family of infinite subsets of the natural numbers.
Maximality says that every infinite set meets some member in infinitely many points. -/
def IsInfiniteMAD (A : Set (Set ℕ)) : Prop :=
  A.Infinite ∧ (∀ a ∈ A, a.Infinite) ∧
    A.Pairwise (fun a b ↦ (a ∩ b).Finite) ∧
    ∀ b : Set ℕ, b.Infinite → ∃ a ∈ A, (a ∩ b).Infinite

/-- The almost-disjointness number 𝔞. -/
noncomputable def almostDisjointnessNumber : Cardinal.{0} :=
  sInf {κ | ∃ A : Set (Set ℕ), IsInfiniteMAD A ∧ #A = κ}

/-- The bounding number 𝔟, using eventual domination on functions from ℕ to ℕ. -/
noncomputable def boundingNumber : Cardinal.{0} :=
  sInf {κ | ∃ F : Set (ℕ → ℕ), (∀ g : ℕ → ℕ, ∃ f ∈ F, ¬ f ≤ᶠ[atTop] g) ∧ #F = κ}

/-- The character of a space is the supremum, over all points, of the least
cardinality of a neighbourhood basis at that point. -/
noncomputable def spaceCharacter (X : Type u) [TopologicalSpace X] : Cardinal.{u} :=
  ⨆ x : X, sInf {κ | ∃ B : Set (Set X), (𝓝 x).HasBasis (· ∈ B) id ∧ #B = κ}

/-- Characters realized by Hausdorff sequential non-Fréchet-Urysohn spaces.
The first question ranges over compact spaces, the second over all such spaces. -/
def characters (requireCompact : Prop) : Set Cardinal.{u} :=
  {κ | ∃ (X : Type u) (t : TopologicalSpace X),
    letI := t
    T2Space X ∧ SequentialSpace X ∧ ¬ FrechetUrysohnSpace X ∧
      (requireCompact → CompactSpace X) ∧ spaceCharacter X = κ}

/-- Are the compact and unrestricted minimum characters respectively 𝔞 and 𝔟? -/
theorem main :
    IsLeast (characters.{u} True) (Cardinal.lift.{u} almostDisjointnessNumber) ∧
      IsLeast (characters.{u} False) (Cardinal.lift.{u} boundingNumber) := by
  sorry

end OMA.S_mo_287711
