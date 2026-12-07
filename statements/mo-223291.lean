import Mathlib

/-!
# Intersections of subgroups jointly generating a free profinite group

Source: https://mathoverflow.net/questions/223291
Credit: @bUbUsHeD
-/

noncomputable section

namespace OMA.S_mo_223291

/-- The free profinite group on `n` generators, obtained by taking the
profinite completion of the abstract free group. -/
abbrev FreeProfinite (n : ℕ) :=
  ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of (FreeGroup (Fin n)))

/-- A finite set of elements generates a dense subgroup of `H`. The equality
of the closure with `H` also records that `H` is closed in the ambient group. -/
def TopologicallyFG {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (H : Subgroup G) : Prop :=
  ∃ S : Finset G, (Subgroup.closure (S : Set G)).topologicalClosure = H

/-- If two closed topologically finitely generated subgroups together generate
a dense subgroup of a free profinite group, is their intersection topologically
finitely generated? The union of the two finite generating sets generates a dense
subgroup of the ambient group, so its free profinite rank is finite. -/
theorem main :
    ∀ (n : ℕ) (A B : Subgroup (FreeProfinite n)),
      TopologicallyFG A → TopologicallyFG B → (A ⊔ B).topologicalClosure = ⊤ →
        TopologicallyFG (A ⊓ B) := by
  sorry

end OMA.S_mo_223291
