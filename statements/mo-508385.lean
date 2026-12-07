import Mathlib

/-!
# A residually soluble group with restricted soluble quotients

Source: https://mathoverflow.net/questions/508385
Credit: @bUbUsHeD

The main question asks for an example. The bound on Hirsch length is uniform
over the soluble quotients. In a finitely generated virtually nilpotent group,
Hirsch length can be computed by counting the infinite cyclic factors of a
polycyclic series for a finite-index nilpotent subgroup.
-/

namespace OMA.S_mo_508385

/-- A subnormal series from the identity to a subgroup, with cyclic factors.
The numerical index counts the factors of infinite order. -/
inductive CyclicSeries {Q : Type*} [Group Q] : Subgroup Q → ℕ → Prop
  | bot : CyclicSeries ⊥ 0
  | finiteStep {K H : Subgroup Q} {r : ℕ} (hKH : K ≤ H)
      [normal : (K.subgroupOf H).Normal] (previous : CyclicSeries K r)
      (cyclic : IsCyclic (H ⧸ K.subgroupOf H)) (finite : Finite (H ⧸ K.subgroupOf H)) :
      CyclicSeries H r
  | infiniteStep {K H : Subgroup Q} {r : ℕ} (hKH : K ≤ H)
      [normal : (K.subgroupOf H).Normal] (previous : CyclicSeries K r)
      (cyclic : IsCyclic (H ⧸ K.subgroupOf H)) (infinite : Infinite (H ⧸ K.subgroupOf H)) :
      CyclicSeries H (r + 1)

/-- The quotient group has a finite-index nilpotent subgroup whose Hirsch
length, recorded by a cyclic series, is at most `h`. -/
def VirtuallyNilpotentOfHirschLengthLE (Q : Type*) [Group Q] (h : ℕ) : Prop :=
  ∃ (H : Subgroup Q) (r : ℕ), H.FiniteIndex ∧ Group.IsNilpotent H ∧ CyclicSeries H r ∧ r ≤ h

/-- Does there exist a finitely generated residually soluble group admitting
an infinite cyclic quotient with infinitely generated kernel, all of whose
soluble quotients are virtually nilpotent with uniformly bounded Hirsch length? -/
theorem main :
    ∃ (G : Type) (_ : Group G), Group.FG G ∧ (⨅ n : ℕ, derivedSeries G n) = ⊥ ∧
      (∃ h : ℕ, ∀ (N : Subgroup G) [N.Normal], Group.IsSolvable (G ⧸ N) →
        VirtuallyNilpotentOfHirschLengthLE (G ⧸ N) h) ∧
      ∃ π : G →* Multiplicative ℤ, Function.Surjective π ∧ ¬ π.ker.FG := by
  sorry

end OMA.S_mo_508385
