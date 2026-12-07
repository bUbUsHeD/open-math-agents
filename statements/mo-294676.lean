import Mathlib

/-!
# Direct limits of σ-centered forcing notions

Source: https://mathoverflow.net/questions/294676
Credit: @bUbUsHeD
-/

open Set Order
open scoped Cardinal

namespace OMA.S_mo_294676

variable {A : Type*} [PartialOrder A]

/-- Conditions are ordered with stronger conditions below weaker conditions.
Compatibility in a stage requires a common extension in that very stage. -/
def CompatibleIn (P : Set A) (p q : A) : Prop :=
  ∃ r ∈ P, r ≤ p ∧ r ≤ q

/-- A maximal forcing antichain consists of pairwise incompatible conditions
and every condition is compatible with some member. -/
def MaximalAntichainIn (P D : Set A) : Prop :=
  D ⊆ P ∧ D.Pairwise (fun p q ↦ ¬ CompatibleIn P p q) ∧
    ∀ p ∈ P, ∃ d ∈ D, CompatibleIn P p d

/-- A complete (regular) suborder has the induced order, preserves
incompatibility, and sends maximal forcing antichains to maximal antichains. -/
def CompleteSuborder (P Q : Set A) : Prop :=
  P ⊆ Q ∧
    (∀ p ∈ P, ∀ q ∈ P, CompatibleIn Q p q → CompatibleIn P p q) ∧
    ∀ D : Set A, MaximalAntichainIn P D → MaximalAntichainIn Q D

/-- A countable coloring of the conditions witnesses σ-centeredness when
every nonempty finite monochromatic set has a common lower bound in `P`. -/
def SigmaCentered (P : Set A) : Prop :=
  ∃ color : A → ℕ, ∀ n : ℕ, ∀ s : Finset A, s.Nonempty →
    (∀ p ∈ s, p ∈ P ∧ color p = n) → ∃ q ∈ P, ∀ p ∈ s, q ≤ p

/-- At every nonzero limit stage below `δ`, the stage is the union of all
preceding stages, including at limits of countable cofinality. -/
def ContinuousBelow (δ : Ordinal) (P : Ordinal → Set A) : Prop :=
  ∀ γ < δ, IsSuccLimit γ → P γ = ⋃ α < γ, P α

/-- Is the direct union of such a continuous chain of σ-centered complete
suborders again σ-centered? The stipulated range includes `δ = ω₁`. -/
theorem main :
    ∀ (δ : Ordinal), IsSuccLimit δ → ℵ₀ < δ.cof → δ < (Order.succ 𝔠).ord →
      ∀ (A : Type*) [PartialOrder A] (P : Ordinal → Set A),
        (∀ α < δ, (P α).Nonempty ∧ SigmaCentered (P α)) →
        (∀ β < δ, ∀ α < β, CompleteSuborder (P α) (P β)) →
        ContinuousBelow δ P → SigmaCentered (⋃ α < δ, P α) := by
  sorry

end OMA.S_mo_294676
