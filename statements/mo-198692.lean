import Mathlib

/-!
# An intermediate Borel equivalence relation for the Louveau jump

Source: https://mathoverflow.net/questions/198692
Credit: @bUbUsHeD
-/

namespace OMA.S_mo_198692

/-- Borel reducibility between equivalence relations on measurable spaces. -/
def Reduces {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (E : X → X → Prop) (F : Y → Y → Prop) : Prop :=
  ∃ f : X → Y, Measurable f ∧ ∀ x y, E x y ↔ F (f x) (f y)

def StrictlyReduces {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (E : X → X → Prop) (F : Y → Y → Prop) : Prop :=
  Reduces E F ∧ ¬ Reduces F E

/-- The Louveau jump identifies sequences whose entries are related at all
but finitely many indices. -/
def louveau {X : Type*} (E : X → X → Prop) (x y : ℕ → X) : Prop :=
  ∃ N : ℕ, ∀ n ≥ N, E (x n) (y n)

abbrev Cantor := ℕ → Bool

def E₀ : Cantor → Cantor → Prop := louveau Eq

def E₁ : (ℕ → Cantor) → (ℕ → Cantor) → Prop := louveau Eq

/-- Is there a Borel equivalence relation strictly between `E₁` and the
Louveau jump of `E₀` under Borel reducibility? -/
theorem main :
    ∃ (X : Type) (m : MeasurableSpace X), ∃ _ : StandardBorelSpace X,
      ∃ E : X → X → Prop, Equivalence E ∧
        MeasurableSet {p : X × X | E p.1 p.2} ∧
        StrictlyReduces E₁ E ∧ StrictlyReduces E (louveau E₀) := by
  sorry

end OMA.S_mo_198692
