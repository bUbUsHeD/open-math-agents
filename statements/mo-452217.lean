import Mathlib

/-!
MathOverflow 452217, Question 1: algebra closure of the bounded generator domain.
https://mathoverflow.net/questions/452217

The form domain is represented by a real Hilbert space F and a continuous,
injective, dense embedding j into L2. Its Hilbert inner product is the form
energy plus the L2 inner product; thus energy is their difference. Completeness
of F is exactly closedness of the form. Both densities in the definition of
regularity are imposed. The measure is Radon and positive on nonempty open sets.

The generator domain is defined by the usual variational identity against all
vectors of F. Functions and their products are identified almost everywhere.
The conclusion is closure under multiplication, as asked in Question 1; it
does not require the algebra to contain the constant function 1. Question 2,
about a different algebra core if the answer is negative, is not asserted here.
No locality, conservativity, or curvature condition is imposed.
The quantified spaces live in Lean's base universe `Type`; the definitions
remain universe-polymorphic. This is a set-based mathematical statement and
does not assert an additional metatheorem about all Lean universe levels.
-/

namespace OMA.S_mo_452217

open MeasureTheory
open scoped ENNReal InnerProductSpace

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  {μ : Measure X}
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The energy form in its Hilbert form-domain realization. -/
noncomputable def energy (j : F →L[ℝ] Lp ℝ 2 μ) (f g : F) : ℝ :=
  inner ℝ f g - inner ℝ (j f) (j g)

def IsBounded (j : F →L[ℝ] Lp ℝ 2 μ) (f : F) : Prop :=
  MemLp (j f) ⊤ μ

def RepresentsProduct (j : F →L[ℝ] Lp ℝ 2 μ) (f g h : F) : Prop :=
  ∀ᵐ x ∂μ, j h x = j f x * j g x

def HasContinuousRepresentative (j : F →L[ℝ] Lp ℝ 2 μ) (f : F) : Prop :=
  ∃ c : C(X, ℝ), ∀ᵐ x ∂μ, j f x = c x

/-- Positivity, the Markov truncation property, and regularity of a closed form.
Completeness of F is supplied separately in main. -/
def IsRegularDirichletEmbedding (j : F →L[ℝ] Lp ℝ 2 μ) : Prop :=
  Function.Injective j ∧ DenseRange j ∧
    (∀ f, 0 ≤ energy j f f) ∧
    (∀ f, ∃ g, (∀ᵐ x ∂μ, j g x = min (max 0 (j f x)) 1) ∧
      energy j g g ≤ energy j f f) ∧
    Dense {f : F | HasContinuousRepresentative j f} ∧
    Dense {c : C(X, ℝ) | ∃ f : F, ∀ᵐ x ∂μ, j f x = c x}

/-- The continuous symmetric bilinear L1-valued carré du champ, with the
normalization of the identity printed in the source. -/
def IsCarreDuChamp (j : F →L[ℝ] Lp ℝ 2 μ)
    (Γ : F →L[ℝ] F →L[ℝ] Lp ℝ 1 μ) : Prop :=
  (∀ f g, Γ f g = Γ g f) ∧
    ∀ f g h, IsBounded j f → IsBounded j g → IsBounded j h →
      ∀ fh gh fg,
        RepresentsProduct j f h fh → RepresentsProduct j g h gh →
        RepresentsProduct j f g fg →
        energy j fh g + energy j gh f - energy j h fg =
          ∫ x, j h x * Γ f g x ∂μ

/-- Membership in the domain of the positive self-adjoint L2 generator.
The witness z is Af. -/
def InGeneratorDomain (j : F →L[ℝ] Lp ℝ 2 μ) (f : F) : Prop :=
  ∃ z : Lp ℝ 2 μ, ∀ g : F, energy j f g = inner ℝ z (j g)

theorem main :
    ∀ (X : Type) [MetricSpace X] [CompactSpace X]
      [MeasurableSpace X] [BorelSpace X] (μ : Measure X)
      [μ.Regular] [μ.IsOpenPosMeasure]
      (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
      (j : F →L[ℝ] Lp ℝ 2 μ),
      IsRegularDirichletEmbedding j →
      (∃ Γ : F →L[ℝ] F →L[ℝ] Lp ℝ 1 μ, IsCarreDuChamp j Γ) →
      ∀ f g : F, InGeneratorDomain j f → InGeneratorDomain j g →
        IsBounded j f → IsBounded j g →
        ∃ h : F, InGeneratorDomain j h ∧ IsBounded j h ∧
          RepresentsProduct j f g h := by
  sorry

end OMA.S_mo_452217
