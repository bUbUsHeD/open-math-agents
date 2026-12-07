import Mathlib

/-!
# Local commutativity of self-adjoint operators

Source: https://mathoverflow.net/questions/386622
Credit: @bUbUsHeD

This is the author's displayed isometric direct-sum proposal and its
converse. We use the skew generators of the two strongly continuous unitary
groups, i.e. the restrictions of iA and iB to the common invariant core.
Their commutation on the core is equivalent to that of A and B. By Stone's
theorem the full skew generator is precisely the strong orbit derivative at
zero. Equality of its graph with the graph closure on D expresses that D is
a core for the associated self-adjoint operator.
-/

open Set

namespace OMA.S_mo_386622

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A strongly continuous unitary group with the specified skew generator
on the invariant core. The graph closure uses the product norm topology. -/
def IsCoreGroup (D : Submodule ℂ H) (a : D →ₗ[ℂ] D) (U : ℝ → H ≃ₗᵢ[ℂ] H) : Prop :=
  U 0 = LinearIsometryEquiv.refl ℂ H ∧
  (∀ t s : ℝ, ∀ x : H, U (t + s) x = U t (U s x)) ∧
  (∀ x : H, Continuous fun t ↦ U t x) ∧
  closure (Set.range fun x : D ↦ ((x : H), (a x : H))) =
    {p : H × H | HasDerivAt (fun t : ℝ ↦ U t p.1) p.2 0}

/-- One of the surjective linear contractions in the source question. -/
structure HilbertQuotient (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] where
  Space : Type u
  [normedTarget : NormedAddCommGroup Space]
  [innerTarget : InnerProductSpace ℂ Space]
  [completeTarget : CompleteSpace Space]
  project : H →L[ℂ] Space
  onto : Function.Surjective project
  bound : ∀ x, ‖project x‖ ≤ ‖x‖

/-- The coordinate maps define an isometry into their Hilbert direct sum
precisely when their squared norms have this sum for every vector. -/
def IsLocallyCommuting (U V : ℝ → H ≃ₗᵢ[ℂ] H) : Prop :=
  ∃ q : ℕ → HilbertQuotient H,
    (∀ x : H, HasSum (fun n ↦ @norm _ (q n).normedTarget.toNorm ((q n).project x) ^ 2)
      (‖x‖ ^ 2)) ∧
    ∀ n : ℕ, ∃ ε : ℝ, 0 < ε ∧ ∀ t s : ℝ, |t| < ε → |s| < ε → ∀ x : H,
      (q n).project (U t (V s x)) = (q n).project (V s (U t x))

theorem main : ∀ (D : Submodule ℂ H) (a b : D →ₗ[ℂ] D)
    (U V : ℝ → H ≃ₗᵢ[ℂ] H), Dense (D : Set H) →
    IsCoreGroup D a U → IsCoreGroup D b V →
    ((∀ x : D, a (b x) = b (a x)) ↔ IsLocallyCommuting U V) := by
  sorry

end OMA.S_mo_386622
