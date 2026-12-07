import Mathlib

/-!
# Smooth rigidity of Diophantine torus translations

Source: https://mathoverflow.net/questions/58546
Credit: @bUbUsHeD
-/

noncomputable section

open scoped ContDiff

namespace OMA.S_mo_58546

abbrev Cover (d : ℕ) := Fin d → ℝ

abbrev Torus (d : ℕ) := Fin d → AddCircle (1 : ℝ)

/-- The standard quotient projection `ℝ^d → (ℝ/ℤ)^d`. -/
def project {d : ℕ} (x : Cover d) : Torus d := fun i ↦ (x i : AddCircle (1 : ℝ))

/-- Translation by the class of `a`. -/
def translate {d : ℕ} (a : Cover d) (x : Torus d) : Torus d := x + project a

/-- The usual Diophantine condition for a torus translation, using the `ℓ¹` norm
of integer frequencies. The integer `m` measures distance modulo one. -/
def IsDiophantine {d : ℕ} (a : Cover d) : Prop :=
  ∃ C τ : ℝ, 0 < C ∧ 0 < τ ∧
    ∀ k : Fin d → ℤ, k ≠ 0 → ∀ m : ℤ,
      C / (∑ i, |(k i : ℝ)|) ^ τ ≤ |(∑ i, (k i : ℝ) * a i) - m|

/-- `C^r` regularity in the standard quotient smooth structure. A map is `C^r`
exactly when it has `C^r` Euclidean lifts locally over the covering projection.
No global lift or restriction on the induced action on the fundamental group
is required. -/
def HasRegularity {d : ℕ} (r : ℕ∞ω) (f : Torus d → Torus d) : Prop :=
  ∀ x : Cover d, ∃ U : Set (Cover d), IsOpen U ∧ x ∈ U ∧
    ∃ F : Cover d → Cover d, ContDiffOn ℝ r F U ∧
      ∀ y ∈ U, project (F y) = f (project y)

/-- If a `C^1` diffeomorphism conjugates a Diophantine translation to a smooth
map on a torus of dimension greater than one, the conjugacy is smooth. -/
theorem main :
    ∀ (d : ℕ), 1 < d → ∀ (a : Cover d), IsDiophantine a →
      ∀ h : Torus d ≃ₜ Torus d,
        HasRegularity 1 h → HasRegularity 1 h.symm →
        HasRegularity ∞ (fun x ↦ h (translate a (h.symm x))) →
        HasRegularity ∞ h := by
  sorry

end OMA.S_mo_58546
