import Mathlib

/-!
MathOverflow 219557, question 1, by Anna Jencova:
https://mathoverflow.net/questions/219557

The requested matrix-algebra version, for arbitrary complex matrices and every
real 1 < p < infinity. The weighted norm is the standard Schatten norm of
rho^(1/(2*p)) A rho^(1/(2*p)). In particular, the absolute value implicit in
the source's norm notation is included: |B|^p = (B* B)^(p/2).

Complete positivity is imposed at every matrix amplification. The adjoint
is specified by its defining identity for the two weighted inner products;
positive definite densities make these nondegenerate. State preservation
is exactly the source's defining trace identity for rho_0 = phi*(rho).
-/

namespace OMA.S_mo_219557

open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

/-- Faithful density matrix, with the ordinary (unnormalized) matrix trace. -/
def IsFaithfulDensity {n : ℕ} (rho : Mat n) : Prop :=
  rho.PosDef ∧ rho.trace = 1

/-- Apply a linear map to each block of a matrix amplification. -/
def amplify {n m : ℕ} (phi : Mat n →ₗ[ℂ] Mat m) (k : ℕ)
    (A : Matrix (Fin k × Fin n) (Fin k × Fin n) ℂ) :
    Matrix (Fin k × Fin m) (Fin k × Fin m) ℂ :=
  fun i j => phi (fun a b => A (i.1, a) (j.1, b)) i.2 j.2

def IsUnitalCompletelyPositive {n m : ℕ} (phi : Mat n →ₗ[ℂ] Mat m) : Prop :=
  phi 1 = 1 ∧ ∀ k (A : Matrix (Fin k × Fin n) (Fin k × Fin n) ℂ),
    A.PosSemidef → (amplify phi k A).PosSemidef

/-- The p-Schatten norm after sandwiching by the density's 1/(2p) power. -/
noncomputable def weightedNorm {n : ℕ} (p : ℝ) (rho A : Mat n) : ℝ :=
  let S := CFC.rpow rho (1 / (2 * p))
  let B := S * A * S
  Real.rpow ((CFC.rpow (star B * B) (p / 2)).trace.re) (1 / p)

noncomputable def weightedInner {n : ℕ} (rho A B : Mat n) : ℂ :=
  (star A * CFC.sqrt rho * B * CFC.sqrt rho).trace

/-- The adjoint from the rho-weighted space to the rho_0-weighted space. -/
def IsWeightedAdjoint {n m : ℕ} (rho : Mat m) (rho_0 : Mat n)
    (phi : Mat n →ₗ[ℂ] Mat m) (psi : Mat m →ₗ[ℂ] Mat n) : Prop :=
  ∀ A B, weightedInner rho (phi A) B = weightedInner rho_0 A (psi B)

/-- Isometric domain equals the fixed-point space of the adjoint composition. -/
theorem main :
    ∀ (n m : ℕ) (rho : Mat m) (rho_0 : Mat n)
      (phi : Mat n →ₗ[ℂ] Mat m) (psi : Mat m →ₗ[ℂ] Mat n),
      IsFaithfulDensity rho → IsFaithfulDensity rho_0 →
      IsUnitalCompletelyPositive phi →
      (∀ A, (rho_0 * A).trace = (rho * phi A).trace) →
      IsWeightedAdjoint rho rho_0 phi psi →
      ∀ p : ℝ, 1 < p →
        {A : Mat n | weightedNorm p rho (phi A) = weightedNorm p rho_0 A} =
          {A : Mat n | psi (phi A) = A} := by
  sorry

end OMA.S_mo_219557
