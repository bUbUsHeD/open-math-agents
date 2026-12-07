import Mathlib

/-!
# Spatial tensor products of somewhat connected C-star algebras

Source: https://mathoverflow.net/questions/374627
Question by Ali Taghavi, 22 October 2020 (CC BY-SA).
Credit: @bUbUsHeD

The source's main question asks whether the class SC is closed under the spatial
tensor product. Its arbitrary-unitization convention is modeled by an embedding
as a closed essential ideal in a unital C-star algebra. This includes an already
unital ideal as its own unitization and does not require the quotient by the
ideal to be one-dimensional. Idempotents, not just central projections, must
be trivial. The separate K-theory question in the final remark is not asserted.

The spatial tensor product is realized using arbitrary faithful unital
representations on complex Hilbert spaces, the Hilbert-space tensor norm, and
operator-norm closure. No separability, nuclearity, or exactness is assumed.
-/

namespace OMA.S_mo_374627

open scoped TensorProduct

universe u

/-- A faithful embedding as a closed, two-sided, essential ideal.
Essentiality is expressed by the vanishing of the left annihilator. -/
def IsEssentialIdealEmbedding {I A : Type u} [NonUnitalCStarAlgebra I]
    [CStarAlgebra A] (ι : I →⋆ₙₐ[ℂ] A) : Prop :=
  Function.Injective ι ∧ IsClosed (Set.range ι) ∧
    (∀ a : A, ∀ x ∈ Set.range ι,
      a * x ∈ Set.range ι ∧ x * a ∈ Set.range ι) ∧
    ∀ a : A, (∀ x : I, a * ι x = 0) → a = 0

/-- The source's SC property: some essential ideal admits a unitization with
no idempotents other than zero and one. The two embeddings identify the same
nonunital C-star algebra with essential ideals in the two ambient algebras. -/
def IsSC (A : Type u) [CStarAlgebra A] : Prop :=
  ∃ (I : Type u) (cI : NonUnitalCStarAlgebra I)
    (U : Type u) (cU : CStarAlgebra U),
    letI := cI
    letI := cU
    ∃ (ι : I →⋆ₙₐ[ℂ] A) (j : I →⋆ₙₐ[ℂ] U),
      IsEssentialIdealEmbedding ι ∧ IsEssentialIdealEmbedding j ∧
        ∀ e : U, e * e = e → e = 0 ∨ e = 1

/-- Completion of the algebraic tensor product with its Hilbert tensor norm. -/
abbrev HilbertTensor (H K : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] :=
  UniformSpace.Completion (H ⊗[ℂ] K)

section Spatial

variable {A B H K : Type u} [CStarAlgebra A] [CStarAlgebra B]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- Bounded operators on the Hilbert tensor product, with the C-star algebra
structure and hence its operator-norm topology. -/
def TensorOperators (H K : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] :=
  HilbertTensor H K →L[ℂ] HilbertTensor H K

noncomputable instance tensorOperatorsCStarAlgebra : CStarAlgebra (TensorOperators H K) :=
  inferInstanceAs (CStarAlgebra (HilbertTensor H K →L[ℂ] HilbertTensor H K))

/-- The operator acting as `ρ(a) ⊗ σ(b)` on elementary Hilbert tensors. -/
noncomputable def tensorOperator (ρ : A →⋆ₐ[ℂ] (H →L[ℂ] H))
    (σ : B →⋆ₐ[ℂ] (K →L[ℂ] K)) (a : A) (b : B) :
    TensorOperators H K :=
  (TensorProduct.mapL (ρ a) (σ b)).completion

/-- The spatial tensor product in the chosen faithful representations. -/
noncomputable def spatialTensor (ρ : A →⋆ₐ[ℂ] (H →L[ℂ] H))
    (σ : B →⋆ₐ[ℂ] (K →L[ℂ] K)) :
    StarSubalgebra ℂ (TensorOperators H K) :=
  (StarAlgebra.adjoin ℂ (Set.range fun p : A × B =>
    tensorOperator ρ σ p.1 p.2)).topologicalClosure

noncomputable instance spatialTensorCStarAlgebra
    (ρ : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (σ : B →⋆ₐ[ℂ] (K →L[ℂ] K)) :
    CStarAlgebra (spatialTensor ρ σ) :=
  StarSubalgebra.cstarAlgebra _ (h_closed := isClosed_closure)

/-- Is the spatial tensor product of two SC algebras again SC? -/
theorem main : ∀ (ρ : A →⋆ₐ[ℂ] (H →L[ℂ] H))
    (σ : B →⋆ₐ[ℂ] (K →L[ℂ] K)),
    Function.Injective ρ → Function.Injective σ →
    IsSC A → IsSC B → IsSC (spatialTensor ρ σ) := by
  sorry

end Spatial

end OMA.S_mo_374627
