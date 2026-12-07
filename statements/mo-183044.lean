import Mathlib

/-!
# Pseudovarieties of monoids

Source: https://mathoverflow.net/questions/183044
Credit: @bUbUsHeD

E. W. H. Lee asks whether every subpseudovariety of the finite monoids
satisfying the two displayed word identities has a finite basis. We use
pseudoidentities, the usual notion of basis for a pseudovariety. Their sides
are profinite words, represented here as implicit operations on finite monoids.
-/

namespace OMA.S_mo_183044

/-- A pseudovariety contains the trivial monoid and is closed under submonoids,
homomorphic images and finite products. The injective and surjective maps
also express closure under isomorphism. -/
structure Pseudovariety where
  mem : MonCat.{0} → Prop
  finite : ∀ M, mem M → Finite M
  trivial : mem (MonCat.of PUnit)
  submonoid : ∀ {M N : MonCat} (f : M →* N), Function.Injective f → mem N → mem M
  image : ∀ {M N : MonCat} (f : M →* N), Function.Surjective f → mem M → mem N
  prod : ∀ {M N : MonCat}, mem M → mem N → mem (MonCat.of (M × N))

/-- A profinite word in `k` letters, viewed as an operation preserved by
every homomorphism of finite monoids. -/
structure ImplicitOperation (k : ℕ) where
  eval (M : MonCat.{0}) [Finite M] : (Fin k → M) → M
  natural (M N : MonCat.{0}) [Finite M] [Finite N] (f : M →* N) (v : Fin k → M) :
    f (eval M v) = eval N (f ∘ v)

structure Pseudoidentity where
  arity : ℕ
  lhs : ImplicitOperation arity
  rhs : ImplicitOperation arity

def Pseudoidentity.Holds (e : Pseudoidentity) (M : MonCat.{0}) [Finite M] : Prop :=
  ∀ v : Fin e.arity → M, e.lhs.eval M v = e.rhs.eval M v

def SatisfiesLeeIdentities (M : Type*) [Monoid M] : Prop :=
  ∀ x h y t : M,
    x * h * x * y * t * y = x * h * y * x * t * y ∧
    x * h * y * t * x * y = x * h * y * t * y * x

theorem main : ∀ V : Pseudovariety, (∀ M, V.mem M → SatisfiesLeeIdentities M) →
    ∃ basis : List Pseudoidentity,
      ∀ (M : MonCat.{0}) [Finite M], V.mem M ↔ ∀ e ∈ basis, e.Holds M := by
  sorry

end OMA.S_mo_183044
