import OMAStatements.S_arxiv_2611_23687
import Mathlib

namespace OMA.S_arxiv_2611_23687
open Polynomial

lemma shift_alg (r : CentralField) (p : Polynomial CentralField) :
    shiftCoeff r (algebraMap _ Coeff p) = algebraMap _ Coeff (taylor r p) := by
  unfold shiftCoeff
  rw [show algebraMap _ Coeff p = algebraMap _ Coeff p / algebraMap (Polynomial CentralField) Coeff 1 by simp,
    RatFunc.liftAlgHom_apply_div]
  rw [map_one, div_one]
  rfl

lemma shift_comp (r s : CentralField) (f : Coeff) :
    shiftCoeff r (shiftCoeff s f) = shiftCoeff (r + s) f := by
  rw [← RatFunc.num_div_denom f]
  simp only [map_div₀, shift_alg, Polynomial.taylor_taylor]

lemma shift_zero (f : Coeff) : shiftCoeff 0 f = f := by
  rw [← RatFunc.num_div_denom f]
  simp only [map_div₀, shift_alg, taylor_zero]
  try simp

lemma single {A : Type*} [Ring A] [Algebra CentralField A]
    (coeff : Coeff →ₐ[CentralField] A) (L : A) (m : CentralField)
    (bracket : coeff RatFunc.X * L - L * coeff RatFunc.X = algebraMap CentralField A m * L)
    (f : Coeff) : L * coeff f = coeff (shiftCoeff (-m) f) * L := by
  have hX : L * coeff RatFunc.X = coeff (shiftCoeff (-m) RatFunc.X) * L := by
    have : shiftCoeff (-m) RatFunc.X = RatFunc.X - algebraMap CentralField Coeff m := by
      rw [← RatFunc.algebraMap_X, shift_alg]
      try simp [sub_eq_add_neg]
    rw [this, map_sub, AlgHom.commutes, sub_mul, ← bracket]
    abel
  have hmul : ∀ f g : Coeff, L * coeff f = coeff (shiftCoeff (-m) f) * L →
      L * coeff g = coeff (shiftCoeff (-m) g) * L →
      L * coeff (f * g) = coeff (shiftCoeff (-m) (f * g)) * L := by
    intro f g hf hg
    rw [map_mul, map_mul, map_mul]
    calc L * (coeff f * coeff g) = (L * coeff f) * coeff g := by rw [mul_assoc]
      _ = coeff (shiftCoeff (-m) f) * (L * coeff g) := by rw [hf, mul_assoc]
      _ = _ := by rw [hg]; simp only [mul_assoc]
  have hadd : ∀ f g : Coeff, L * coeff f = coeff (shiftCoeff (-m) f) * L →
      L * coeff g = coeff (shiftCoeff (-m) g) * L →
      L * coeff (f + g) = coeff (shiftCoeff (-m) (f + g)) * L := by
    intro f g hf hg
    simp only [map_add, mul_add, add_mul, hf, hg]
  have hinv : ∀ g : Coeff, g ≠ 0 → L * coeff g = coeff (shiftCoeff (-m) g) * L →
      L * coeff g⁻¹ = coeff (shiftCoeff (-m) g⁻¹) * L := by
    intro g hg0 hg
    have h1 : coeff (shiftCoeff (-m) g⁻¹) * coeff (shiftCoeff (-m) g) = 1 := by
      rw [← map_mul, ← map_mul, inv_mul_cancel₀ hg0, map_one, map_one]
    have h2 : coeff g * coeff g⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel₀ hg0, map_one]
    calc L * coeff g⁻¹ = (coeff (shiftCoeff (-m) g⁻¹) * coeff (shiftCoeff (-m) g)) * L * coeff g⁻¹ := by
          rw [h1, one_mul]
      _ = coeff (shiftCoeff (-m) g⁻¹) * (coeff (shiftCoeff (-m) g) * L) * coeff g⁻¹ := by
          simp only [mul_assoc]
      _ = coeff (shiftCoeff (-m) g⁻¹) * (L * coeff g) * coeff g⁻¹ := by rw [hg]
      _ = coeff (shiftCoeff (-m) g⁻¹) * L * (coeff g * coeff g⁻¹) := by simp only [mul_assoc]
      _ = _ := by rw [h2, mul_one]
  have hp : ∀ p : Polynomial CentralField,
      L * coeff (algebraMap _ Coeff p) = coeff (shiftCoeff (-m) (algebraMap _ Coeff p)) * L := by
    intro p
    induction p using Polynomial.induction_on with
    | C a =>
      have hC : ∀ b : CentralField, algebraMap (Polynomial CentralField) Coeff (C b) = algebraMap CentralField Coeff b :=
        fun b => by rw [IsScalarTower.algebraMap_apply CentralField (Polynomial CentralField) Coeff b, Polynomial.algebraMap_eq]
      rw [shift_alg, taylor_C, hC, AlgHom.commutes]
      exact (Algebra.commutes a L).symm
    | add p q hp hq =>
      rw [map_add]; exact hadd _ _ hp hq
    | monomial n a ih =>
      have e1 : ((C a * X ^ (n+1) : Polynomial CentralField)) = (C a * X ^ n) * X := by ring
      rw [e1, map_mul]
      refine hmul _ _ ih ?_
      rw [RatFunc.algebraMap_X]; exact hX
  rw [← RatFunc.num_div_denom f, div_eq_mul_inv]
  refine hmul _ _ (hp _) (hinv _ ?_ (hp _))
  exact RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero f)

lemma prodshift {A : Type*} [Ring A] [Algebra CentralField A]
    (coeff : Coeff →ₐ[CentralField] A) (Lneg : ℕ → A)
    (bracket : ∀ m : ℕ, coeff RatFunc.X * Lneg m - Lneg m * coeff RatFunc.X =
      algebraMap CentralField A (m : CentralField) * Lneg m)
    (parts : List ℕ) (f : Coeff) :
    (parts.reverse.map Lneg).prod * coeff f =
      coeff (shiftCoeff (-((parts.sum : ℕ) : CentralField)) f) * (parts.reverse.map Lneg).prod := by
  induction parts generalizing f with
  | nil => simp [shift_zero]
  | cons a l ih =>
    rw [List.reverse_cons, List.map_append, List.prod_append]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    rw [mul_assoc, single coeff (Lneg a) (a : CentralField) (bracket a) f, ← mul_assoc, ih,
      shift_comp, mul_assoc, List.sum_cons]
    congr 3
    push_cast; ring

end OMA.S_arxiv_2611_23687

open OMA.S_arxiv_2611_23687

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_23687.main := by
  intro A _ _ _ coeff Lneg bracket n parts _ _ hw f
  subst hw
  exact prodshift coeff Lneg bracket parts f
