import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H1_R1_H2_R1_H1_R1_H2_R1_H2_R2
import Mathlib

open Finset

theorem OMA.solution :
    OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H1_R1_H2_R1_H1_R1_H2_R1_H2_R2.H1 := by
  intro N A hlt
  let E : Finset (ℕ × ℕ) :=
    (A ×ˢ Finset.Icc 1 N).filter (fun p => p.1 + p.2 ∈ A ∧ p.1 + 2 * p.2 ∈ A)
  let fib : Fin 12 → Finset (ℕ × ℕ) := fun r => E.filter (fun p => p.2 % 12 = r.val)
  have hsum : ∑ r : Fin 12, (fib r).card = E.card := by
    have h := Finset.card_eq_sum_card_fiberwise
      (f := fun p : ℕ × ℕ => (⟨p.2 % 12, Nat.mod_lt _ (by decide)⟩ : Fin 12))
      (s := E) (t := (Finset.univ : Finset (Fin 12))) (fun _ _ => Finset.mem_univ _)
    rw [h]
    refine Finset.sum_congr rfl (fun r _ => congrArg Finset.card ?_)
    ext p
    simp [fib, Fin.ext_iff]
  by_contra! hle
  have hsum_le : ∑ r : Fin 12, 12 * (fib r).card ≤ ∑ _r : Fin 12, N := by
    refine Finset.sum_le_sum (fun r _ => ?_)
    have hfib_eq : fib r = (A ×ˢ Finset.Icc 1 N).filter
        (fun p => p.1 + p.2 ∈ A ∧ p.1 + 2 * p.2 ∈ A ∧ p.2 % 12 = r.val) := by
      ext p
      simp [fib, E, and_assoc]
    rw [hfib_eq]
    exact hle r
  rw [← Finset.mul_sum, hsum, Finset.sum_const, Finset.card_fin, smul_eq_mul] at hsum_le
  change N < E.card at hlt
  omega
