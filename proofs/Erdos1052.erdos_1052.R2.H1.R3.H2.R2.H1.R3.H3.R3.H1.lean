import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R2_H1_R3_H3_R3
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R2_H1_R3_H3_R3.H1 := by
  intro p e
  have key : ∀ k : ℕ, 4 ^ k % 3 = 1 := by
    intro k; rw [Nat.pow_mod]; simp
  refine ⟨fun ⟨hp, k, hk⟩ => ?_, fun h => ?_⟩
  · subst hk
    apply Nat.dvd_of_mod_eq_zero
    have : p ^ (2 * k + 1) % 3 = 2 := by
      rw [Nat.pow_mod, hp, pow_succ, pow_mul]
      norm_num [Nat.mul_mod, key]
    omega
  · rw [Nat.dvd_iff_mod_eq_zero]
    rcases h with hp | ⟨hp, k, hk⟩
    · have : p ^ e % 3 = 1 := by
        rw [Nat.pow_mod, hp]; simp
      omega
    · have : p ^ e % 3 = 1 := by
        rw [Nat.pow_mod, hp, hk, ← two_mul, pow_mul]
        norm_num [Nat.pow_mod]
      omega
