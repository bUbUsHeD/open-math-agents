import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R3_H2_R1_H3_R3
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R3_H2_R1_H3_R3.H1 := by
  intro p e
  have h4 : ∀ k : ℕ, 4 ^ k % 3 = 1 := by
    intro k; rw [Nat.pow_mod]; norm_num
  refine ⟨?_, ?_⟩
  · rintro ⟨hp, k, rfl⟩
    have : p ^ (2 * k + 1) % 3 = 2 := by
      rw [Nat.pow_mod, hp, pow_succ, pow_mul, Nat.mul_mod]
      have := h4 k
      norm_num at this ⊢
      omega
    omega
  · rintro (hp | ⟨hp, k, hk⟩) h
    · have : p ^ e % 3 = 1 := by
        rw [Nat.pow_mod, hp]; simp
      omega
    · subst hk
      have : p ^ (k + k) % 3 = 1 := by
        rw [Nat.pow_mod, hp, ← two_mul, pow_mul]
        have := h4 k
        norm_num [Nat.pow_mod] at this ⊢
      omega
