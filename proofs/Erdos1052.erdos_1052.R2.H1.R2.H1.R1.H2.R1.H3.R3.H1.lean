import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H2_R1_H3_R3
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H2_R1_H3_R3.H1 := by
  intro p e
  have key : ∀ k : ℕ, p % 3 = 2 → (p ^ 2) ^ k % 3 = 1 := by
    intro k hp
    have : p ^ 2 % 3 = 1 := by rw [Nat.pow_mod, hp]
    rw [Nat.pow_mod, this]; simp
  refine ⟨?_, ?_⟩
  · rintro ⟨hp, k, rfl⟩
    have h := key k hp
    rw [Nat.dvd_iff_mod_eq_zero, show p ^ (2 * k + 1) = (p ^ 2) ^ k * p by ring,
      Nat.add_mod, Nat.mul_mod, h, hp]
  · rintro (hp | ⟨hp, k, rfl⟩)
    · rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.pow_mod, hp]; simp
    · have h := key k hp
      rw [Nat.dvd_iff_mod_eq_zero, show p ^ (k + k) = (p ^ 2) ^ k by ring]
      omega
