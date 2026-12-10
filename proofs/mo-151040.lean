import OMAStatements.S_mo_151040
import Mathlib

open OMA.S_mo_151040

lemma mo151040_aux_sum {V : Type*} [AddCommGroup V] [Module ℝ V] (α : ℝ) (M : ℕ → V) (t : ℕ) :
    ∑ i ∈ Finset.Icc 1 (t + 1), (α * (1 - α) ^ (t + 1 - i)) • M i
      = (1 - α) • ∑ i ∈ Finset.Icc 1 t, (α * (1 - α) ^ (t - i)) • M i + α • M (t + 1) := by
  rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ t + 1), Finset.smul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_Icc] at hi
    have hti : t + 1 - i = (t - i) + 1 := by omega
    rw [hti, pow_succ, smul_smul]
    congr 1
    ring
  · simp

lemma mo151040_w_sum (α : ℝ) (t : ℕ) :
    (1 - α) ^ t + ∑ i ∈ Finset.Icc 1 t, α * (1 - α) ^ (t - i) = 1 := by
  induction t with
  | zero => simp
  | succ t ih =>
    have h := mo151040_aux_sum (V := ℝ) α (fun _ => (1 : ℝ)) t
    simp only [smul_eq_mul, mul_one] at h
    rw [h, pow_succ]
    linear_combination (1 - α) * ih

lemma mo151040_mean_eq {N : ℕ} (α : ℝ) (x : ℕ → Fin N → ℝ) (m : Fin N → ℝ)
    (C : Matrix (Fin N) (Fin N) ℝ) (t : ℕ) :
    (state α x m C t).1
      = (1 - α) ^ t • m + ∑ i ∈ Finset.Icc 1 t, (α * (1 - α) ^ (t - i)) • x i := by
  induction t with
  | zero => simp [state]
  | succ t ih =>
    rw [mo151040_aux_sum α x t]
    have hs : (state α x m C (t + 1)).1
        = (state α x m C t).1 + α • (x (t + 1) - (state α x m C t).1) := rfl
    rw [hs, ih, pow_succ]
    module

lemma mo151040_scatter_gen {N : ℕ} (α : ℝ) (x : ℕ → Fin N → ℝ) (m : Fin N → ℝ)
    (C : Matrix (Fin N) (Fin N) ℝ) (t : ℕ) :
    ∀ c : Fin N → ℝ,
      (1 - α) ^ t • (C + Matrix.vecMulVec (m - c) (m - c)) +
          ∑ i ∈ Finset.Icc 1 t, (α * (1 - α) ^ (t - i)) • Matrix.vecMulVec (x i - c) (x i - c)
        = (state α x m C t).2 +
          Matrix.vecMulVec ((state α x m C t).1 - c) ((state α x m C t).1 - c) := by
  induction t with
  | zero =>
    intro c
    simp [state]
  | succ t ih =>
    intro c
    rw [mo151040_aux_sum α (fun i => Matrix.vecMulVec (x i - c) (x i - c)) t]
    have hs1 : (state α x m C (t + 1)).1
        = (state α x m C t).1 + α • (x (t + 1) - (state α x m C t).1) := rfl
    have hs2 : (state α x m C (t + 1)).2
        = (1 - α) • ((state α x m C t).2 + α • Matrix.vecMulVec
            (x (t + 1) - (state α x m C t).1) (x (t + 1) - (state α x m C t).1)) := rfl
    rw [hs1, hs2]
    have h := ih c
    generalize (state α x m C t).1 = μ at h ⊢
    generalize (state α x m C t).2 = S at h ⊢
    generalize (∑ i ∈ Finset.Icc 1 t,
      (α * (1 - α) ^ (t - i)) • Matrix.vecMulVec (x i - c) (x i - c)) = T at h ⊢
    ext j k
    have h' := congrFun (congrFun h j) k
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul,
      Pi.sub_apply, Pi.add_apply, Pi.smul_apply] at h' ⊢
    rw [pow_succ]
    linear_combination (1 - α) * h'

lemma mo151040_scatter_eq {N : ℕ} (α : ℝ) (x : ℕ → Fin N → ℝ) (m : Fin N → ℝ)
    (C : Matrix (Fin N) (Fin N) ℝ) (t : ℕ) :
    (state α x m C t).2
      = (1 - α) ^ t • (C + Matrix.vecMulVec (m - (state α x m C t).1) (m - (state α x m C t).1)) +
        ∑ i ∈ Finset.Icc 1 t, (α * (1 - α) ^ (t - i)) •
          Matrix.vecMulVec (x i - (state α x m C t).1) (x i - (state α x m C t).1) := by
  have h := mo151040_scatter_gen α x m C t (state α x m C t).1
  rw [h]
  simp

lemma mo151040_psd {N : ℕ} (α : ℝ) (x : ℕ → Fin N → ℝ) (m : Fin N → ℝ)
    (C : Matrix (Fin N) (Fin N) ℝ) (hα : 0 < α) (hα1 : α ≤ 1) (hC : C.PosSemidef) (t : ℕ) :
    (state α x m C t).2.PosSemidef := by
  induction t with
  | zero => exact hC
  | succ t ih =>
    have hs2 : (state α x m C (t + 1)).2
        = (1 - α) • ((state α x m C t).2 + α • Matrix.vecMulVec
            (x (t + 1) - (state α x m C t).1) (x (t + 1) - (state α x m C t).1)) := rfl
    rw [hs2]
    have hv : ∀ v : Fin N → ℝ, (Matrix.vecMulVec v v).PosSemidef := fun v => by
      simpa using Matrix.posSemidef_vecMulVec_self_star v
    have h1 : (0 : ℝ) ≤ 1 - α := by linarith
    exact (ih.add ((hv _).smul hα.le)).smul h1

theorem OMA.solution : type_of% @OMA.S_mo_151040.main := by
  intro N α x m C hα hα1 hC t
  exact ⟨mo151040_w_sum α t, mo151040_mean_eq α x m C t, mo151040_scatter_eq α x m C t,
    mo151040_psd α x m C hα hα1 hC t⟩
