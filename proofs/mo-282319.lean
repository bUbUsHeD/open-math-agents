import OMAStatements.S_mo_282319

theorem OMA.solution : type_of% @OMA.S_mo_282319.main := by
  intro N
  induction N with
  | zero => norm_num
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    have h1 : (N : ℝ) + 1 ≠ 0 := by positivity
    have h2 : (N : ℝ) + 2 ≠ 0 := by positivity
    have h3 : (N : ℝ) + 3 ≠ 0 := by positivity
    have h4 : ((N : ℝ) + 2) ^ 2 - 1 ≠ 0 := by nlinarith [Nat.cast_nonneg (α := ℝ) N]
    field_simp
    ring
