import OMAStatements.S_mo_360638
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_360638.main := by
  intro a x ha ha1
  have hstep : ∀ y, |OMA.S_mo_360638.step a y| ≤ a * |y| := by
    intro y
    unfold OMA.S_mo_360638.step
    split_ifs
    · simp; positivity
    · rw [abs_mul, abs_of_pos ha]
  have hb : ∀ n, |OMA.S_mo_360638.orbit a x n| ≤ a ^ n * |x| := by
    intro n
    induction n with
    | zero => simp [OMA.S_mo_360638.orbit]
    | succ n ih =>
      calc |OMA.S_mo_360638.orbit a x (n+1)| ≤ a * |OMA.S_mo_360638.orbit a x n| := hstep _
        _ ≤ a * (a ^ n * |x|) := mul_le_mul_of_nonneg_left ih ha.le
        _ = a ^ (n+1) * |x| := by ring
  refine ⟨hb, ?_⟩
  have hl : Filter.Tendsto (fun n => a ^ n * |x|) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one ha.le ha1).mul_const |x|
  exact squeeze_zero_norm hb hl

