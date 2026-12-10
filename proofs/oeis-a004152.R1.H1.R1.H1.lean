import OMAReductions.R_oeis_a004152_R1_H1_R1

/-! Bridge from natural-number `Nat.log 2` discrepancy bound to real `Real.log` bound for A004152. -/

open Filter Real
open OMA.S_oeis_a004152 (a)

theorem OMA.solution : OMA.R_oeis_a004152_R1_H1_R1.H1 := by
  rintro ⟨K, N, hbound⟩
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨(K : ℝ) / (2 * Real.log 2), ?_⟩
  rw [eventually_atTop]
  refine ⟨max N 1, fun n hn => ?_⟩
  have hnN : N ≤ n := le_trans (le_max_left _ _) hn
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hnat : (2 : ℝ) * (a n : ℝ) + 9 * (padicValNat 5 n.factorial : ℝ) ≤
      9 * ((Nat.digits 10 n.factorial).length : ℝ) + (K : ℝ) * ((Nat.log 2 n : ℕ) : ℝ) := by
    exact_mod_cast hbound n hnN
  have hpow2 : ((2 : ℕ) ^ Nat.log 2 n : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : n ≠ 0)
  have hlog_le : ((Nat.log 2 n : ℕ) : ℝ) * Real.log 2 ≤ Real.log (n : ℝ) := by
    have h := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ Nat.log 2 n) (by simpa using hpow2)
    simpa [Real.log_pow] using h
  have hlog_div : ((Nat.log 2 n : ℕ) : ℝ) ≤ Real.log (n : ℝ) / Real.log 2 :=
    (le_div_iff₀ hlog2_pos).mpr hlog_le
  have hKmul : (K : ℝ) * ((Nat.log 2 n : ℕ) : ℝ) ≤ (K : ℝ) * (Real.log (n : ℝ) / Real.log 2) :=
    mul_le_mul_of_nonneg_left hlog_div (Nat.cast_nonneg K)
  have hcomb : (2 : ℝ) * (a n : ℝ) + 9 * (padicValNat 5 n.factorial : ℝ) ≤
      9 * ((Nat.digits 10 n.factorial).length : ℝ) + (K : ℝ) * (Real.log (n : ℝ) / Real.log 2) :=
    le_trans hnat (by linarith)
  have hring : (K : ℝ) / (2 * Real.log 2) * Real.log (n : ℝ) =
      (K : ℝ) * (Real.log (n : ℝ) / Real.log 2) / 2 := by ring
  linarith
