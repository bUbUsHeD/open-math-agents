import OMAStatements.S_arxiv_2205_14416
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2205_14416.main := by
  intro q z w hq hz hw hzw
  have ha : 0 < ((q : ℂ) + z).re := by
    simp only [Complex.add_re, Complex.ofReal_re]
    linarith
  have hb : q ≤ ((q : ℂ) + w).re := by
    simp only [Complex.add_re, Complex.ofReal_re]
    linarith
  have hb0 : 0 < ((q : ℂ) + w).re := lt_of_lt_of_le hq hb
  have hqa : q ≤ ((q : ℂ) + z).re := by
    simp only [Complex.add_re, Complex.ofReal_re]
    linarith
  have hdiff : ‖((q : ℂ) + z) - ((q : ℂ) + w)‖ ≤ q := by
    have e : ((q : ℂ) + z) - ((q : ℂ) + w) = z - w := by ring
    rw [e]
    exact hzw
  -- a.re ≤ 2 * b.re
  have hre : ((q : ℂ) + z).re ≤ 2 * ((q : ℂ) + w).re := by
    have h1 : (((q : ℂ) + z) - ((q : ℂ) + w)).re ≤ ‖((q : ℂ) + z) - ((q : ℂ) + w)‖ :=
      Complex.re_le_norm _
    rw [Complex.sub_re] at h1
    linarith
  -- ‖b‖ ≤ 2 * ‖a‖
  have hnorm : ‖(q : ℂ) + w‖ ≤ 2 * ‖(q : ℂ) + z‖ := by
    have h1 : ‖(q : ℂ) + w‖ ≤ ‖(q : ℂ) + z‖ + ‖((q : ℂ) + z) - ((q : ℂ) + w)‖ := by
      have h2 := norm_sub_le ((q : ℂ) + z) (((q : ℂ) + z) - ((q : ℂ) + w))
      have e : ((q : ℂ) + z) - (((q : ℂ) + z) - ((q : ℂ) + w)) = (q : ℂ) + w := by ring
      rw [e] at h2
      exact h2
    have h3 : ((q : ℂ) + z).re ≤ ‖(q : ℂ) + z‖ := Complex.re_le_norm _
    linarith
  have hna : 0 < ‖(q : ℂ) + z‖ := lt_of_lt_of_le ha (Complex.re_le_norm _)
  have hnb : 0 < ‖(q : ℂ) + w‖ := lt_of_lt_of_le hb0 (Complex.re_le_norm _)
  have hsq : Complex.normSq ((q : ℂ) + w) ≤ 4 * Complex.normSq ((q : ℂ) + z) := by
    rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
    nlinarith
  have hnsa : 0 < Complex.normSq ((q : ℂ) + z) := by
    rw [Complex.normSq_eq_norm_sq]
    positivity
  have hnsb : 0 < Complex.normSq ((q : ℂ) + w) := by
    rw [Complex.normSq_eq_norm_sq]
    positivity
  rw [one_div, one_div, Complex.inv_re, Complex.inv_re, mul_div_assoc', div_le_div_iff₀ hnsa hnsb]
  nlinarith [mul_pos ha hnsa, mul_pos hb0 hnsb]
