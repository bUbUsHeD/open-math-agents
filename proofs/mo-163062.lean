import OMAStatements.S_mo_163062
import Mathlib

open OMA.S_mo_163062

lemma OMA.aux_lin (b v : ℝ × ℝ) (t : ℝ) :
    linearTerm b (t • v) = t * linearTerm b v := by
  simp only [linearTerm, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

lemma OMA.aux_quad (q₁₁ q₁₂ q₂₂ : ℝ) (v : ℝ × ℝ) (t : ℝ) :
    quadraticTerm q₁₁ q₁₂ q₂₂ (t • v) = t ^ 2 * quadraticTerm q₁₁ q₁₂ q₂₂ v := by
  simp only [quadraticTerm, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

lemma OMA.aux_sqrt (v : ℝ × ℝ) (t : ℝ) (ht : 0 ≤ t) :
    Real.sqrt (squaredLength (t • v)) = t * Real.sqrt (squaredLength v) := by
  have h : squaredLength (t • v) = t ^ 2 * squaredLength v := by
    simp only [squaredLength, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  rw [h, Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht]

lemma OMA.aux_fwd (a d qv : ℝ)
    (h : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → 0 ≤ a - t * d + t ^ 2 * qv) :
    0 ≤ a ∧ d ≤ a + qv ∧ (0 < d → d < 2 * qv → d ^ 2 ≤ 4 * qv * a) := by
  refine ⟨?_, ?_, ?_⟩
  · have h0 := h 0 le_rfl zero_le_one
    linarith
  · have h1 := h 1 zero_le_one le_rfl
    linarith
  · intro hd hlt
    have hqpos : 0 < qv := by linarith
    have hne : (2 * qv) ≠ 0 := by
      have : 0 < 2 * qv := by linarith
      exact this.ne'
    obtain ⟨t, rfl⟩ : ∃ t, d = t * (2 * qv) :=
      ⟨d / (2 * qv), (div_mul_cancel₀ d hne).symm⟩
    have ht0 : 0 ≤ t := by
      rcases le_or_gt 0 t with h0 | h0
      · exact h0
      · nlinarith [mul_pos (neg_pos.2 h0) hqpos]
    have ht1 : t ≤ 1 := by
      rcases le_or_gt t 1 with h1 | h1
      · exact h1
      · nlinarith [mul_pos (sub_pos.2 h1) hqpos]
    have h2 := h t ht0 ht1
    nlinarith [mul_nonneg hqpos.le h2]

lemma OMA.aux_bwd (a d qv t : ℝ) (hq : 0 ≤ qv) (ha : 0 ≤ a) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hd1 : d ≤ a + qv) (hd2 : 0 < d → d < 2 * qv → d ^ 2 ≤ 4 * qv * a) :
    0 ≤ a - t * d + t ^ 2 * qv := by
  rcases le_or_gt d 0 with hd | hd
  · nlinarith [mul_nonneg ht0 (neg_nonneg.2 hd), mul_nonneg (sq_nonneg t) hq]
  · rcases le_or_gt (2 * qv) d with hge | hlt
    · have h1 : 0 ≤ d - qv * (1 + t) := by
        nlinarith [mul_nonneg hq (sub_nonneg.2 ht1)]
      nlinarith [mul_nonneg (sub_nonneg.2 ht1) h1]
    · have hqpos : 0 < qv := by linarith
      have h3 := hd2 hd hlt
      have h4 : 0 ≤ 4 * qv * (a - t * d + t ^ 2 * qv) := by
        nlinarith [sq_nonneg (2 * qv * t - d)]
      rcases le_or_gt 0 (a - t * d + t ^ 2 * qv) with h5 | h5
      · exact h5
      · nlinarith [mul_pos hqpos (neg_pos.2 h5)]

theorem OMA.solution : type_of% @OMA.S_mo_163062.main := by
  intro ι _ _ p q a b q₁₁ q₁₂ q₂₂ Q hQ C
  have key : ∀ (v : ℝ × ℝ) (t : ℝ), 0 ≤ t →
      a + linearTerm b (t • v) + Q (t • v) - Real.sqrt (squaredLength (t • v))
        = a - t * (Real.sqrt (squaredLength v) - linearTerm b v) + t ^ 2 * Q v := by
    intro v t ht
    show a + linearTerm b (t • v) + quadraticTerm q₁₁ q₁₂ q₂₂ (t • v)
        - Real.sqrt (squaredLength (t • v))
      = a - t * (Real.sqrt (squaredLength v) - linearTerm b v)
        + t ^ 2 * quadraticTerm q₁₁ q₁₂ q₂₂ v
    rw [OMA.aux_lin, OMA.aux_quad, OMA.aux_sqrt v t ht]
    ring
  constructor
  · intro h
    have hall : ∀ i u, u ∈ Set.Icc (0 : ℝ) 1 → ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
        0 ≤ a - t * (Real.sqrt (squaredLength (edgePoint (p i) (q i) u))
            - linearTerm b (edgePoint (p i) (q i) u))
          + t ^ 2 * Q (edgePoint (p i) (q i) u) := by
      intro i u hu t ht0 ht1
      rw [← key _ t ht0]
      exact h _ ⟨i, u, t, hu, ⟨ht0, ht1⟩, rfl⟩
    refine ⟨?_, ?_⟩
    · obtain ⟨i⟩ := ‹Nonempty ι›
      exact (OMA.aux_fwd a _ _ (hall i 0 ⟨le_rfl, zero_le_one⟩)).1
    · intro i u hu v s d
      exact (OMA.aux_fwd a _ _ (hall i u hu)).2
  · rintro ⟨ha, h⟩ x ⟨i, u, t, hu, ⟨ht0, ht1⟩, rfl⟩
    rw [key _ t ht0]
    obtain ⟨hd1, hd2⟩ := h i u hu
    exact OMA.aux_bwd a _ _ t (hQ _) ha ht0 ht1 hd1 hd2
