import OMAStatements.S_arxiv_2608_16737
import Mathlib

/-- One-variable step: Bernoulli's inequality plus Pascal and absorption identities. -/
lemma OMA.keyK (n k : ℕ) (m a : ℝ) (hm : 0 ≤ m) (ha : 0 ≤ a) :
    (n.choose (k + 1) : ℝ) * m ^ (k + 1) + a * ((n.choose k : ℝ) * m ^ k)
      ≤ ((n + 1).choose (k + 1) : ℝ) * (((n : ℝ) * m + a) / ((n : ℝ) + 1)) ^ (k + 1) := by
  have hP : (((n + 1).choose (k + 1) : ℕ) : ℝ) = (n.choose k : ℝ) + (n.choose (k + 1) : ℝ) := by
    rw [Nat.choose_succ_succ]; push_cast; ring
  have hA : ((n : ℝ) + 1) * (n.choose k : ℝ) = ((n + 1).choose (k + 1) : ℝ) * ((k : ℝ) + 1) := by
    exact_mod_cast Nat.add_one_mul_choose_eq n k
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rcases hm.eq_or_lt with hm0 | hmpos
  · subst hm0
    cases k with
    | zero =>
      simp only [Nat.choose_zero_right, Nat.choose_one_right, zero_add, pow_zero, pow_one,
        mul_zero, Nat.cast_one, mul_one]
      push_cast
      apply le_of_eq
      field_simp
    | succ j =>
      have h0 : (n.choose (j + 1 + 1) : ℝ) * (0 : ℝ) ^ (j + 1 + 1)
          + a * ((n.choose (j + 1) : ℝ) * (0 : ℝ) ^ (j + 1)) = 0 := by
        simp
      rw [h0]
      have hbase : 0 ≤ ((n : ℝ) * 0 + a) / ((n : ℝ) + 1) := by
        apply div_nonneg _ hn.le
        simpa using ha
      exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hbase _)
  · obtain ⟨r, hr⟩ : ∃ r : ℝ, r = (a - m) / (((n : ℝ) + 1) * m) := ⟨_, rfl⟩
    have hr' : r * (((n : ℝ) + 1) * m) = a - m := by
      rw [hr]; field_simp
    have h1 : ((n : ℝ) * m + a) / ((n : ℝ) + 1) = m * (1 + r) := by
      rw [div_eq_iff hn.ne']
      linear_combination -hr'
    have hr2 : -2 ≤ r := by
      have h3 : r = a / (((n : ℝ) + 1) * m) - 1 / ((n : ℝ) + 1) := by
        rw [hr]; field_simp
      have h4 : 0 ≤ a / (((n : ℝ) + 1) * m) := by positivity
      have h5 : 1 / ((n : ℝ) + 1) ≤ 1 := by
        rw [div_le_one hn]
        linarith [Nat.cast_nonneg (α := ℝ) n]
      linarith
    have hB := one_add_mul_le_pow hr2 (k + 1)
    rw [h1, mul_pow]
    have hC : 0 ≤ ((n + 1).choose (k + 1) : ℝ) * m ^ (k + 1) := by positivity
    calc (n.choose (k + 1) : ℝ) * m ^ (k + 1) + a * ((n.choose k : ℝ) * m ^ k)
        = ((n + 1).choose (k + 1) : ℝ) * m ^ (k + 1) * (1 + ((k + 1 : ℕ) : ℝ) * r) := by
          push_cast
          linear_combination (-(m ^ (k + 1))) * hP + m ^ (k + 1) * r * hA
            - (n.choose k : ℝ) * m ^ k * hr'
      _ ≤ ((n + 1).choose (k + 1) : ℝ) * m ^ (k + 1) * (1 + r) ^ (k + 1) :=
          mul_le_mul_of_nonneg_left hB hC
      _ = ((n + 1).choose (k + 1) : ℝ) * (m ^ (k + 1) * (1 + r) ^ (k + 1)) := by ring

/-- Recursion for elementary symmetric functions of a multiset. -/
lemma OMA.esymm_cons_succ (a : ℝ) (s : Multiset ℝ) (k : ℕ) :
    (a ::ₘ s).esymm (k + 1) = s.esymm (k + 1) + a * s.esymm k := by
  simp only [Multiset.esymm, Multiset.powersetCard_cons, Multiset.map_add, Multiset.sum_add,
    Multiset.map_map, Function.comp_def, Multiset.prod_cons, Multiset.sum_map_mul_left]

/-- Maclaurin's inequality (first versus k-th symmetric mean) for multisets. -/
lemma OMA.maclaurinM (s : Multiset ℝ) : (∀ x ∈ s, 0 ≤ x) → ∀ k : ℕ,
    s.esymm k ≤ ((Multiset.card s).choose k : ℝ) * (s.sum / (Multiset.card s : ℝ)) ^ k := by
  induction s using Multiset.induction_on with
  | empty =>
    intro _ k
    cases k with
    | zero => simp [Multiset.esymm]
    | succ k => simp [Multiset.esymm, Multiset.powersetCard_zero_right]
  | cons a s ih =>
    intro hs k
    have ha : 0 ≤ a := hs a (Multiset.mem_cons_self a s)
    have hs' : ∀ x ∈ s, 0 ≤ x := fun x hx => hs x (Multiset.mem_cons_of_mem hx)
    cases k with
    | zero => simp [Multiset.esymm]
    | succ k =>
      rw [OMA.esymm_cons_succ, Multiset.sum_cons, Multiset.card_cons]
      have h1 := ih hs' (k + 1)
      have h2 := ih hs' k
      have hm : 0 ≤ s.sum / (Multiset.card s : ℝ) :=
        div_nonneg (Multiset.sum_nonneg hs') (Nat.cast_nonneg _)
      have hK := OMA.keyK (Multiset.card s) k (s.sum / (Multiset.card s : ℝ)) a hm ha
      have hsum : (Multiset.card s : ℝ) * (s.sum / (Multiset.card s : ℝ)) = s.sum := by
        rcases Nat.eq_zero_or_pos (Multiset.card s) with h0 | hpos
        · have hs0 : s = 0 := Multiset.card_eq_zero.mp h0
          subst hs0
          simp
        · have hne : (Multiset.card s : ℝ) ≠ 0 := by exact_mod_cast hpos.ne'
          field_simp
      rw [hsum] at hK
      have h3 : a * s.esymm k
          ≤ a * (((Multiset.card s).choose k : ℝ) * (s.sum / (Multiset.card s : ℝ)) ^ k) :=
        mul_le_mul_of_nonneg_left h2 ha
      have hcast : ((Multiset.card s + 1 : ℕ) : ℝ) = (Multiset.card s : ℝ) + 1 := by push_cast; ring
      rw [hcast, add_comm a s.sum]
      exact le_trans (add_le_add h1 h3) hK

theorem OMA.solution : type_of% @OMA.S_arxiv_2608_16737.main := by
  intro h b hb k
  have hM := OMA.maclaurinM (Finset.univ.val.map b) (by
    intro x hx
    obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hx
    exact hb i) k
  have hc : Multiset.card (Finset.univ.val.map b) = h := by
    rw [Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_fin]
  have hsum : (Finset.univ.val.map b).sum = ∑ i, b i := rfl
  rw [Finset.esymm_map_val, hc, hsum] at hM
  exact hM
