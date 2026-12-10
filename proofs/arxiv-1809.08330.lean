import OMAStatements.S_arxiv_1809_08330
import Mathlib

open scoped Classical

namespace OMA.S_arxiv_1809_08330

lemma thr_mono {n : ℕ} (hn : 0 < n) {α : ℝ} (hα : 0 < α) {a b : ℕ} (hab : a ≤ b) :
    threshold n α a ≤ threshold n α b := by
  unfold threshold
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hab' : (a : ℝ) ≤ b := by exact_mod_cast hab
  apply div_le_div_of_nonneg_right _ hn'.le
  exact mul_le_mul_of_nonneg_left hab' hα.le

lemma thr_nonneg {n : ℕ} {α : ℝ} (hα : 0 < α) (k : ℕ) : 0 ≤ threshold n α k := by
  unfold threshold
  positivity

lemma mem_below {n : ℕ} (q : Fin n → ℝ) (t : ℝ) (j : Fin n) :
    j ∈ below q t ↔ q j ≤ t := by
  simp [below]

lemma mem_eligible {n : ℕ} (q : Fin n → ℝ) (α : ℝ) (k : ℕ) :
    k ∈ eligible q α ↔ k ≤ n ∧ k ≤ (below q (threshold n α k)).card := by
  simp [eligible, Nat.lt_succ_iff]

lemma rc_mem {n : ℕ} (q : Fin n → ℝ) (α : ℝ) : rejectionCount q α ∈ eligible q α := by
  unfold rejectionCount
  exact Finset.max'_mem _ _

lemma le_rc {n : ℕ} (q : Fin n → ℝ) (α : ℝ) {k : ℕ} (hk : k ∈ eligible q α) :
    k ≤ rejectionCount q α := by
  unfold rejectionCount
  exact Finset.le_max' _ _ hk

end OMA.S_arxiv_1809_08330

open OMA.S_arxiv_1809_08330

theorem OMA.solution : type_of% @OMA.S_arxiv_1809_08330.main := by
  intro n p hp α hα i r rZero
  have hn : 0 < n := Fin.pos i
  have hα0 : 0 < α := hα.1
  have hr : r ∈ eligible p α := rc_mem p α
  have hrZ : rZero ∈ eligible (Function.update p i 0) α := rc_mem _ α
  have hrmax : ∀ k, k ∈ eligible p α → k ≤ r := fun k hk => le_rc p α hk
  have hrZmax : ∀ k, k ∈ eligible (Function.update p i 0) α → k ≤ rZero :=
    fun k hk => le_rc _ α hk
  clear_value r rZero
  have hsub : ∀ t : ℝ, 0 ≤ t → below p t ⊆ below (Function.update p i 0) t := by
    intro t ht j hj
    rw [mem_below] at hj ⊢
    by_cases hji : j = i
    · rw [hji, Function.update_self]
      exact ht
    · rw [Function.update_of_ne hji]
      exact hj
  have hmonoB : ∀ (q : Fin n → ℝ) (s t : ℝ), s ≤ t → below q s ⊆ below q t := by
    intro q s t hst j hj
    rw [mem_below] at hj ⊢
    linarith
  have h4 : r ≤ rZero := by
    apply hrZmax
    rw [mem_eligible] at hr ⊢
    exact ⟨hr.1, hr.2.trans (Finset.card_le_card (hsub _ (thr_nonneg hα0 _)))⟩
  have h5 : p i ≤ threshold n α rZero → rZero = r := by
    intro h
    have heq : below p (threshold n α rZero)
        = below (Function.update p i 0) (threshold n α rZero) := by
      ext j
      rw [mem_below, mem_below]
      by_cases hji : j = i
      · rw [hji, Function.update_self]
        exact ⟨fun _ => thr_nonneg hα0 _, fun _ => h⟩
      · rw [Function.update_of_ne hji]
    have hmem : rZero ∈ eligible p α := by
      rw [mem_eligible] at hrZ ⊢
      rw [heq]
      exact hrZ
    exact le_antisymm (hrmax _ hmem) h4
  have h6 : rZero = r → p i ≤ threshold n α rZero := by
    intro h
    by_contra hcon
    rw [h] at hcon
    have hni : i ∉ below p (threshold n α r) := by
      rw [mem_below]
      exact hcon
    have hi : i ∈ below (Function.update p i 0) (threshold n α r) := by
      rw [mem_below, Function.update_self]
      exact thr_nonneg hα0 r
    have hins : insert i (below p (threshold n α r))
        ⊆ below (Function.update p i 0) (threshold n α r) :=
      Finset.insert_subset_iff.mpr ⟨hi, hsub _ (thr_nonneg hα0 _)⟩
    have hc1 : r + 1 ≤ (below (Function.update p i 0) (threshold n α r)).card := by
      have h1 := Finset.card_le_card hins
      rw [Finset.card_insert_of_notMem hni] at h1
      have h2 := ((mem_eligible p α r).mp hr).2
      omega
    have hc2 : (below (Function.update p i 0) (threshold n α r)).card ≤ n := by
      have h1 := Finset.card_le_univ (below (Function.update p i 0) (threshold n α r))
      rw [Fintype.card_fin] at h1
      exact h1
    have hc3 : (below (Function.update p i 0) (threshold n α r)).card
        ≤ (below (Function.update p i 0) (threshold n α (r + 1))).card :=
      Finset.card_le_card (hmonoB _ _ _ (thr_mono hn hα0 (Nat.le_succ r)))
    have hel : r + 1 ∈ eligible (Function.update p i 0) α := by
      rw [mem_eligible]
      exact ⟨by omega, by omega⟩
    have h' : r + 1 ≤ rZero := hrZmax _ hel
    omega
  refine ⟨⟨fun h => h.trans (thr_mono hn hα0 h4), fun h => ?_⟩, ⟨h5, h6⟩⟩
  have h7 := h5 h
  rw [h7] at h
  exact h
