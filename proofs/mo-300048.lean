import OMAStatements.S_mo_300048
import Mathlib

/-! Apply the supporting linear functionals to the convex hulls. -/
open OMA.S_mo_300048 in
open Finset in
open Set in
theorem OMA.solution : type_of% @OMA.S_mo_300048.main := by
  have a {V : Type} (p : V → Space) (S : Set Space) (l : Space →ₗ[ℝ] ℝ) (b : ℝ)
      (h : ∀ x ∈ S, l x ≤ b) : ∀ x ∈ convexHull ℝ S, l x ≤ b := by
    intro x hx
    have hc : Convex ℝ {y : Space | l y ≤ b} := convex_halfSpace_le l.isLinear b
    exact convexHull_min h hc hx
  have d {V : Type} (p : V → Space) (S : Set Space) (l : Space →ₗ[ℝ] ℝ) (b : ℝ)
      (h : ∀ x ∈ S, b ≤ l x) : ∀ x ∈ convexHull ℝ S, b ≤ l x := by
    intro x hx
    have hc : Convex ℝ {y : Space | b ≤ l y} := convex_halfSpace_ge l.isLinear b
    exact convexHull_min h hc hx
  have e {V : Type} (p : V → Space) (o : Space)
      (ho : o ∈ interior (convexHull ℝ (range p))) (l : Space →ₗ[ℝ] ℝ) (b : ℝ) (hl : l ≠ 0)
      (B : ∀ k, l (p k) ≤ b) : l o < b := by
    have C : ∀ x ∈ convexHull ℝ (range p), l x ≤ b :=
      a p _ l b (by rintro _ ⟨k, rfl⟩; exact B k)
    obtain ⟨v0, hv0⟩ : ∃ v, l v ≠ 0 := by
      by_contra hc
      push Not at hc
      exact hl (LinearMap.ext hc)
    obtain ⟨v, hv⟩ : ∃ v, 0 < l v := by
      rcases lt_or_gt_of_ne hv0 with h | h
      · exact ⟨-v0, by rw [map_neg]; linarith⟩
      · exact ⟨v0, h⟩
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 ho)
    have N : 0 < ‖v‖ + 1 := by positivity
    set c : ℝ := ε / 2 / (‖v‖ + 1) with hc
    have E : 0 < c := by positivity
    set w : Space := c • v with hw
    have O : ‖w‖ < ε := by
      rw [hw, norm_smul, Real.norm_of_nonneg E.le, hc, div_mul_eq_mul_div, div_lt_iff₀ N]
      nlinarith [norm_nonneg v]
    have G : o + w ∈ convexHull ℝ (range p) := by
      apply hball
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
      exact O
    have h1 := C _ G
    have hlw : 0 < l w := by
      rw [hw, map_smul, smul_eq_mul]
      exact mul_pos E hv
    have h2 := C o (interior_subset ho)
    rw [map_add] at h1
    by_contra hcon
    push Not at hcon
    linarith

  intro V _ _ p hp F hvert hF hsecond o ho hplane hcones i j
  constructor
  · rintro ⟨hij, s, hs, hi, hj⟩
    obtain ⟨u, hu, hsu⟩ := hsecond s hs i hi j hj hij
    obtain ⟨l1, b1, ho1, hs1, hn1⟩ := hplane s hs
    obtain ⟨l2, b2, ho2, hs2, hn2⟩ := hplane u hu
    have H : i ∈ u := by
      have : i ∈ s ∩ u := by rw [hsu]; simp
      exact (mem_inter.1 this).2
    have hju : j ∈ u := by
      have : j ∈ s ∩ u := by rw [hsu]; simp
      exact (mem_inter.1 this).2
    refine ⟨hij, l1 + l2, b1 + b2, ?_, ?_, ?_, ?_⟩
    · intro h0
      have e1 : (l1 + l2) (p i) = b1 + b2 := by
        rw [LinearMap.add_apply, hs1 i hi, hs2 i H]
      have e2 : (l1 + l2) o = l1 o + l2 o := LinearMap.add_apply _ _ _
      rw [h0] at e1 e2
      simp at e1 e2
      linarith
    · rw [LinearMap.add_apply, hs1 i hi, hs2 i H]
    · rw [LinearMap.add_apply, hs1 j hj, hs2 j hju]
    · intro k hki hkj
      rw [LinearMap.add_apply]
      have hk : k ∉ s ∩ u := by rw [hsu]; simp [hki, hkj]
      have le1 : l1 (p k) ≤ b1 := by
        by_cases h : k ∈ s
        · exact (hs1 k h).le
        · exact (hn1 k h).le
      have le2 : l2 (p k) ≤ b2 := by
        by_cases h : k ∈ u
        · exact (hs2 k h).le
        · exact (hn2 k h).le
      by_cases h : k ∈ s
      · have h' : k ∉ u := fun h' => hk (mem_inter.2 ⟨h, h'⟩)
        have := hn2 k h'
        linarith
      · have := hn1 k h
        linarith
  · rintro ⟨hij, l, b, hl0, hli, hlj, hlk⟩
    refine ⟨hij, ?_⟩
    have B : ∀ k, l (p k) ≤ b := by
      intro k
      by_cases I : k = i
      · rw [I, hli]
      by_cases J : k = j
      · rw [J, hlj]
      exact (hlk k I J).le
    have hlo := e p o ho l b hl0 B
    set m : Space := (1/2 : ℝ) • (p i + p j) with hm
    have K : l m = b := by
      rw [hm, map_smul, map_add, hli, hlj, smul_eq_mul]; ring
    have hd : m - o ≠ 0 := by
      intro h
      have : l (m - o) = 0 := by rw [h, map_zero]
      rw [map_sub, K] at this
      linarith
    obtain ⟨s, hs, t, ht, hq⟩ := hcones (m - o) hd
    obtain ⟨ls, bs, hos, hss, hns⟩ := hplane s hs
    have hqs : ls (o + t • (m - o)) = bs := by
      apply le_antisymm
      · exact a p _ ls bs (by rintro _ ⟨k, hk, rfl⟩; exact (hss k hk).le) _ hq
      · exact d p _ ls bs (by rintro _ ⟨k, hk, rfl⟩; exact (hss k hk).ge) _ hq
    have L : convexHull ℝ (p '' (↑s : Set V)) ⊆ convexHull ℝ (range p) :=
      convexHull_mono (by rintro _ ⟨k, _, rfl⟩; exact ⟨k, rfl⟩)
    have hlq : l (o + t • (m - o)) ≤ b :=
      a p _ l b (by rintro _ ⟨k, rfl⟩; exact B k) _ (L hq)
    rw [map_add, map_smul, map_sub, K, smul_eq_mul] at hlq
    have ht1 : t ≤ 1 := by nlinarith
    have A : ∀ k, ls (p k) ≤ bs := by
      intro k
      by_cases hk : k ∈ s
      · exact (hss k hk).le
      · exact (hns k hk).le
    have M : ls m ≤ bs := by
      rw [hm, map_smul, map_add, smul_eq_mul]
      have := A i; have := A j
      linarith
    rw [map_add, map_smul, map_sub, smul_eq_mul] at hqs
    have D : ls m = bs := by
      apply le_antisymm M
      nlinarith
    have hsum : ls (p i) + ls (p j) = 2 * bs := by
      rw [hm, map_smul, map_add, smul_eq_mul] at D
      linarith
    have hi : ls (p i) = bs := by have := A i; have := A j; linarith
    have hj : ls (p j) = bs := by have := A i; have := A j; linarith
    refine ⟨s, hs, ?_, ?_⟩
    · by_contra h; have := hns i h; linarith
    · by_contra h; have := hns j h; linarith
