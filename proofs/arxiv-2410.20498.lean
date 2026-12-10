import OMAStatements.S_arxiv_2410_20498
import Mathlib

open Finset

theorem OMA.solution : type_of% @OMA.S_arxiv_2410_20498.main := by
  intro k d hk hkd hall
  set q : ℕ → ℕ := fun a => ∑ i ∈ (Finset.range (d + 1)).filter (fun i => i % k = a), d.choose i
    with hq
  have hk0 : k ≠ 0 := by omega
  have hprim : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / k)) k :=
    Complex.isPrimitiveRoot_exp k hk0
  set ω := Complex.exp (2 * Real.pi * Complex.I / k) with hω
  -- (1 + ω)^d = Σ_a q a ω^a
  have h1 : (1 + ω) ^ d = ∑ a ∈ range k, (q a : ℂ) * ω ^ a := by
    rw [add_comm, add_pow]
    simp only [one_pow, mul_one]
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun i => i % k) (t := range k)
      (fun i _ => Finset.mem_range.mpr (Nat.mod_lt i (by omega)))]
    refine Finset.sum_congr rfl fun a ha => ?_
    simp only [hq]
    push_cast
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hia : i % k = a := (Finset.mem_filter.mp hi).2
    have : ω ^ i = ω ^ a := by
      have e : ω ^ i = ω ^ (i % k) := by
        conv_lhs => rw [← Nat.mod_add_div i k]
        rw [pow_add, pow_mul, hprim.pow_eq_one, one_pow, mul_one]
      rw [e, hia]
    rw [this, mul_comm]
  have hc : ∀ a ∈ range k, (q a : ℂ) * ω ^ a = (q 0 : ℂ) * ω ^ a := by
    intro a ha
    have hqa : q a = q 0 := hall a (Finset.mem_range.mp ha) 0 (by omega)
    rw [hqa]
  rw [Finset.sum_congr rfl hc, ← Finset.mul_sum, hprim.geom_sum_eq_zero (by omega), mul_zero] at h1
  have h2 : 1 + ω = 0 := pow_eq_zero_iff (by omega) |>.mp h1
  have h3 : ω ^ 2 = 1 := by
    have : ω = -1 := by linear_combination h2
    rw [this]; norm_num
  have h4 := hprim.dvd_of_pow_eq_one 2 h3
  have := Nat.le_of_dvd (by norm_num) h4
  omega

