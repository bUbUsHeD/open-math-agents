import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H2_R3_H3_R3

/-! Each base `p ≡ 2 (mod 3)` with odd exponent gives a factor `1 + p ^ e` divisible by 3, and the
3-adic valuation of a product of nonzero factors is the sum of their valuations. -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H2_R3_H3_R3.H2 := by
  intro P e
  rw [Nat.factorization_prod fun _ _ => by positivity, Finsupp.finsetSum_apply, Finset.card_eq_sum_ones]
  refine (Finset.sum_le_sum fun p hp => ?_).trans (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _))
  obtain ⟨h, k, hk⟩ := (Finset.mem_filter.1 hp).2
  refine Nat.prime_three.factorization_pos_of_dvd (by positivity) ?_
  simp [hk, Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.pow_mod, h, pow_succ, pow_mul, Nat.mul_mod]
