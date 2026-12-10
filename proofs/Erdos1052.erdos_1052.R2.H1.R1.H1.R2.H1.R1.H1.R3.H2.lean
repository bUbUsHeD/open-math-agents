import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H1_R1_H1_R3
import Mathlib

/-!
Induction on the finite set: each factor `1 + p ^ e` with `p % 3 = 2` and `e` odd is divisible
by `p + 1`, hence by `3`, and every factor is nonzero, so each such factor adds at least one to
the `3`-adic valuation of the product.
-/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H1_R1_H1_R3.H2 := by
  intro P e
  induction P using Finset.induction_on with
  | empty => simp
  | insert a P ha ih =>
    have hne : ∀ p, 1 + p ^ e p ≠ 0 := fun p => by positivity
    have hprod : (∏ p ∈ P, (1 + p ^ e p)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun p _ => hne p)
    rw [Finset.prod_insert ha, Nat.factorization_mul (hne a) hprod]
    simp only [Finsupp.add_apply]
    rw [Finset.filter_insert]
    by_cases hc : a % 3 = 2 ∧ Odd (e a)
    · rw [if_pos hc, Finset.card_insert_of_notMem (by simp [ha])]
      have hd : 3 ∣ 1 + a ^ e a := by
        have h1 := Odd.nat_add_dvd_pow_add_pow a 1 hc.2
        have h2 : 3 ∣ a + 1 := by omega
        simpa [add_comm] using h2.trans h1
      have := Nat.Prime.factorization_pos_of_dvd Nat.prime_three (hne a) hd
      omega
    · rw [if_neg hc]
      omega
