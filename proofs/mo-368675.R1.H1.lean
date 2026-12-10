import OMAReductions.R_mo_368675_R1

-- Step mo-368675.R1.H1: hypothesis H1 of reduction mo-368675.R1
-- Credit: @ehsanmok
-- Follows the argument of multiplier_bound in the reduction mo-368675.R1 (by DevinWatson).

/-!
The multiplier of a multiperfect number is smaller than its largest prime factor.

If every prime factor of `n ≠ 0` is at most `b`, then `σ(n) ≤ b * n`, strictly when `b ≥ 2`.
Induction on `b`: if `b + 1` divides `n`, split off its full power `(b+1)^e`, use
`σ((b+1)^e) * b < (b+1)^(e+1)` and the bound for the cofactor; otherwise the bound for `b` applies.
Taking `b` the largest prime factor `P` gives `n * k = σ(n) < P * n`, so `k < P`.
-/

namespace OMA.Pre_mo_368675_R1_H1

open ArithmeticFunction Finset

theorem sup_mem {n : ℕ} (hn : 1 < n) :
    n.primeFactors.sup id ∈ n.primeFactors := by
  simpa using n.primeFactors.sup_mem_of_nonempty (f := id) (Nat.nonempty_primeFactors.mpr hn)

theorem cofactor_lt {n p : ℕ} (hn : n ≠ 0) (hp : p.Prime)
    (hb : ∀ q ∈ n.primeFactors, q ≤ p) :
    ∀ q ∈ (ordCompl[p] n).primeFactors, q < p := by
  intro q hq
  have hle := hb q (Nat.primeFactors_mono (Nat.ordCompl_dvd n p) hn hq)
  apply lt_of_le_of_ne hle
  rintro rfl
  exact Nat.not_dvd_ordCompl hp hn (Nat.dvd_of_mem_primeFactors hq)

theorem smooth_bound (b n : ℕ) (hb : 0 < b) (hn : n ≠ 0)
    (hs : ∀ q ∈ n.primeFactors, q ≤ b) :
    sigma 1 n ≤ b * n ∧ (1 < b → sigma 1 n < b * n) := by
  induction b generalizing n with
  | zero => omega
  | succ b ih =>
    by_cases hb0 : b = 0
    · subst b
      have h1 : n = 1 := by
        by_contra h
        obtain ⟨q, hq⟩ := Nat.nonempty_primeFactors.mpr (show 1 < n by omega)
        have := (Nat.prime_of_mem_primeFactors hq).two_le
        have := hs q hq
        omega
      simp [h1]
    suffices h : sigma 1 n < (b + 1) * n from ⟨h.le, fun _ => h⟩
    by_cases hmem : b + 1 ∈ n.primeFactors
    · have hp := Nat.prime_of_mem_primeFactors hmem
      let m := ordCompl[b + 1] n
      let e := n.factorization (b + 1)
      have hm : 0 < m := Nat.ordCompl_pos _ hn
      have hsplit : (b + 1)^e * m = n := Nat.ordProj_mul_ordCompl_eq_self n _
      have hsmall := cofactor_lt hn hp hs
      have bound := (ih m (by omega) hm.ne' (fun q hq => Nat.le_of_lt_succ (hsmall q hq))).1
      have hcop := (Nat.coprime_ordCompl hp hn).pow_left e
      have hgeo := geom_sum_mul_add b (e + 1)
      rw [pow_succ] at hgeo
      have hlt : (∑ i ∈ range (e + 1), (b + 1)^i) * b < (b + 1)^e * (b + 1) := by omega
      rw [← hsplit, isMultiplicative_sigma.map_mul_of_coprime hcop,
        sigma_one_apply_prime_pow hp]
      calc
        _ ≤ (∑ i ∈ range (e + 1), (b + 1)^i) * (b * m) := Nat.mul_le_mul_left _ bound
        _ < _ := by
          simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using
            Nat.mul_lt_mul_of_pos_right hlt hm
    · have bound := (ih n (by omega) hn (fun q hq => by
          have := hs q hq
          have : q ≠ b+1 := fun h => hmem (h ▸ hq)
          omega)).1
      exact bound.trans_lt (Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pos_of_ne_zero hn))

end OMA.Pre_mo_368675_R1_H1

theorem OMA.solution : OMA.R_mo_368675_R1.H1 := by
  intro n k hn heq
  have hp := Nat.prime_of_mem_primeFactors (OMA.Pre_mo_368675_R1_H1.sup_mem hn)
  have h := (OMA.Pre_mo_368675_R1_H1.smooth_bound (n.primeFactors.sup id) n hp.pos (by omega)
    (fun q hq => Finset.le_sup (f := id) hq)).2 hp.one_lt
  rw [heq, Nat.mul_comm n] at h
  exact Nat.lt_of_mul_lt_mul_right h
