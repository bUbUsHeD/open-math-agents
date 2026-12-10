import OMAStatements.S_mo_415141
import Mathlib

namespace OMA.W282E

open PowerSeries Filter OMA.S_mo_415141

theorem coeff_summand (n k : ℕ) (hk : k ≤ n) : coeff n (summand k) = term n k := by
  simp only [summand, coeff_C_mul, coeff_X_pow_mul', if_pos hk, coeff_rescale,
    invOneSubPow_val_succ_eq_mk_add_choose, coeff_mk, term]
  rw [show k + (n - k) = n by omega]
  ring

theorem coef_eq (n : ℕ) : coefficient n = ∑ k ∈ Finset.Ico 1 (n + 1), term n k := by
  unfold coefficient
  rw [show Finset.Icc 1 n = Finset.Ico 1 (n + 1) by ext; simp]
  apply Finset.sum_congr rfl
  intro k hk
  simp only [Finset.mem_Ico] at hk
  exact coeff_summand n k (by omega)

theorem pow_inv_mul (j : ℕ) : (2 : ℝ) ^ j * (2⁻¹ : ℝ) ^ j = 1 := by
  rw [← mul_pow]; norm_num

theorem key_id (n k : ℕ) (hk : k + 1 ≤ n) :
    term n (k + 1) * ((k + 1 : ℝ) * (1 - (2⁻¹ : ℝ) ^ k) ^ (n - k)) =
      term n k * (((n - k : ℕ) : ℝ) * (2⁻¹ : ℝ) ^ k * (2⁻¹ : ℝ) ^ (k + 1) *
        (1 - (2⁻¹ : ℝ) ^ (k + 1)) ^ (n - (k + 1))) := by
  have hc : (n.choose (k + 1) : ℝ) * (k + 1) = n.choose k * ((n - k : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_succ_right_eq n k
  have hyk : ((2⁻¹ : ℝ) ^ (k + 1)) ^ (k + 1) =
      ((2⁻¹ : ℝ) ^ k) ^ k * ((2⁻¹ : ℝ) ^ k * (2⁻¹ : ℝ) ^ (k + 1)) := by
    rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]; congr 1; ring
  have hm : n - k = (n - (k + 1)) + 1 := by omega
  have hpow : (1 - (2⁻¹ : ℝ) ^ k) ^ (n - k) =
      (1 - (2⁻¹ : ℝ) ^ k) ^ (n - (k + 1)) * (1 - (2⁻¹ : ℝ) ^ k) := by rw [hm, pow_succ]
  unfold term
  rw [hyk, hpow]
  linear_combination (((2⁻¹ : ℝ) ^ k) ^ k * ((2⁻¹ : ℝ) ^ k * (2⁻¹ : ℝ) ^ (k + 1)) *
    (1 - (2⁻¹ : ℝ) ^ (k + 1)) ^ (n - (k + 1)) * ((1 - (2⁻¹ : ℝ) ^ k) ^ (n - (k + 1)) *
      (1 - (2⁻¹ : ℝ) ^ k))) * hc

theorem p_pos (j : ℕ) : 0 < (2⁻¹ : ℝ) ^ j := by positivity

theorem p_le_half (j : ℕ) (hj : 1 ≤ j) : (2⁻¹ : ℝ) ^ j ≤ 1 / 2 := by
  calc (2⁻¹ : ℝ) ^ j ≤ (2⁻¹ : ℝ) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hj
    _ = 1 / 2 := by norm_num

theorem p_anti {i j : ℕ} (h : i ≤ j) : (2⁻¹ : ℝ) ^ j ≤ (2⁻¹ : ℝ) ^ i :=
  pow_le_pow_of_le_one (by norm_num) (by norm_num) h

theorem term_nonneg (n k : ℕ) : 0 ≤ term n k := by
  unfold term
  have : (2⁻¹ : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have : 0 ≤ 1 - (2⁻¹ : ℝ) ^ k := by linarith
  positivity

theorem term_pos (n k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n) : 0 < term n k := by
  unfold term
  have : (2⁻¹ : ℝ) ^ k ≤ 1 / 2 := p_le_half k hk1
  have : 0 < 1 - (2⁻¹ : ℝ) ^ k := by linarith
  have : (0 : ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos hkn
  positivity

theorem p_succ (j : ℕ) : (2⁻¹ : ℝ) ^ (j + 1) = (2⁻¹ : ℝ) ^ j / 2 := by
  rw [pow_succ]; ring

theorem up_step (n t k : ℕ) (hk1 : t + 1 ≤ k) (hkn : k + 1 ≤ n)
    (hn : (n : ℝ) < (t + 1) * 2 ^ (t + 1)) :
    term n (k + 1) ≤ (2 * (2⁻¹ : ℝ) ^ (t + 2) * Real.exp (((t : ℝ) + 1) / 2 + 1)) * term n k := by
  have key := key_id n k hkn
  set x := (2⁻¹ : ℝ) ^ k with hx
  set y := (2⁻¹ : ℝ) ^ (k + 1) with hy
  have hyx : y = x / 2 := p_succ k
  have hx0 : 0 < x := p_pos k
  have hxh : x ≤ 1 / 2 := p_le_half k (by omega)
  have hm : n - k = (n - (k + 1)) + 1 := by omega
  set j := n - (k + 1) with hj
  have hmR : ((n - k : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n k
  have hpt1 : (2 : ℝ) ^ (t + 1) * (2⁻¹ : ℝ) ^ (t + 1) = 1 := pow_inv_mul _
  have hpt2 : (2⁻¹ : ℝ) ^ (t + 2) = (2⁻¹ : ℝ) ^ (t + 1) / 2 := p_succ (t + 1)
  have hxle : x ≤ (2⁻¹ : ℝ) ^ (t + 1) := p_anti hk1
  have hyle : y ≤ (2⁻¹ : ℝ) ^ (t + 2) := p_anti (by omega)
  have hP1 : 0 < (2⁻¹ : ℝ) ^ (t + 1) := p_pos _
  have hn0 : (0 : ℝ) ≤ n := by positivity
  have ht2 : ((t : ℝ) + 1) ≤ 2 ^ (t + 1) := by
    have := Nat.lt_two_pow_self (n := t + 1)
    exact_mod_cast this.le
  -- n * p(t+1) < t + 1
  have hnp : (n : ℝ) * (2⁻¹ : ℝ) ^ (t + 1) < t + 1 := by
    have := mul_lt_mul_of_pos_right hn hP1
    calc (n : ℝ) * (2⁻¹ : ℝ) ^ (t + 1) < (t + 1) * 2 ^ (t + 1) * (2⁻¹ : ℝ) ^ (t + 1) := this
      _ = t + 1 := by rw [mul_assoc, hpt1, mul_one]
  have hnp2 : (n : ℝ) * ((2⁻¹ : ℝ) ^ (t + 1)) ^ 2 ≤ 1 := by
    have h1 : ((t : ℝ) + 1) * (2⁻¹ : ℝ) ^ (t + 1) ≤ 1 := by
      calc ((t : ℝ) + 1) * (2⁻¹ : ℝ) ^ (t + 1) ≤ 2 ^ (t + 1) * (2⁻¹ : ℝ) ^ (t + 1) := by gcongr
        _ = 1 := hpt1
    nlinarith
  -- (c)
  have hc : ((n - k : ℕ) : ℝ) * (y + x ^ 2) ≤ ((t : ℝ) + 1) / 2 + 1 := by
    have h1 : ((n - k : ℕ) : ℝ) * (y + x ^ 2) ≤ n * (y + x ^ 2) := by
      apply mul_le_mul_of_nonneg_right hmR; positivity
    have h2 : (n : ℝ) * y ≤ (n : ℝ) * (2⁻¹ : ℝ) ^ (t + 2) := mul_le_mul_of_nonneg_left hyle hn0
    have h3 : (n : ℝ) * x ^ 2 ≤ (n : ℝ) * ((2⁻¹ : ℝ) ^ (t + 1)) ^ 2 := by
      apply mul_le_mul_of_nonneg_left _ hn0; gcongr
    rw [hpt2] at h2
    nlinarith
  -- (d)
  have hd : ((n - k : ℕ) : ℝ) * x ≤ (k : ℝ) + 1 := by
    have h1 : ((n - k : ℕ) : ℝ) * x ≤ n * x := mul_le_mul_of_nonneg_right hmR hx0.le
    have h2 : (n : ℝ) * x ≤ n * (2⁻¹ : ℝ) ^ (t + 1) := mul_le_mul_of_nonneg_left hxle hn0
    have h3 : ((t : ℝ) + 1) ≤ k := by exact_mod_cast hk1
    linarith
  -- (a)
  have ha : (1 - y) ^ j ≤ 2 * (1 - y) ^ (n - k) := by
    rw [hm, pow_succ]
    have : 0 ≤ (1 - y) ^ j := by apply pow_nonneg; linarith
    nlinarith
  -- (b)
  have hb : (1 - y) ^ (n - k) ≤ (1 - x) ^ (n - k) * Real.exp (((n - k : ℕ) : ℝ) * (y + x ^ 2)) := by
    have base : 1 - y ≤ (1 - x) * Real.exp (y + x ^ 2) := by
      have e1 := Real.add_one_le_exp (y + x ^ 2)
      have : 0 ≤ 1 - x := by linarith
      have e2 : (1 - x) * (y + x ^ 2 + 1) ≤ (1 - x) * Real.exp (y + x ^ 2) :=
        mul_le_mul_of_nonneg_left e1 this
      rw [hyx] at e2 ⊢
      nlinarith
    calc (1 - y) ^ (n - k) ≤ ((1 - x) * Real.exp (y + x ^ 2)) ^ (n - k) := by
          apply pow_le_pow_left₀ (by linarith) base
      _ = (1 - x) ^ (n - k) * Real.exp (((n - k : ℕ) : ℝ) * (y + x ^ 2)) := by
          rw [mul_pow, Real.exp_nat_mul]
  have hA : 0 < (k + 1 : ℝ) * (1 - x) ^ (n - k) := by
    have : 0 < 1 - x := by linarith
    positivity
  have hB : ((n - k : ℕ) : ℝ) * x * y * (1 - y) ^ j ≤
      (2 * (2⁻¹ : ℝ) ^ (t + 2) * Real.exp (((t : ℝ) + 1) / 2 + 1)) *
        ((k + 1 : ℝ) * (1 - x) ^ (n - k)) := by
    have hy0 : 0 < y := p_pos _
    have h1x : 0 ≤ (1 - x) ^ (n - k) := by apply pow_nonneg; linarith
    have hE : Real.exp (((n - k : ℕ) : ℝ) * (y + x ^ 2)) ≤ Real.exp (((t : ℝ) + 1) / 2 + 1) :=
      Real.exp_le_exp.2 hc
    calc ((n - k : ℕ) : ℝ) * x * y * (1 - y) ^ j
        ≤ ((n - k : ℕ) : ℝ) * x * y *
            (2 * ((1 - x) ^ (n - k) * Real.exp (((n - k : ℕ) : ℝ) * (y + x ^ 2)))) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          linarith
      _ ≤ ((k : ℝ) + 1) * (2⁻¹ : ℝ) ^ (t + 2) *
            (2 * ((1 - x) ^ (n - k) * Real.exp (((t : ℝ) + 1) / 2 + 1))) := by
          gcongr
      _ = _ := by ring
  have hT := term_nonneg n k
  have : term n (k + 1) * ((k + 1 : ℝ) * (1 - x) ^ (n - k)) ≤
      ((2 * (2⁻¹ : ℝ) ^ (t + 2) * Real.exp (((t : ℝ) + 1) / 2 + 1)) * term n k) *
        ((k + 1 : ℝ) * (1 - x) ^ (n - k)) := by
    rw [key]
    calc term n k * (((n - k : ℕ) : ℝ) * x * y * (1 - y) ^ j)
        ≤ term n k * ((2 * (2⁻¹ : ℝ) ^ (t + 2) * Real.exp (((t : ℝ) + 1) / 2 + 1)) *
          ((k + 1 : ℝ) * (1 - x) ^ (n - k))) := mul_le_mul_of_nonneg_left hB hT
      _ = _ := by ring
  exact le_of_mul_le_mul_right this hA

theorem lo_step (n t k : ℕ) (hk1 : 1 ≤ k) (hkt : k + 1 ≤ t) (ht : 2 ≤ t)
    (hn : t * 2 ^ t ≤ n) :
    term n k ≤ (2 * Real.exp 1 * (2 / Real.exp 1) ^ t) * term n (k + 1) := by
  have htn : t ≤ n := le_trans (Nat.le_mul_of_pos_right t (by positivity)) hn
  have hkn : k + 1 ≤ n := by omega
  have key := key_id n k hkn
  set x := (2⁻¹ : ℝ) ^ k with hx
  set y := (2⁻¹ : ℝ) ^ (k + 1) with hy
  have hyx : y = x / 2 := p_succ k
  have hx0 : 0 < x := p_pos k
  have hy0 : 0 < y := p_pos _
  have hxh : x ≤ 1 / 2 := p_le_half k hk1
  have hm : n - k = (n - (k + 1)) + 1 := by omega
  set j := n - (k + 1) with hj
  set G := ((n - k : ℕ) : ℝ) * y with hG
  have hnR : ((t : ℝ) * 2 ^ t) ≤ n := by exact_mod_cast hn
  have hyt : (2⁻¹ : ℝ) ^ t ≤ y := p_anti hkt
  have hxt : (2⁻¹ : ℝ) ^ t ≤ x := p_anti (by omega)
  have hpt : (2 : ℝ) ^ t * (2⁻¹ : ℝ) ^ t = 1 := pow_inv_mul t
  have htR : (2 : ℝ) ≤ t := by exact_mod_cast ht
  have hkR : (k : ℝ) + 1 ≤ t := by exact_mod_cast hkt
  -- G ≥ t - 1
  have hG1 : (t : ℝ) - 1 ≤ G := by
    have hcast : ((n - k : ℕ) : ℝ) = n - k := by rw [Nat.cast_sub (by omega)]
    have h1 : (t : ℝ) ≤ n * y := by
      calc (t : ℝ) = t * 2 ^ t * (2⁻¹ : ℝ) ^ t := by rw [mul_assoc, hpt, mul_one]
        _ ≤ n * y := by
          apply mul_le_mul hnR hyt (p_pos t).le (by positivity)
    have h2 : (k : ℝ) * y ≤ 1 := by
      have hk2 : (k : ℝ) ≤ 2 ^ k := by exact_mod_cast (Nat.lt_two_pow_self (n := k)).le
      have hyk : y ≤ x := p_anti (by omega)
      calc (k : ℝ) * y ≤ 2 ^ k * x := by
            apply mul_le_mul hk2 hyk hy0.le (by positivity)
        _ = 1 := pow_inv_mul k
    rw [hG, hcast]
    nlinarith
  have hGpos : 0 < G := by linarith
  -- (a)
  have ha : (1 - x) ^ (n - k) ≤ (1 - y) ^ j * Real.exp (-G) := by
    have h1y : 0 ≤ 1 - y := by linarith
    have hbase : 1 - x ≤ (1 - y) ^ 2 := by rw [hyx]; nlinarith
    have hexp : (1 - y) ^ (n - k) ≤ Real.exp (-G) := by
      calc (1 - y) ^ (n - k) ≤ (Real.exp (-y)) ^ (n - k) :=
            pow_le_pow_left₀ h1y (Real.one_sub_le_exp_neg y) _
        _ = Real.exp (-G) := by rw [← Real.exp_nat_mul]; congr 1; rw [hG]; ring
    have hsplit : (1 - y) ^ (n - k) ≤ (1 - y) ^ j := by
      rw [hm, pow_succ]
      have : 0 ≤ (1 - y) ^ j := pow_nonneg h1y _
      nlinarith
    calc (1 - x) ^ (n - k) ≤ ((1 - y) ^ 2) ^ (n - k) :=
          pow_le_pow_left₀ (by linarith) hbase _
      _ = (1 - y) ^ (n - k) * (1 - y) ^ (n - k) := by rw [← pow_mul, ← pow_add]; congr 1; ring
      _ ≤ (1 - y) ^ j * Real.exp (-G) :=
          mul_le_mul hsplit hexp (pow_nonneg h1y _) (pow_nonneg h1y _)
  -- (c)
  have hc : ((k : ℝ) + 1) * Real.exp (-G) ≤ 2 * G * Real.exp (1 - t) := by
    have e1 : Real.exp (-G) ≤ Real.exp (1 - t) := Real.exp_le_exp.2 (by linarith)
    have e0 : 0 ≤ Real.exp (-G) := (Real.exp_pos _).le
    have : ((k : ℝ) + 1) ≤ 2 * G := by linarith
    calc ((k : ℝ) + 1) * Real.exp (-G) ≤ 2 * G * Real.exp (-G) :=
          mul_le_mul_of_nonneg_right this e0
      _ ≤ 2 * G * Real.exp (1 - t) := mul_le_mul_of_nonneg_left e1 (by linarith)
  -- (d)
  have hd : 2 * Real.exp (1 - t) = (2 * Real.exp 1 * (2 / Real.exp 1) ^ t) * (2⁻¹ : ℝ) ^ t := by
    have he : Real.exp (1 - t) = Real.exp 1 * (Real.exp 1)⁻¹ ^ t := by
      rw [Real.exp_sub, ← Real.exp_one_pow, inv_pow, div_eq_mul_inv]
    rw [he, mul_assoc, mul_assoc, ← mul_pow]
    congr 3
    field_simp

  set ρ := 2 * Real.exp 1 * (2 / Real.exp 1) ^ t with hρ
  have hρ0 : 0 ≤ ρ := by positivity
  have h1y : 0 ≤ 1 - y := by linarith
  have hAB : ((k : ℝ) + 1) * (1 - x) ^ (n - k) ≤ ρ * (((n - k : ℕ) : ℝ) * x * y * (1 - y) ^ j) := by
    have hj0 : 0 ≤ (1 - y) ^ j := pow_nonneg h1y _
    calc ((k : ℝ) + 1) * (1 - x) ^ (n - k) ≤ ((k : ℝ) + 1) * ((1 - y) ^ j * Real.exp (-G)) :=
          mul_le_mul_of_nonneg_left ha (by positivity)
      _ = (1 - y) ^ j * (((k : ℝ) + 1) * Real.exp (-G)) := by ring
      _ ≤ (1 - y) ^ j * (2 * G * Real.exp (1 - t)) := mul_le_mul_of_nonneg_left hc hj0
      _ = (1 - y) ^ j * G * (ρ * (2⁻¹ : ℝ) ^ t) := by rw [← hd]; ring
      _ ≤ (1 - y) ^ j * G * (ρ * x) := by gcongr
      _ = ρ * (((n - k : ℕ) : ℝ) * x * y * (1 - y) ^ j) := by rw [hG]; ring
  have hBpos : 0 < ((n - k : ℕ) : ℝ) * x * y * (1 - y) ^ j := by
    have : (0 : ℝ) < ((n - k : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - k by omega)
    have h1y' : 0 < 1 - y := by linarith
    positivity
  have hT := term_nonneg n (k + 1)
  have : term n k * (((n - k : ℕ) : ℝ) * x * y * (1 - y) ^ j) ≤
      (ρ * term n (k + 1)) * (((n - k : ℕ) : ℝ) * x * y * (1 - y) ^ j) := by
    rw [← key]
    calc term n (k + 1) * (((k : ℝ) + 1) * (1 - x) ^ (n - k))
        ≤ term n (k + 1) * (ρ * (((n - k : ℕ) : ℝ) * x * y * (1 - y) ^ j)) :=
          mul_le_mul_of_nonneg_left hAB hT
      _ = _ := by ring
  exact le_of_mul_le_mul_right this hBpos

noncomputable def rU (t : ℕ) : ℝ := 2 * (2⁻¹ : ℝ) ^ (t + 2) * Real.exp (((t : ℝ) + 1) / 2 + 1)

noncomputable def rL (t : ℕ) : ℝ := 2 * Real.exp 1 * (2 / Real.exp 1) ^ t

theorem rU_nonneg (t : ℕ) : 0 ≤ rU t := by unfold rU; positivity

theorem rL_nonneg (t : ℕ) : 0 ≤ rL t := by unfold rL; positivity

theorem geom (ρ : ℝ) (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1 / 2) (N : ℕ) :
    ∑ i ∈ Finset.range N, ρ ^ (i + 1) ≤ 2 * ρ := by
  have hs : ∑ i ∈ Finset.range N, ρ ^ (i + 1) = ρ * ∑ i ∈ Finset.range N, ρ ^ i := by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
  have hg := geom_sum_mul_neg ρ N
  have hpN : 0 ≤ ρ ^ N := pow_nonneg h0 N
  have hS0 : 0 ≤ ∑ i ∈ Finset.range N, ρ ^ i := Finset.sum_nonneg fun i _ => pow_nonneg h0 i
  have hS : ∑ i ∈ Finset.range N, ρ ^ i ≤ 2 := by nlinarith
  rw [hs]; nlinarith

theorem upper_sum (n t : ℕ) (htn : t + 1 ≤ n) (hn : (n : ℝ) < (t + 1) * 2 ^ (t + 1))
    (hr : rU t ≤ 1 / 2) :
    ∑ k ∈ Finset.Ico (t + 2) (n + 1), term n k ≤ 2 * rU t * term n (t + 1) := by
  have chain : ∀ i, t + 2 + i ≤ n → term n (t + 2 + i) ≤ rU t ^ (i + 1) * term n (t + 1) := by
    intro i
    induction i with
    | zero =>
      intro h
      simp only [add_zero, zero_add, pow_one]
      exact up_step n t (t + 1) le_rfl (by omega) hn
    | succ i ih =>
      intro h
      have h1 := up_step n t (t + 2 + i) (by omega) (by omega) hn
      have h2 := ih (by omega)
      rw [show t + 2 + (i + 1) = t + 2 + i + 1 by ring]
      calc term n (t + 2 + i + 1) ≤ rU t * term n (t + 2 + i) := h1
        _ ≤ rU t * (rU t ^ (i + 1) * term n (t + 1)) :=
            mul_le_mul_of_nonneg_left h2 (rU_nonneg t)
        _ = rU t ^ (i + 1 + 1) * term n (t + 1) := by ring
  rw [Finset.sum_Ico_eq_sum_range]
  calc ∑ i ∈ Finset.range (n + 1 - (t + 2)), term n (t + 2 + i)
      ≤ ∑ i ∈ Finset.range (n + 1 - (t + 2)), rU t ^ (i + 1) * term n (t + 1) := by
        apply Finset.sum_le_sum
        intro i hi
        simp only [Finset.mem_range] at hi
        exact chain i (by omega)
    _ = (∑ i ∈ Finset.range (n + 1 - (t + 2)), rU t ^ (i + 1)) * term n (t + 1) := by
        rw [Finset.sum_mul]
    _ ≤ 2 * rU t * term n (t + 1) :=
        mul_le_mul_of_nonneg_right (geom _ (rU_nonneg t) hr _) (term_nonneg _ _)

theorem lower_sum (n t : ℕ) (ht : 2 ≤ t) (hn : t * 2 ^ t ≤ n) (hr : rL t ≤ 1 / 2) :
    ∑ k ∈ Finset.Ico 1 t, term n k ≤ 2 * rL t * term n t := by
  have chain : ∀ i, i + 1 ≤ t - 1 → term n (t - 1 - i) ≤ rL t ^ (i + 1) * term n t := by
    intro i
    induction i with
    | zero =>
      intro h
      have := lo_step n t (t - 1) (by omega) (by omega) ht hn
      rw [show t - 1 + 1 = t by omega] at this
      simp only [Nat.sub_zero, zero_add, pow_one]
      exact this
    | succ i ih =>
      intro h
      have h1 := lo_step n t (t - 1 - (i + 1)) (by omega) (by omega) ht hn
      rw [show t - 1 - (i + 1) + 1 = t - 1 - i by omega] at h1
      have h2 := ih (by omega)
      calc term n (t - 1 - (i + 1)) ≤ rL t * term n (t - 1 - i) := h1
        _ ≤ rL t * (rL t ^ (i + 1) * term n t) :=
            mul_le_mul_of_nonneg_left h2 (rL_nonneg t)
        _ = rL t ^ (i + 1 + 1) * term n t := by ring
  rw [Finset.sum_Ico_eq_sum_range, ← Finset.sum_range_reflect]
  calc ∑ j ∈ Finset.range (t - 1), term n (1 + (t - 1 - 1 - j))
      ≤ ∑ j ∈ Finset.range (t - 1), rL t ^ (j + 1) * term n t := by
        apply Finset.sum_le_sum
        intro j hj
        simp only [Finset.mem_range] at hj
        rw [show 1 + (t - 1 - 1 - j) = t - 1 - j by omega]
        exact chain j (by omega)
    _ = (∑ j ∈ Finset.range (t - 1), rL t ^ (j + 1)) * term n t := by rw [Finset.sum_mul]
    _ ≤ 2 * rL t * term n t :=
        mul_le_mul_of_nonneg_right (geom _ (rL_nonneg t) hr _) (term_nonneg _ _)

theorem bounds (n : ℕ) (ht : 2 ≤ cutoff n) (hu : rU (cutoff n) ≤ 1 / 2)
    (hl : rL (cutoff n) ≤ 1 / 2) :
    1 ≤ coefficient n / (term n (cutoff n) + term n (cutoff n + 1)) ∧
      coefficient n / (term n (cutoff n) + term n (cutoff n + 1)) ≤
        1 + 2 * (rL (cutoff n) + rU (cutoff n)) := by
  set t := cutoff n with htdef
  have hP : t * 2 ^ t ≤ n :=
    Nat.findGreatest_spec (P := fun k => k * 2 ^ k ≤ n) (m := 0) (Nat.zero_le n) (by simp)
  have h2t : 2 ≤ 2 ^ t := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ t := Nat.pow_le_pow_right (by norm_num) (by omega)
  have htn : t + 1 ≤ n := by nlinarith
  have hnot : ¬ ((t + 1) * 2 ^ (t + 1) ≤ n) :=
    Nat.findGreatest_is_greatest (P := fun k => k * 2 ^ k ≤ n) (Nat.lt_succ_self t) htn
  have hnR : (n : ℝ) < (t + 1) * 2 ^ (t + 1) := by
    have : n < (t + 1) * 2 ^ (t + 1) := by omega
    exact_mod_cast this
  have hU := upper_sum n t htn hnR hu
  have hL := lower_sum n t ht hP hl
  have hsplit : coefficient n = ∑ k ∈ Finset.Ico 1 t, term n k +
      (term n t + term n (t + 1)) + ∑ k ∈ Finset.Ico (t + 2) (n + 1), term n k := by
    rw [coef_eq, ← Finset.sum_Ico_consecutive _ (show 1 ≤ t by omega) (show t ≤ n + 1 by omega),
      ← Finset.sum_Ico_consecutive _ (show t ≤ t + 2 by omega) (show t + 2 ≤ n + 1 by omega)]
    rw [Finset.sum_Ico_succ_top (show t ≤ t + 1 by omega), Finset.sum_Ico_succ_top le_rfl,
      Finset.Ico_self, Finset.sum_empty]
    ring
  have hA0 : 0 ≤ ∑ k ∈ Finset.Ico 1 t, term n k := Finset.sum_nonneg fun k _ => term_nonneg n k
  have hB0 : 0 ≤ ∑ k ∈ Finset.Ico (t + 2) (n + 1), term n k :=
    Finset.sum_nonneg fun k _ => term_nonneg n k
  have hTt : 0 < term n t := term_pos n t (by omega) (by omega)
  have hTt1 : 0 ≤ term n (t + 1) := term_nonneg n (t + 1)
  have hD : 0 < term n t + term n (t + 1) := by linarith
  have hrU := rU_nonneg t
  have hrL := rL_nonneg t
  constructor
  · rw [le_div_iff₀ hD, hsplit]; linarith
  · rw [div_le_iff₀ hD, hsplit]
    nlinarith

theorem cutoff_tendsto : Tendsto cutoff atTop atTop := by
  rw [tendsto_atTop]
  intro b
  rw [eventually_atTop]
  refine ⟨b * 2 ^ b, fun n hn => ?_⟩
  exact Nat.le_findGreatest (le_trans (Nat.le_mul_of_pos_right b (by positivity)) hn) hn

theorem rU_tendsto : Tendsto rU atTop (nhds 0) := by
  have heq : ∀ t : ℕ, rU t = (Real.exp (3 / 2) / 2) * (Real.exp (1 / 2) * (1 / 2)) ^ t := by
    intro t
    unfold rU
    rw [show (2⁻¹ : ℝ) ^ (t + 2) = (1 / 2) ^ t * (1 / 4) by
      rw [pow_add, ← one_div]; norm_num]
    rw [show ((t : ℝ) + 1) / 2 + 1 = 3 / 2 + t * (1 / 2) by ring, Real.exp_add,
      Real.exp_nat_mul, mul_pow]
    ring
  have h1 : Real.exp (1 / 2) * Real.exp (1 / 2) = Real.exp 1 := by
    rw [← Real.exp_add]; norm_num
  have h2 := Real.exp_one_lt_d9
  have h3 := Real.exp_pos (1 / 2)
  have hr : Real.exp (1 / 2) * (1 / 2) < 1 := by nlinarith
  have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hr).const_mul
    (Real.exp (3 / 2) / 2)
  simp only [mul_zero] at this
  have hf : rU = fun t : ℕ => (Real.exp (3 / 2) / 2) * (Real.exp (1 / 2) * (1 / 2)) ^ t :=
    funext heq
  rw [hf]
  exact this

theorem rL_tendsto : Tendsto rL atTop (nhds 0) := by
  have h2 := Real.exp_one_gt_d9
  have hr : 2 / Real.exp 1 < 1 := by
    rw [div_lt_one (Real.exp_pos 1)]; linarith
  have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hr).const_mul
    (2 * Real.exp 1)
  simp only [mul_zero] at this
  exact this

end OMA.W282E

open Filter in
theorem OMA.solution : type_of% @OMA.S_mo_415141.main := by
  have hc := OMA.W282E.cutoff_tendsto
  have hδ : Tendsto (fun n => 1 + 2 * (OMA.W282E.rL (OMA.S_mo_415141.cutoff n) +
      OMA.W282E.rU (OMA.S_mo_415141.cutoff n))) atTop (nhds 1) := by
    have := ((OMA.W282E.rL_tendsto.comp hc).add (OMA.W282E.rU_tendsto.comp hc)).const_mul 2
    have := this.const_add 1
    simpa using this
  have hgood : ∀ᶠ t in atTop, 2 ≤ t ∧ OMA.W282E.rU t ≤ 1 / 2 ∧ OMA.W282E.rL t ≤ 1 / 2 :=
    (eventually_ge_atTop 2).and
      ((OMA.W282E.rU_tendsto.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).and
        (OMA.W282E.rL_tendsto.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))))
  have hev := hc.eventually hgood
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hδ
  · filter_upwards [hev] with n hn
    exact (OMA.W282E.bounds n hn.1 hn.2.1 hn.2.2).1
  · filter_upwards [hev] with n hn
    exact (OMA.W282E.bounds n hn.1 hn.2.1 hn.2.2).2
