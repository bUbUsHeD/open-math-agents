import OMAReductions.R_OeisA34693_exists_k_stronger_R3
import Mathlib

/-!
An explicit bound for the proper prime powers congruent to one.
The proof uses only kernel-checked arithmetic and Mathlib theorems.
SPDX-License-Identifier: Apache-2.0
-/


namespace RootCount

lemma root_pos {n p : ℕ} (hp : p ^ 2 % n = 1) : 0 < p := by
  by_contra h
  have hzero : p = 0 := by omega
  simp [hzero] at hp

lemma complement_dvd {n p : ℕ} (hn : 0 < n) (hp : p ^ 2 % n = 1) :
    n / Nat.gcd (p - 1) n ∣ p + 1 := by
  have hpos := root_pos hp
  have hdiv : n ∣ (p - 1) * (p + 1) := by
    refine ⟨p ^ 2 / n, ?_⟩
    have h := Nat.mod_add_div (p ^ 2) n
    rw [hp] at h
    have hsub : p - 1 + 1 = p := by omega
    nlinarith
  have hmod : (p - 1) * (p + 1) ≡ (p - 1) * 0 [MOD n] := by
    simpa using (Nat.modEq_zero_iff_dvd.mpr hdiv)
  have hc := hmod.cancel_left_div_gcd hn
  simpa only [Nat.gcd_comm] using (Nat.modEq_zero_iff_dvd.mp hc)

lemma same_gcd_difference {n p q : ℕ} (hn : 0 < n)
    (hp : p ^ 2 % n = 1) (hq : q ^ 2 % n = 1)
    (hg : Nat.gcd (p - 1) n = Nat.gcd (q - 1) n) :
    n ∣ 2 * (p - q) := by
  let d := Nat.gcd (p - 1) n
  let e := n / d
  have hdp : d ∣ p - 1 := Nat.gcd_dvd_left _ _
  have hdq : d ∣ q - 1 := by simpa only [d, hg] using Nat.gcd_dvd_left (q - 1) n
  have hdn : d ∣ n := Nat.gcd_dvd_right _ _
  have hep : e ∣ p + 1 := complement_dvd hn hp
  have heq : e ∣ q + 1 := by simpa only [e, d, hg] using complement_dvd hn hq
  have hdd : d ∣ p - q := by
    have := Nat.dvd_sub hdp hdq
    have hpp := root_pos hp
    have hqq := root_pos hq
    have heqsub : p - 1 - (q - 1) = p - q := by omega
    simpa only [heqsub] using this
  have hed : e ∣ p - q := by
    simpa only [Nat.add_sub_add_right] using Nat.dvd_sub hep heq
  have hg2 : Nat.gcd d e ∣ 2 := by
    have h1 := (Nat.gcd_dvd_left d e).trans hdp
    have h2 := (Nat.gcd_dvd_right d e).trans hep
    have h := Nat.dvd_sub h2 h1
    have hpp := root_pos hp
    have heqsub : p + 1 - (p - 1) = 2 := by omega
    simpa only [heqsub] using h
  have hld : Nat.lcm d e ∣ p - q := Nat.lcm_dvd hdd hed
  have hde : d * e = n := Nat.mul_div_cancel' hdn
  have hbig : d * e ∣ Nat.gcd d e * (p - q) := by
    rw [← Nat.gcd_mul_lcm]
    exact Nat.mul_dvd_mul_left _ hld
  have : d * e ∣ 2 * (p - q) := hbig.trans (Nat.mul_dvd_mul hg2 (dvd_refl (p - q)))
  simpa only [hde] using this

lemma root_eq_of_label {n p q : ℕ} (hn : 0 < n) (hpn : p < n) (hqn : q < n)
    (hp : p ^ 2 % n = 1) (hq : q ^ 2 % n = 1)
    (hg : Nat.gcd (p - 1) n = Nat.gcd (q - 1) n)
    (hb : (if 2 * p < n then 0 else 1 : ℕ) = if 2 * q < n then 0 else 1)
    (hqp : q ≤ p) : p = q := by
  have hd := same_gcd_difference hn hp hq hg
  have hsmall : 2 * (p - q) < n := by
    by_cases hhalf : 2 * p < n
    · omega
    · have hhalfq : ¬ 2 * q < n := by
        intro hbad
        simp [hhalf, hbad] at hb
      omega
  have hz := Nat.eq_zero_of_dvd_of_lt hd hsmall
  omega

lemma roots_card_le_twice_divisors (n : ℕ) (hn : 0 < n) :
    ((Finset.range n).filter (fun p => p ^ 2 % n = 1)).card ≤ 2 * n.divisors.card := by
  let S := (Finset.range n).filter (fun p => p ^ 2 % n = 1)
  let f : ℕ → ℕ × ℕ := fun p => (Nat.gcd (p - 1) n, if 2 * p < n then 0 else 1)
  have hcard : S.card ≤ (n.divisors ×ˢ ({0, 1} : Finset ℕ)).card := by
    apply Finset.card_le_card_of_injOn f
    · intro p hp
      change p ∈ S at hp
      simp only [S, Finset.mem_filter, Finset.mem_range] at hp
      apply Finset.mem_product.mpr
      constructor
      · exact Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _, by omega⟩
      · simp only [f]
        split_ifs <;> simp
    · intro p hp q hq heq
      change p ∈ S at hp
      change q ∈ S at hq
      simp only [S, Finset.mem_filter, Finset.mem_range] at hp hq
      have hg : Nat.gcd (p - 1) n = Nat.gcd (q - 1) n := congrArg Prod.fst heq
      have hb : (if 2 * p < n then 0 else 1 : ℕ) = if 2 * q < n then 0 else 1 :=
        congrArg Prod.snd heq
      rcases le_total q p with hqp | hpq
      · exact root_eq_of_label hn hp.1 hq.1 hp.2 hq.2 hg hb hqp
      · exact (root_eq_of_label hn hq.1 hp.1 hq.2 hp.2 hg.symm hb.symm hpq).symm
  simpa only [Finset.card_product, Finset.card_pair (by decide : (0 : ℕ) ≠ 1),
    Nat.mul_comm] using hcard

lemma divisors_card_le_twice_sqrt (n : ℕ) (hn : 0 < n) :
    n.divisors.card ≤ 2 * Nat.sqrt n := by
  let A := n.divisors.filter (fun d => d ≤ Nat.sqrt n)
  let B := n.divisors.filter (fun d => ¬ d ≤ Nat.sqrt n)
  have hA : A.card ≤ Nat.sqrt n := by
    calc
      A.card ≤ (Finset.Icc 1 (Nat.sqrt n)).card := by
        apply Finset.card_le_card
        intro d hd
        simp only [A, Finset.mem_filter] at hd
        apply Finset.mem_Icc.mpr
        refine ⟨?_, hd.2⟩
        have hdn := (Nat.mem_divisors.mp hd.1).1
        have : d ≠ 0 := by intro h; simp [h] at hdn; omega
        omega
      _ = Nat.sqrt n := by simp
  have hB : B.card ≤ Nat.sqrt n := by
    have hcard : B.card ≤ (Finset.Icc 1 (Nat.sqrt n)).card := by
      apply Finset.card_le_card_of_injOn (fun d => n / d)
      · intro d hd
        change d ∈ B at hd
        simp only [B, Finset.mem_filter] at hd
        have hdn := (Nat.mem_divisors.mp hd.1).1
        have hmul : d * (n / d) = n := Nat.mul_div_cancel' hdn
        apply Finset.mem_Icc.mpr
        constructor
        · change 1 ≤ n / d
          apply Nat.pos_of_ne_zero
          intro hzero
          rw [hzero, Nat.mul_zero] at hmul
          omega
        · apply Nat.le_sqrt.mpr
          have hle : n / d ≤ d := by
            by_contra h
            have hlarge : Nat.sqrt n + 1 ≤ d := by omega
            have hlarge' : Nat.sqrt n + 1 ≤ n / d := by omega
            have := Nat.mul_le_mul hlarge hlarge'
            have hbound := Nat.lt_succ_sqrt n
            nlinarith
          nlinarith
      · intro d hd e he heq
        change d ∈ B at hd
        change e ∈ B at he
        simp only [B, Finset.mem_filter] at hd he
        have hdn := (Nat.mem_divisors.mp hd.1).1
        have hen := (Nat.mem_divisors.mp he.1).1
        have := congrArg (fun q => n / q) heq
        simpa only [Nat.div_div_self hdn (by omega : n ≠ 0),
          Nat.div_div_self hen (by omega : n ≠ 0)] using this
    simpa using hcard
  have hsplit : A.card + B.card = n.divisors.card :=
    Finset.card_filter_add_card_filter_not _
  omega

lemma roots_card_le_four_sqrt (n : ℕ) (hn : 0 < n) :
    ((Finset.range n).filter (fun p => p ^ 2 % n = 1)).card ≤ 4 * Nat.sqrt n := by
  have h1 := roots_card_le_twice_divisors n hn
  have h2 := divisors_card_le_twice_sqrt n hn
  omega

end RootCount

open Finset ArithmeticFunction

namespace OMA34693

theorem higher_power_remainder (x : ℝ) (hx : 1 ≤ x) :
    Chebyshev.psi x - Chebyshev.theta x - Chebyshev.theta (Real.sqrt x) ≤
      5 * Chebyshev.psi (x ^ (1 / 3 : ℝ)) := by
  have h1 := Chebyshev.psi_sub_theta_le_psi_add_psi_add_psi x
  have h2 := Chebyshev.psi_sub_theta_le_psi_add_psi_add_psi
    (x ^ (1 / 2 : ℝ))
  rw [Real.sqrt_eq_rpow]
  have hmon (a : ℝ) (ha : a ≤ 1 / 3) :
      Chebyshev.psi (x ^ a) ≤ Chebyshev.psi (x ^ (1 / 3 : ℝ)) :=
    Chebyshev.psi_mono (Real.rpow_le_rpow_of_exponent_le hx ha)
  have h4 := hmon (1 / 4) (by norm_num)
  have h6 := hmon (1 / 6) (by norm_num)
  have h10 := hmon (1 / 10) (by norm_num)
  have h5 := hmon (1 / 5) (by norm_num)
  have hx0 : 0 ≤ x := by linarith
  norm_num only [one_div] at h1 h2 ⊢
  rw [← Real.rpow_mul hx0, ← Real.rpow_mul hx0, ← Real.rpow_mul hx0] at h2
  norm_num at h2
  norm_num only [one_div] at h4 h6 h10 h5
  linarith

theorem restricted_sum_bound (n X : ℕ) (hn : 1 < n) (hX : X < n ^ 2)
    (hcard : ((range n).filter (fun q => q ^ 2 % n = 1)).card ≤ 4 * Nat.sqrt n) :
    (∑ p ∈ ((range (X + 1)).filter (fun p => p % n = 1)).filter
      (fun p => ¬ p.Prime), vonMangoldt p) ≤
      4 * Real.sqrt n * Real.log n +
        (Chebyshev.psi X - Chebyshev.theta X - Chebyshev.theta (Real.sqrt X)) := by
  classical
  let R := (range n).filter (fun q => q ^ 2 % n = 1)
  let A := (Ioc 0 X).filter (fun p => ¬ p.Prime)
  let P := (Ioc 0 ⌊Real.sqrt X⌋₊).filter Nat.Prime
  let T := P.image (fun p => p ^ 2)
  let S := ((range (X + 1)).filter (fun p => p % n = 1)).filter
    (fun p => ¬ p.Prime)
  have hT : T ⊆ A := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hp
    obtain ⟨hqB, hqprime⟩ := mem_filter.mp hq
    obtain ⟨hqpos, hqle⟩ := mem_Ioc.mp hqB
    have hqreal : (q : ℝ) ≤ Real.sqrt X :=
      (Nat.le_floor_iff (Real.sqrt_nonneg _)).mp hqle
    have hqpow : q ^ 2 ≤ X := by
      have h := pow_le_pow_left₀ (by positivity : 0 ≤ (q : ℝ)) hqreal 2
      rw [Real.sq_sqrt (Nat.cast_nonneg X)] at h
      exact_mod_cast h
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨pow_pos hqpos 2, hqpow⟩,
      Nat.Prime.not_prime_pow (by decide)⟩
  have hsumT : ∑ p ∈ T, vonMangoldt p = Chebyshev.theta (Real.sqrt X) := by
    dsimp [T]
    rw [sum_image]
    · change (∑ p ∈ P, vonMangoldt (p ^ 2)) = _
      rw [Chebyshev.theta]
      apply sum_congr rfl
      intro p hp
      rw [vonMangoldt_apply_pow (by decide), vonMangoldt_apply_prime (mem_filter.mp hp).2]
    · intro a _ b _ h
      nlinarith
  have hsumA : ∑ p ∈ A, vonMangoldt p = Chebyshev.psi X - Chebyshev.theta X := by
    simpa [A] using (Chebyshev.psi_sub_theta_eq_sum_not_prime (X : ℝ)).symm
  have hsumAT : ∑ p ∈ A \ T, vonMangoldt p =
      Chebyshev.psi X - Chebyshev.theta X - Chebyshev.theta (Real.sqrt X) := by
    have h := sum_sdiff hT (f := fun p => vonMangoldt p)
    rw [hsumA, hsumT] at h
    linarith
  have hS : S ⊆ R.image (fun q => q ^ 2) ∪ (A \ T) := by
    intro p hp
    obtain ⟨hp1, hprime⟩ := mem_filter.mp hp
    obtain ⟨hpX, hpmod⟩ := mem_filter.mp hp1
    have hpA : p ∈ A := by
      apply mem_filter.mpr
      refine ⟨mem_Ioc.mpr ⟨?_, ?_⟩, hprime⟩
      · by_contra! hz
        have hpzero : p = 0 := by omega
        simp [hpzero] at hpmod
      · have := mem_range.mp hpX
        omega
    by_cases hpT : p ∈ T
    · obtain ⟨q, hq, rfl⟩ := mem_image.mp hpT
      apply mem_union_left
      apply mem_image.mpr
      refine ⟨q, mem_filter.mpr ⟨mem_range.mpr ?_, hpmod⟩, rfl⟩
      have hle := (mem_Ioc.mp (mem_filter.mp hpA).1).2
      nlinarith
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hpA, hpT⟩)
  have hRsum : ∑ p ∈ R.image (fun q => q ^ 2), vonMangoldt p ≤
      4 * Real.sqrt n * Real.log n := by
    rw [sum_image]
    · calc
        _ ≤ ∑ q ∈ R, Real.log n := by
          apply sum_le_sum
          intro q hq
          rw [vonMangoldt_apply_pow (by decide)]
          apply vonMangoldt_le_log.trans
          have hqn := mem_range.mp (mem_filter.mp hq).1
          have hqpos : 0 < q := by
            by_contra! h
            have hqzero : q = 0 := by omega
            have := (mem_filter.mp hq).2
            simp [hqzero] at this
          exact Real.log_le_log (by exact_mod_cast hqpos) (by exact_mod_cast hqn.le)
        _ = (R.card : ℝ) * Real.log n := by simp
        _ ≤ (4 * Nat.sqrt n : ℕ) * Real.log n := by
          gcongr
        _ ≤ 4 * Real.sqrt n * Real.log n := by
          have hs : (Nat.sqrt n : ℝ) ≤ Real.sqrt n := by
            apply (Real.le_sqrt (by positivity) (by positivity)).mpr
            exact_mod_cast Nat.sqrt_le' n
          push_cast
          gcongr
    · intro a _ b _ h
      nlinarith
  change (∑ p ∈ S, vonMangoldt p) ≤ _
  calc
    _ ≤ ∑ p ∈ R.image (fun q => q ^ 2) ∪ (A \ T), vonMangoldt p :=
      sum_le_sum_of_subset_of_nonneg hS (fun _ _ _ => vonMangoldt_nonneg)
    _ ≤ (∑ p ∈ R.image (fun q => q ^ 2), vonMangoldt p) +
        ∑ p ∈ A \ T, vonMangoldt p := by
      have h := sum_union_inter (s₁ := R.image (fun q => q ^ 2))
        (s₂ := A \ T) (f := fun p => vonMangoldt p)
      have hpos : 0 ≤ ∑ p ∈ R.image (fun q => q ^ 2) ∩ (A \ T), vonMangoldt p :=
        sum_nonneg (fun _ _ => vonMangoldt_nonneg)
      linarith
    _ ≤ _ := by rw [hsumAT]; linarith

end OMA34693

namespace Cutoff

lemma root_fourth_le_cube (n : ℕ) :
    Nat.nthRoot 4 (n ^ 3 - 1) ^ 4 ≤ n ^ 3 := by
  have h := Nat.pow_nthRoot_le (n := 4) (a := n ^ 3 - 1) (Or.inl (by decide : (4 : ℕ) ≠ 0))
  exact h.trans (Nat.sub_le _ _)

lemma cutoff_lt_square (n : ℕ) (hn : 6 ≤ n) :
    n * (Nat.nthRoot 4 (n ^ 3 - 1) + 1) + 1 < n ^ 2 := by
  let r := Nat.nthRoot 4 (n ^ 3 - 1)
  have hrpow : r ^ 4 ≤ n ^ 3 := root_fourth_le_cube n
  let t := n - 6
  have htn : t + 6 = n := by dsimp [t]; omega
  have htm : t + 4 = n - 2 := by dsimp [t]; omega
  have hpoly : n ^ 3 < (n - 2) ^ 4 := by
    calc
      n ^ 3 = (t + 6) ^ 3 := by rw [htn]
      _ < (t + 4) ^ 4 := by
        nlinarith [Nat.zero_le (t ^ 4), Nat.zero_le (t ^ 3), Nat.zero_le (t ^ 2)]
      _ = (n - 2) ^ 4 := by rw [htm]
  have hrlt : r < n - 2 := by
    by_contra! h
    have hle : (n - 2) ^ 4 ≤ r ^ 4 := by gcongr
    omega
  have hrle : r + 1 ≤ n - 2 := by omega
  have hmul := Nat.mul_le_mul_left n hrle
  have hsub : n - 2 + 2 = n := by omega
  dsimp [r] at hmul
  nlinarith

lemma rpow_three_quarters_fourth (n : ℕ) :
    ((n : ℝ) ^ (3 / 4 : ℝ)) ^ (4 : ℕ) = (n : ℝ) ^ (3 : ℕ) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]
  norm_num

lemma root_le_rpow (n : ℕ) :
    (Nat.nthRoot 4 (n ^ 3 - 1) : ℝ) ≤ (n : ℝ) ^ (3 / 4 : ℝ) := by
  apply (pow_le_pow_iff_left₀ (by positivity)
    (Real.rpow_nonneg (Nat.cast_nonneg n) _) (by decide : (4 : ℕ) ≠ 0)).mp
  rw [rpow_three_quarters_fourth]
  exact_mod_cast root_fourth_le_cube n

lemma cutoff_le_twice_rpow (n : ℕ) (hn : 4 ≤ n) :
    (n * (Nat.nthRoot 4 (n ^ 3 - 1) + 1) + 1 : ℕ) ≤
      (2 : ℝ) * (n : ℝ) ^ (7 / 4 : ℝ) := by
  have hnreal : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := by linarith
  have hroot := root_le_rpow n
  have hlarge : (2 : ℝ) ≤ (n : ℝ) ^ (3 / 4 : ℝ) := by
    apply (pow_le_pow_iff_left₀ (by norm_num : (0 : ℝ) ≤ 2)
      (Real.rpow_nonneg (Nat.cast_nonneg n) _) (by decide : (4 : ℕ) ≠ 0)).mp
    rw [rpow_three_quarters_fourth]
    have h4 : (4 : ℝ) ^ (3 : ℕ) ≤ (n : ℝ) ^ (3 : ℕ) := by gcongr
    norm_num at h4 ⊢
    linarith
  have hmul : (n : ℝ) * (n : ℝ) ^ (3 / 4 : ℝ) = (n : ℝ) ^ (7 / 4 : ℝ) := by
    have h := Real.rpow_add hnpos 1 (3 / 4 : ℝ)
    norm_num at h
    exact h.symm
  push_cast
  rw [← hmul]
  nlinarith [mul_nonneg (Nat.cast_nonneg n) (sub_nonneg.mpr hroot),
    mul_nonneg (Nat.cast_nonneg n) (sub_nonneg.mpr hlarge)]

lemma cutoff_cuberoot_bound (n : ℕ) (hn : 4 ≤ n) :
    ((n * (Nat.nthRoot 4 (n ^ 3 - 1) + 1) + 1 : ℕ) : ℝ) ^ (1 / 3 : ℝ) ≤
      (13 / 10 : ℝ) * (n : ℝ) ^ (7 / 12 : ℝ) := by
  let X := n * (Nat.nthRoot 4 (n ^ 3 - 1) + 1) + 1
  have hX : (X : ℝ) ≤ 2 * (n : ℝ) ^ (7 / 4 : ℝ) := cutoff_le_twice_rpow n hn
  have hXpow : ((X : ℝ) ^ (1 / 3 : ℝ)) ^ (3 : ℕ) = X := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg X)]
    norm_num
  have hNpow : ((n : ℝ) ^ (7 / 12 : ℝ)) ^ (3 : ℕ) = (n : ℝ) ^ (7 / 4 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]
    norm_num
  apply (pow_le_pow_iff_left₀ (by positivity)
    (by positivity : 0 ≤ (13 / 10 : ℝ) * (n : ℝ) ^ (7 / 12 : ℝ))
    (by decide : (3 : ℕ) ≠ 0)).mp
  change ((X : ℝ) ^ (1 / 3 : ℝ)) ^ 3 ≤ _
  rw [hXpow, mul_pow, hNpow]
  nlinarith [Real.rpow_nonneg (Nat.cast_nonneg n) (7 / 4 : ℝ)]

lemma cutoff_bounds (n : ℕ) (hn : 10 ^ 9 < n) :
    let X := n * (Nat.nthRoot 4 (n ^ 3 - 1) + 1) + 1
    X < n ^ 2 ∧ (X : ℝ) ^ (1 / 3 : ℝ) ≤
      (13 / 10 : ℝ) * (n : ℝ) ^ (7 / 12 : ℝ) := by
  exact ⟨cutoff_lt_square n (by omega), cutoff_cuberoot_bound n (by omega)⟩

end Cutoff

namespace Numeric

lemma log_le_mul_from_anchor (a t c : ℝ) (ha : Real.exp 1 ≤ a)
    (hat : a ≤ t) (hlog : Real.log a ≤ c * a) : Real.log t ≤ c * t := by
  have hapos : 0 < a := (Real.exp_pos 1).trans_le ha
  have htpos : 0 < t := hapos.trans_le hat
  have hanti := Real.log_div_self_antitoneOn ha (ha.trans hat) hat
  have hca : Real.log a / a ≤ c := (div_le_iff₀ hapos).mpr hlog
  exact (div_le_iff₀ htpos).mp (hanti.trans hca)

lemma log_le_three_twentyfive_rpow (x : ℝ) (hx : 10 ^ 9 ≤ x) :
    Real.log x ≤ (3 / 25 : ℝ) * x ^ (1 / 4 : ℝ) := by
  have hxpos : 0 < x := by norm_num at hx; linarith
  have htpos : 0 < x ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hxpos _
  have hpow : (x ^ (1 / 4 : ℝ)) ^ (4 : ℕ) = x := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hxpos.le]
    norm_num
  have ht : (176 : ℝ) ≤ x ^ (1 / 4 : ℝ) := by
    apply (pow_le_pow_iff_left₀ (by norm_num : (0 : ℝ) ≤ 176) htpos.le
      (by decide : (4 : ℕ) ≠ 0)).mp
    rw [hpow]
    norm_num at hx ⊢
    linarith
  have hlog192 : Real.log (192 : ℝ) = 6 * Real.log 2 + Real.log 3 := by
    rw [show (192 : ℝ) = 2 ^ (6 : ℕ) * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow]
    norm_num
  have hlog176 : Real.log (176 : ℝ) ≤ (3 / 100 : ℝ) * 176 := by
    have hm : Real.log (176 : ℝ) ≤ Real.log (192 : ℝ) :=
      Real.log_le_log (by norm_num) (by norm_num)
    rw [hlog192] at hm
    linarith [Real.log_two_lt_d9, Real.log_three_lt_d9]
  have hlogt := log_le_mul_from_anchor 176 (x ^ (1 / 4 : ℝ)) (3 / 100)
    (by linarith [Real.exp_one_lt_three]) ht hlog176
  rw [Real.log_rpow hxpos] at hlogt
  linarith

lemma psi_le_three_halves (y : ℝ) (hy : 65536 ≤ y) :
    Chebyshev.psi y ≤ (3 / 2 : ℝ) * y := by
  have hypos : 0 < y := by linarith
  have hspos : 0 < Real.sqrt y := Real.sqrt_pos.mpr hypos
  have hs2 : (Real.sqrt y) ^ (2 : ℕ) = y := Real.sq_sqrt hypos.le
  have hs : (256 : ℝ) ≤ Real.sqrt y := by
    apply (pow_le_pow_iff_left₀ (by norm_num : (0 : ℝ) ≤ 256) hspos.le
      (by decide : (2 : ℕ) ≠ 0)).mp
    rw [hs2]
    norm_num
    exact hy
  have hlog256 : Real.log (256 : ℝ) ≤ (1 / 40 : ℝ) * 256 := by
    rw [show (256 : ℝ) = 2 ^ (8 : ℕ) by norm_num, Real.log_pow]
    norm_num
    linarith [Real.log_two_lt_d9]
  have hlogs := log_le_mul_from_anchor 256 (Real.sqrt y) (1 / 40)
    (by linarith [Real.exp_one_lt_three]) hs hlog256
  have hlogeq : Real.log y = 2 * Real.log (Real.sqrt y) := by
    conv_lhs => rw [← hs2, Real.log_pow]
    norm_num
  have hlogy : Real.log y ≤ Real.sqrt y / 20 := by linarith
  have hlog4 : Real.log (4 : ℝ) ≤ 7 / 5 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
    norm_num
    linarith [Real.log_two_lt_d9]
  have hpsi := Chebyshev.psi_le (by linarith : 1 ≤ y)
  have hprod := mul_le_mul_of_nonneg_left hlogy (show 0 ≤ 2 * Real.sqrt y by positivity)
  have hprod4 := mul_le_mul_of_nonneg_right hlog4 hypos.le
  nlinarith

lemma higher_powers_bound_argument (x : ℝ) (hx : 10 ^ 9 ≤ x) :
    (65536 : ℝ) ≤ (13 / 10 : ℝ) * x ^ (7 / 12 : ℝ) := by
  have hxpos : 0 < x := by norm_num at hx; linarith
  have htpos : 0 < x ^ (1 / 12 : ℝ) := Real.rpow_pos_of_pos hxpos _
  have ht12 : (x ^ (1 / 12 : ℝ)) ^ (12 : ℕ) = x := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hxpos.le]
    norm_num
  have ht : (5 : ℝ) ≤ x ^ (1 / 12 : ℝ) := by
    apply (pow_le_pow_iff_left₀ (by norm_num : (0 : ℝ) ≤ 5) htpos.le
      (by decide : (12 : ℕ) ≠ 0)).mp
    rw [ht12]
    norm_num at hx ⊢
    linarith
  have ht7 : (x ^ (1 / 12 : ℝ)) ^ (7 : ℕ) = x ^ (7 / 12 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hxpos.le]
    norm_num
  have hpow : (5 : ℝ) ^ (7 : ℕ) ≤ (x ^ (1 / 12 : ℝ)) ^ (7 : ℕ) := by gcongr
  rw [ht7] at hpow
  norm_num at hpow
  linarith

lemma rpow_seven_twelfths_le (x : ℝ) (hx : 10 ^ 9 ≤ x) :
    (31 : ℝ) * x ^ (7 / 12 : ℝ) ≤ x ^ (3 / 4 : ℝ) := by
  have hxpos : 0 < x := by norm_num at hx; linarith
  have htpos : 0 < x ^ (1 / 6 : ℝ) := Real.rpow_pos_of_pos hxpos _
  have ht6 : (x ^ (1 / 6 : ℝ)) ^ (6 : ℕ) = x := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hxpos.le]
    norm_num
  have ht : (31 : ℝ) ≤ x ^ (1 / 6 : ℝ) := by
    apply (pow_le_pow_iff_left₀ (by norm_num : (0 : ℝ) ≤ 31) htpos.le
      (by decide : (6 : ℕ) ≠ 0)).mp
    rw [ht6]
    norm_num at hx ⊢
    linarith
  have hprod := mul_le_mul_of_nonneg_left ht (Real.rpow_nonneg hxpos.le (7 / 12 : ℝ))
  have hmul : x ^ (7 / 12 : ℝ) * x ^ (1 / 6 : ℝ) = x ^ (3 / 4 : ℝ) := by
    rw [← Real.rpow_add hxpos]
    norm_num
  rw [hmul] at hprod
  nlinarith

lemma final_bound (x : ℝ) (hx : 10 ^ 9 ≤ x) :
    4 * Real.sqrt x * Real.log x +
      5 * Chebyshev.psi ((13 / 10 : ℝ) * x ^ (7 / 12 : ℝ)) <
        (4 / 5 : ℝ) * x ^ (3 / 4 : ℝ) := by
  have hxpos : 0 < x := by norm_num at hx; linarith
  have hlog := log_le_three_twentyfive_rpow x hx
  have hpsi := psi_le_three_halves ((13 / 10 : ℝ) * x ^ (7 / 12 : ℝ))
    (higher_powers_bound_argument x hx)
  have hpow := rpow_seven_twelfths_le x hx
  have hprod := mul_le_mul_of_nonneg_left hlog (show 0 ≤ 4 * Real.sqrt x by positivity)
  have hmul : Real.sqrt x * x ^ (1 / 4 : ℝ) = x ^ (3 / 4 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hxpos]
    norm_num
  have hsq : 4 * Real.sqrt x * Real.log x ≤ (12 / 25 : ℝ) * x ^ (3 / 4 : ℝ) := by
    nlinarith
  have hp : 0 < x ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos hxpos _
  nlinarith

end Numeric

theorem OMA.solution : OMA.R_OeisA34693_exists_k_stronger_R3.H3 := by
  intro n hn
  let X := n * (Nat.nthRoot 4 (n ^ 3 - 1) + 1) + 1
  have hn1 : 1 < n := by omega
  have hcut : X < n ^ 2 ∧ (X : ℝ) ^ (1 / 3 : ℝ) ≤
      (13 / 10 : ℝ) * (n : ℝ) ^ (7 / 12 : ℝ) := Cutoff.cutoff_bounds n hn
  have hcard := RootCount.roots_card_le_four_sqrt n (by omega)
  have hsplit := OMA34693.restricted_sum_bound n X hn1 hcut.1 hcard
  have hXone : (1 : ℝ) ≤ X := by
    exact_mod_cast (show 1 ≤ X by dsimp [X]; omega)
  have hhigh := OMA34693.higher_power_remainder (X : ℝ) hXone
  have hmono := Chebyshev.psi_mono hcut.2
  have hnreal : (10 : ℝ) ^ (9 : ℕ) ≤ n := by exact_mod_cast (Nat.le_of_lt hn)
  have hnumeric := Numeric.final_bound (n : ℝ) hnreal
  change (∑ p ∈ ((Finset.range (X + 1)).filter (fun p => p % n = 1)).filter
    (fun p => ¬ p.Prime), ArithmeticFunction.vonMangoldt p) <
      (4 / 5 : ℝ) * (n : ℝ) ^ (3 / 4 : ℝ)
  linarith
