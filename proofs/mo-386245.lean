import OMAStatements.S_mo_386245

/-!
# A positive lower bound for the regularized zeta residue

For MathOverflow 386245, https://mathoverflow.net/questions/386245.
Credit: @bUbUsHeD

Group the double series by frequency `k = m*n`. The first frequency has a
positive logarithmic derivative at `1/2`, and the second frequency contributes
an explicitly controlled finite part. Frequencies three through five have
nonnegative real contributions on the real half-line to the right of `1/2`.
The von Mangoldt Dirichlet series and a geometric majorant bound the sum of
the norms at every remaining frequency, uniformly up to the boundary. The
resulting positive lower bound on approach from the right disproves the
proposed complex limit.
-/

noncomputable section

section


open Filter Real
open scoped Topology

namespace ResidueWork

/-- Bound the positive majorant for the logarithmic derivative Dirichlet series
at all frequencies `k ≥ 6`. Splitting off `n=2` keeps the constant small. -/
theorem log_tail_estimate :
    Summable (fun n : ℕ ↦ log (n+2 : ℝ) / (n+2 : ℝ)^3) ∧
    (∑' n : ℕ, log (n+2 : ℝ) / (n+2 : ℝ)^3) ≤ 23 / 80 := by
  let f (n : ℕ) := log (n+3 : ℝ) / (n+3 : ℝ)^3
  have step (n : ℕ) : f n ≤ 1/(2*n+5 : ℝ) - 1/(2*n+7 : ℝ) := by
    have hn : (0 : ℝ) < (n+3 : ℝ)/2 := by positivity
    have hl := log_le_sub_one_of_pos hn
    rw [log_div (by positivity) (by norm_num)] at hl
    have hlog : log (n+3 : ℝ) ≤ (n+3 : ℝ)/2 := by linarith [log_two_lt_d9]
    calc f n ≤ ((n+3 : ℝ)/2)/(n+3 : ℝ)^3 := by
           exact div_le_div_of_nonneg_right hlog (by positivity)
         _ ≤ _ := by
           have h5 : 0 < (2*n+5 : ℝ) := by positivity
           have h7 : 0 < (2*n+7 : ℝ) := by positivity
           have h3 : 0 < (n+3 : ℝ) := by positivity
           field_simp [h5,h7,h3]
           nlinarith
  have hpartial (N : ℕ) : ∑ n ∈ Finset.range N, f n ≤ 1/5 - 1/(2*N+5 : ℝ) := by
    induction N with
    | zero => norm_num
    | succ N ih =>
      rw [Finset.sum_range_succ, Nat.cast_succ]
      have he : 2*((N:ℝ)+1)+5 = 2*N+7 := by ring
      rw [he]
      linarith [step N]
  have hb (N : ℕ) : ∑ n ∈ Finset.range N, f n ≤ 1/5 :=
    (hpartial N).trans (sub_le_self _ (by positivity))
  have hf : Summable f := summable_of_sum_range_le
    (fun n ↦ div_nonneg (log_nonneg (by have := Nat.cast_nonneg (α := ℝ) n; linarith)) (by positivity)) hb
  have hs : Summable (fun n : ℕ ↦ log (n+2 : ℝ) / (n+2 : ℝ)^3) := by
    apply (summable_nat_add_iff 1).mp
    simpa [f, Nat.cast_add, add_assoc, show (1:ℝ)+2=3 by norm_num] using hf
  refine ⟨hs, ?_⟩
  rw [← hs.sum_add_tsum_nat_add 1]
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_add, Nat.cast_add, Nat.cast_one]
  have hsum : (∑' n : ℕ, log ((n : ℝ)+1+2) / ((n:ℝ)+1+2)^3) ≤ 1 / 5 := by
    simpa [f, add_assoc, show (1:ℝ)+2=3 by norm_num] using hf.tsum_le_of_sum_range_le hb
  linarith [log_two_lt_d9]

theorem log_tail_sum : (∑' n : ℕ, log (n+2 : ℝ) / (n+2 : ℝ)^3) ≤ 23 / 80 :=
  log_tail_estimate.2

theorem geometric_column_bound (j : ℕ) :
    (∑' n : ℕ, log (n+2 : ℝ) / (n+2 : ℝ)^3 * (1/sqrt (n+2 : ℝ))^j) ≤
      (23/80 : ℝ) * (5/7 : ℝ)^j := by
  let a (n : ℕ) := log (n+2 : ℝ) / (n+2 : ℝ)^3
  have ha (n : ℕ) : 0 ≤ a n := div_nonneg (log_nonneg (by
    have := Nat.cast_nonneg (α := ℝ) n; linarith)) (by positivity)
  have hroot (n : ℕ) : 1/sqrt (n+2 : ℝ) ≤ 5/7 := by
    have hp : 0 < sqrt (n+2 : ℝ) := by positivity
    rw [div_le_iff₀ hp]
    have hs := Real.sq_sqrt (show (0:ℝ) ≤ n+2 by positivity)
    have hn := Nat.cast_nonneg (α := ℝ) n
    nlinarith [sq_nonneg (sqrt (n+2 : ℝ)-7/5)]
  have hle (n : ℕ) : a n * (1/sqrt (n+2 : ℝ))^j ≤ a n * (5/7)^j :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (hroot n) j) (ha n)
  have hmajor : Summable (fun n ↦ a n * (5/7 : ℝ)^j) :=
    log_tail_estimate.1.mul_right _
  have hminor := hmajor.of_nonneg_of_le (fun n ↦ mul_nonneg (ha n) (by positivity)) hle
  calc _ ≤ _ := hminor.tsum_le_tsum hle hmajor
       _ = (∑' n, a n) * (5/7)^j := tsum_mul_right
       _ ≤ _ := mul_le_mul_of_nonneg_right log_tail_sum (by positivity)

theorem majorant_series : HasSum (fun j : ℕ ↦ (23/80 : ℝ) * (5/7 : ℝ)^j) (7/2 * (23/80)) := by
  rw [show (7/2 : ℝ) * (23/80) = (23/80) * (1-(5/7:ℝ))⁻¹ by norm_num]
  exact (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 5/7) (by norm_num)).mul_left _

theorem exp_weight_bounds : 3/5 < exp (-(1/2 : ℝ)) ∧ exp (-(1/2 : ℝ)) < 61/100 := by
  rw [exp_neg]
  have hp := exp_pos (1/2 : ℝ)
  have hsq : exp (1/2 : ℝ) * exp (1/2) = exp 1 := by rw [← exp_add]; norm_num
  constructor
  · rw [lt_inv_comm₀ (by norm_num) hp]
    norm_num
    nlinarith [exp_one_lt_d9]
  · rw [inv_lt_comm₀ hp (by norm_num)]
    norm_num
    nlinarith [exp_one_gt_d9]

/-- Positive numerical margin after the large-frequency majorant. -/
theorem positive_margin {c g d tail : ℝ} (hc : 3/5 < c) (hc' : c < 61/100)
    (hg : 0 < g) (hg' : g < 2/3) (hd : 23/10 < d)
    (ht : -(7/2 * (23/80)) ≤ tail) : 0 < c*d + (c^2/2-c)*g + tail := by
  have hm : -(1/2 : ℝ) ≤ c^2/2-c := by nlinarith [sq_nonneg (c-1)]
  have hprod := mul_le_mul_of_nonneg_right hm hg.le
  have hmain := mul_lt_mul_of_pos_left hd (show 0 < c by linarith)
  linarith

end ResidueWork

end

section


open Filter Complex Asymptotics
open scoped Topology

namespace ResidueWork

noncomputable def L (s : ℂ) := deriv riemannZeta s / riemannZeta s
noncomputable def poleWeight : ℂ := Complex.exp (-1) / 2 - Complex.exp (-(1 / 2 : ℂ))

/-- The two pairs with `mn=2` contribute this finite part, after cancellation
of the simple pole by the logarithmic correction in the source. -/
theorem poleBlock_limit :
    Tendsto (fun s : ℂ ↦ poleWeight * L (2*s) + (poleWeight/2) / (s-1/2))
      (𝓝[≠] (1/2 : ℂ)) (𝓝 (poleWeight * Real.eulerMascheroniConstant)) := by
  have h := (isLittleO_one_iff ℂ).mp log_deriv_riemannZeta_add_inv_sub_sub_isLittleO
  have h₁ : Tendsto (fun z : ℂ ↦ L z + (z-1)⁻¹) (𝓝[≠] 1)
      (𝓝 (Real.eulerMascheroniConstant : ℂ)) := by
    simpa [L] using h.add_const (Real.eulerMascheroniConstant : ℂ)
  have h₂ : Tendsto (fun s : ℂ ↦ 2*s) (𝓝[≠] (1/2 : ℂ)) (𝓝[≠] 1) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have hcont : Continuous (fun s : ℂ ↦ 2*s) := by fun_prop
      simpa using (hcont.continuousAt (x := (1/2 : ℂ))).tendsto.mono_left
        (nhdsWithin_le_nhds : 𝓝[≠] (1/2 : ℂ) ≤ 𝓝 _)
    · filter_upwards [self_mem_nhdsWithin] with s hs
      change 2*s ≠ 1
      change s ≠ 1/2 at hs
      contrapose! hs
      linear_combination hs / 2
  apply ((h₁.comp h₂).const_mul poleWeight).congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  change s ≠ 1/2 at hs
  change poleWeight*(L (2*s) + (2*s-1)⁻¹) = _
  have htw : 2*s-1 ≠ 0 := by
    contrapose! hs
    linear_combination hs/2
  field_simp [htw, sub_ne_zero.mpr hs]

end ResidueWork

end

section


namespace ResidueWork

open ArithmeticFunction

/-- The first two von Mangoldt coefficients vanish, so start at 2. -/
theorem hasSum_neg_logDeriv {z : ℂ} (hz : 1 < z.re) :
    HasSum (fun n : ℕ ↦ (vonMangoldt (n + 2) : ℂ) / ((n : ℂ) + 2) ^ z)
      (-deriv riemannZeta z / riemannZeta z) := by
  have h : HasSum (LSeries.term (fun n : ℕ ↦ (vonMangoldt n : ℂ)) z)
      (-deriv riemannZeta z / riemannZeta z) := by
    rw [← LSeries_vonMangoldt_eq_deriv_riemannZeta_div hz]
    exact (LSeriesSummable_vonMangoldt hz).hasSum
  have ht := (hasSum_nat_add_iff' 2).mpr h
  simpa [LSeries.term, Finset.sum_range_succ, Nat.cast_add] using ht

/-- At real arguments greater than one the negative logarithmic derivative is
the sum of a convergent series of explicitly real, nonnegative terms. -/
theorem neg_logDeriv_real {x : ℝ} (hx : 1 < x) :
    -deriv riemannZeta (x : ℂ) / riemannZeta (x : ℂ) =
      ((∑' n : ℕ, vonMangoldt (n + 2) / ((n : ℝ) + 2) ^ x : ℝ) : ℂ) := by
  rw [Complex.ofReal_tsum]
  refine (hasSum_neg_logDeriv (z := (x : ℂ)) hx).tsum_eq.symm.trans (tsum_congr fun n ↦ ?_)
  rw [Complex.ofReal_div, Complex.ofReal_cpow (by positivity)]
  push_cast
  rfl

theorem summable_log_div_rpow {x : ℝ} (hx : 1 < x) :
    Summable (fun n : ℕ ↦ Real.log ((n : ℝ) + 2) / ((n : ℝ) + 2) ^ x) := by
  have h := LSeriesSummable_logMul_of_lt_re
    (s := (x : ℂ)) (f := 1) (by rw [LSeries.abscissaOfAbsConv_one]; exact_mod_cast hx)
  have hn := (summable_nat_add_iff 2).mpr h.norm
  refine hn.congr fun n ↦ ?_
  rw [LSeries.norm_term_eq, if_neg (show n+2 ≠ 0 by omega)]
  simp only [LSeries.logMul, Pi.one_apply, mul_one, Complex.ofReal_re]
  rw [← Complex.natCast_log, Complex.norm_real, Real.norm_of_nonneg (Real.log_natCast_nonneg _)]
  push_cast
  rfl

/-- A bound for the complex logarithmic derivative on a whole half-plane. -/
theorem norm_logDeriv_le_tsum {z : ℂ} {x : ℝ} (hx : 1 < x) (hxz : x ≤ z.re) :
    ‖deriv riemannZeta z / riemannZeta z‖ ≤
      ∑' n : ℕ, Real.log ((n : ℝ) + 2) / ((n : ℝ) + 2) ^ x := by
  have hz := hasSum_neg_logDeriv (lt_of_lt_of_le hx hxz)
  rw [← norm_neg, ← neg_div, ← hz.tsum_eq]
  refine (norm_tsum_le_tsum_norm hz.summable.norm).trans ?_
  apply hz.summable.norm.tsum_le_tsum _ (summable_log_div_rpow hx)
  intro n
  have hbase : 1 ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hnm : 0 < (n : ℕ) + 2 := by omega
  have hnorm := Complex.norm_natCast_cpow_of_pos hnm z
  simp only [Nat.cast_add, Nat.cast_ofNat] at hnorm
  rw [norm_div, hnorm, Complex.norm_real, Real.norm_of_nonneg vonMangoldt_nonneg]
  apply (div_le_div_of_nonneg_right vonMangoldt_le_log (by positivity)).trans
  push_cast
  exact div_le_div_of_nonneg_left (Real.log_nonneg hbase) (by positivity)
    (Real.rpow_le_rpow_of_exponent_le hbase hxz)

theorem logDeriv_real_nonpos {x : ℝ} (hx : 1 < x) :
    (logDeriv riemannZeta (x : ℂ)).re ≤ 0 := by
  have hr := congrArg Complex.re (neg_logDeriv_real hx)
  rw [neg_div, Complex.neg_re, Complex.ofReal_re] at hr
  have hn : 0 ≤ ∑' n : ℕ, vonMangoldt (n + 2) / ((n : ℝ) + 2) ^ x :=
    tsum_nonneg fun _ ↦ div_nonneg vonMangoldt_nonneg (by positivity)
  change (deriv riemannZeta (x : ℂ) / riemannZeta (x : ℂ)).re ≤ 0
  linarith

theorem log_div_rpow_frequency (a : ℝ) (ha : 0 < a) (j : ℕ) :
    Real.log a / a ^ (((j : ℝ) + 6) / 2) =
      Real.log a / a^3 * (1 / Real.sqrt a)^j := by
  have exp_split : ((j : ℝ) + 6) / 2 = 3 + (1/2 : ℝ)*j := by ring
  rw [exp_split, Real.rpow_add ha, Real.rpow_mul_natCast ha.le,
    ← Real.sqrt_eq_rpow, Real.rpow_ofNat]
  simp only [div_eq_mul_inv, mul_inv_rev, inv_pow, one_mul]
  ring

/-- The higher frequencies admit a geometric bound uniformly on the entire
closed half-plane with real part at least one half. -/
theorem norm_logDeriv_tail (j : ℕ) {s : ℂ} (hs : 1/2 ≤ s.re) :
    ‖logDeriv riemannZeta (((j : ℂ) + 6) * s)‖ ≤
      ∑' n : ℕ, Real.log ((n : ℝ) + 2) / ((n : ℝ) + 2)^3 *
        (1 / Real.sqrt ((n : ℝ) + 2))^j := by
  have h : ((j : ℝ) + 6)/2 ≤ (((j : ℂ) + 6) * s).re := by
    simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.natCast_re,
      Complex.natCast_im, Complex.re_ofNat, Complex.im_ofNat, add_zero, zero_mul, sub_zero]
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ j by positivity) (sub_nonneg.mpr hs)]
  apply (norm_logDeriv_le_tsum (by linarith [Nat.cast_nonneg (α := ℝ) j] : 1 < ((j : ℝ) + 6)/2) h).trans_eq
  exact tsum_congr fun n ↦ log_div_rpow_frequency ((n : ℝ)+2) (by positivity) j

end ResidueWork

end

section
namespace ResidueWork

def weight (n : ℕ) : ℝ := Real.exp (-(n : ℝ) / 2) / n

def b (k : ℕ) : ℝ :=
  ∑ n ∈ k.divisors, (ArithmeticFunction.moebius (k / n) : ℝ) * weight n

private theorem nonneg_weight (n : ℕ) : 0 ≤ weight n := by unfold weight; positivity

private theorem exp_neg_half_bound : Real.exp (-1/2) ≤ 61/100 := by
  have he : Real.exp (1/2)^2 = Real.exp 1 := by rw [sq, ← Real.exp_add]; norm_num
  have h : (100:ℝ)/61 ≤ Real.exp (1/2) := by
    by_contra! hc
    have hs := mul_self_lt_mul_self (Real.exp_pos (1/2)).le hc
    nlinarith [Real.exp_one_gt_d9]
  rw [show (-1:ℝ)/2 = -(1/2) by ring, Real.exp_neg, inv_eq_one_div]
  apply (div_le_iff₀ (Real.exp_pos _)).2
  linarith

private theorem exp_decay (n : ℕ) : Real.exp (-(n:ℝ)/2) ≤ (61/100:ℝ)^n := by
  rw [show -(n:ℝ)/2 = (n:ℝ) * (-1/2) by ring, Real.exp_nat_mul]
  gcongr
  exact exp_neg_half_bound

private theorem weight_summable : Summable weight := by
  apply Summable.of_nonneg_of_le nonneg_weight (f := fun n : ℕ ↦ (61/100:ℝ)^n)
  · intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [weight]
    · exact (div_le_self (Real.exp_pos _).le (by exact_mod_cast hn : 1 ≤ (n:ℝ))).trans (exp_decay n)
  · exact summable_geometric_of_lt_one (by norm_num) (by norm_num)

theorem tsum_weight_le_one : ∑' n, weight n ≤ 1 := by
  have bound (n : ℕ) : weight (n+3) ≤ (61/100:ℝ)^3/3 * (61/100:ℝ)^n := by
    calc weight (n+3) ≤ (61/100:ℝ)^(n+3) / (n+3:ℕ) := by
           exact div_le_div_of_nonneg_right (exp_decay _) (by positivity)
         _ ≤ (61/100:ℝ)^(n+3) / 3 := by
           apply div_le_div_of_nonneg_left (by positivity) (by norm_num)
           norm_cast; omega
         _ = _ := by rw [pow_add]; ring
  have hs : Summable (fun n : ℕ ↦ (61/100:ℝ)^n) := summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have htail := ((summable_nat_add_iff 3).mpr weight_summable).tsum_le_tsum bound (hs.mul_left _)
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 61/100) (by norm_num)] at htail
  rw [← weight_summable.sum_add_tsum_nat_add 3]
  norm_num [Finset.sum_range_succ, weight] at *
  linarith [exp_decay 1, exp_decay 2]

private theorem abs_mu_mul_le (m n : ℕ) : |(ArithmeticFunction.moebius m : ℝ) * weight n| ≤ weight n := by
  have hμ : |(ArithmeticFunction.moebius m : ℝ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := m)
  rw [abs_mul, abs_of_nonneg (nonneg_weight _)]
  exact mul_le_of_le_one_left (nonneg_weight _) hμ

theorem divisor_abs_sum_le_one (k : ℕ) :
    ∑ n ∈ k.divisors, |(ArithmeticFunction.moebius (k/n) : ℝ) * weight n| ≤ 1 := by
  exact (Finset.sum_le_sum (fun n _ ↦ abs_mu_mul_le _ n)).trans
    ((weight_summable.sum_le_tsum _ (fun n _ ↦ nonneg_weight n)).trans tsum_weight_le_one)

theorem abs_b_le (k : ℕ) : |b k| ≤ 1 :=
  (Finset.abs_sum_le_sum_abs _ _).trans (divisor_abs_sum_le_one k)

theorem b_one : b 1 = Real.exp (-(1/2 : ℝ)) := by
  norm_num [b, weight, ArithmeticFunction.moebius_apply_one]

theorem b_prime {p : ℕ} (hp : p.Prime) : b p = weight p - weight 1 := by
  simp [b, hp.divisors, hp.ne_one.symm, Nat.div_self hp.pos, ArithmeticFunction.moebius_apply_prime hp]
  ring

theorem b_two : b 2 = Real.exp (-1)/2 - Real.exp (-(1/2 : ℝ)) := by
  rw [b_prime Nat.prime_two]
  norm_num [weight]

private theorem weight_mono {m n : ℕ} (hm : 0 < m) (hmn : m ≤ n) : weight n ≤ weight m := by
  have hr : (m:ℝ) ≤ n := by exact_mod_cast hmn
  have hpos : (0:ℝ) < m := by exact_mod_cast hm
  apply div_le_div₀ (Real.exp_pos _).le _ hpos hr
  exact Real.exp_le_exp.mpr (by linarith)

theorem b_prime_nonpos {p : ℕ} (hp : p.Prime) : b p ≤ 0 := by
  rw [b_prime hp]
  exact sub_nonpos.mpr (weight_mono (by decide) hp.one_lt.le)

theorem b_three_nonpos : b 3 ≤ 0 := b_prime_nonpos (by decide)

theorem b_five_nonpos : b 5 ≤ 0 := b_prime_nonpos (by decide)

theorem b_four_nonpos : b 4 ≤ 0 := by
  have h4 : ArithmeticFunction.moebius 4 = 0 := by
    simpa using ArithmeticFunction.moebius_apply_prime_pow Nat.prime_two (by decide : 2 ≠ 0)
  have hset : Nat.divisors 4 = {1,2,4} := by decide
  norm_num [b, hset, h4, ArithmeticFunction.moebius_apply_prime Nat.prime_two,
    ArithmeticFunction.moebius_apply_one]
  linarith [weight_mono (by decide : 0 < 2) (by decide : 2 ≤ 4)]

private def pairWeight (p : ℕ+ × ℕ+) : ℝ :=
  (ArithmeticFunction.moebius (p.1 : ℕ) : ℝ) * weight (p.2 : ℕ)

private def pairTerm (D : ℕ+ → ℂ) (p : ℕ+ × ℕ+) : ℂ :=
  (pairWeight p : ℂ) * D (p.1 * p.2)

private theorem product_on_fiber (k : ℕ+) (u : (k : ℕ).divisorsAntidiagonal) :
    (divisorsAntidiagonalFactors k u).1 * (divisorsAntidiagonalFactors k u).2 = k :=
  PNat.coe_injective (divisorsAntidiagonalFactors_eq u)

private theorem sum_fiber {M : Type*} [AddCommMonoid M] (w : ℕ → ℕ → M) (k : ℕ+) :
    ∑ u : (k : ℕ).divisorsAntidiagonal,
      w ((divisorsAntidiagonalFactors k u).1 : ℕ) ((divisorsAntidiagonalFactors k u).2 : ℕ) =
    ∑ n ∈ (k : ℕ).divisors, w (k / n) n := by
  change ∑ u : (k : ℕ).divisorsAntidiagonal, w u.1.1 u.1.2 = _
  rw [Finset.univ_eq_attach, (k : ℕ).divisorsAntidiagonal.sum_attach (fun p ↦ w p.1 p.2),
    Nat.sum_divisorsAntidiagonal' w]

private theorem sum_fiber_weight (k : ℕ+) :
    ∑ u : (k : ℕ).divisorsAntidiagonal, pairWeight (divisorsAntidiagonalFactors k u) = b k :=
  sum_fiber (fun m n ↦ (ArithmeticFunction.moebius m : ℝ) * weight n) k

private theorem sum_fiber_abs_le (k : ℕ+) :
    ∑ u : (k : ℕ).divisorsAntidiagonal, |pairWeight (divisorsAntidiagonalFactors k u)| ≤ 1 := by
  exact (sum_fiber (fun m n ↦ |(ArithmeticFunction.moebius m : ℝ) * weight n|) k).le.trans
    (divisor_abs_sum_le_one k)

private theorem pairTerm_summable {D : ℕ+ → ℂ} (hD : Summable (fun k ↦ ‖D k‖)) :
    Summable (pairTerm D) := by
  apply Summable.of_norm
  apply sigmaAntidiagonalEquivProd.summable_iff.mp
  apply (summable_sigma_of_nonneg (f := (fun a ↦ ‖pairTerm D a‖) ∘ sigmaAntidiagonalEquivProd)
    (fun c ↦ norm_nonneg _)).2
  refine ⟨fun _ ↦ (hasSum_fintype _).summable, ?_⟩
  apply Summable.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _) _ hD
  intro k
  change ∑' u : (k : ℕ).divisorsAntidiagonal, ‖pairTerm D (divisorsAntidiagonalFactors k u)‖ ≤ _
  simp only [tsum_fintype, pairTerm, norm_mul, Complex.norm_real, Real.norm_eq_abs, product_on_fiber]
  rw [← Finset.sum_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (sum_fiber_abs_le k)

private theorem sum_pairTerms {D : ℕ+ → ℂ} (hD : Summable (fun k ↦ ‖D k‖)) :
    ∑' m : ℕ+, ∑' n : ℕ+, pairTerm D (m,n) = ∑' k : ℕ+, (b k : ℂ) * D k := by
  have h := pairTerm_summable hD
  rw [← h.tsum_prod, ← sigmaAntidiagonalEquivProd.tsum_eq (pairTerm D)]
  refine (sigmaAntidiagonalEquivProd.summable_iff.mpr h).tsum_sigma.trans ?_
  apply tsum_congr
  intro k
  change ∑' u : (k : ℕ).divisorsAntidiagonal, pairTerm D (divisorsAntidiagonalFactors k u) = _
  simp only [tsum_fintype, pairTerm, product_on_fiber, ← Finset.sum_mul]
  simpa using congrArg (fun r : ℝ ↦ (r : ℂ) * D k) (sum_fiber_weight k)

theorem F_eq_grouped (s : ℂ)
    (h : Summable (fun k : ℕ+ ↦ ‖deriv riemannZeta ((k : ℂ) * s) / riemannZeta ((k : ℂ) * s)‖)) :
    OMA.S_mo_386245.F s = ∑' k : ℕ+, (b k : ℂ) *
      (deriv riemannZeta ((k : ℂ) * s) / riemannZeta ((k : ℂ) * s)) := by
  rw [← sum_pairTerms h]
  unfold OMA.S_mo_386245.F
  apply tsum_congr
  intro m
  rw [← tsum_mul_left]
  apply tsum_congr
  intro n
  simp only [pairTerm, pairWeight, weight, PNat.mul_coe, Nat.cast_mul, Complex.ofReal_mul,
    Complex.ofReal_div, Complex.ofReal_exp, Complex.ofReal_neg, Complex.ofReal_natCast,
    Complex.ofReal_ofNat, Complex.ofReal_intCast]
  ring

end ResidueWork

end

section


open Complex Filter
open scoped Real Topology

namespace ResidueWork

/-- At the symmetry point the functional equation determines the logarithmic derivative. -/
theorem logDeriv_zeta_half (hz : riemannZeta (1 / 2) ≠ 0) :
    2 * logDeriv riemannZeta (1 / 2) =
      Complex.log (2 * Real.pi) + 2 * Complex.log 2 +
        Real.eulerMascheroniConstant + Real.pi / 2 := by
  let a : ℂ := 1 / 2
  let p (z : ℂ) := (2 * (Real.pi : ℂ)) ^ (-z)
  let c (z : ℂ) := Complex.cos (Real.pi * z / 2)
  have ha : 1 - a = a := by norm_num [a]
  have ha' : 0 < a.re := by norm_num [a]
  have ht : (2 * (Real.pi : ℂ)) ≠ 0 := by exact_mod_cast (ne_of_gt (by positivity : 0 < 2 * Real.pi))
  have hpn : p a ≠ 0 := (Complex.cpow_ne_zero_iff).2 (Or.inl ht)
  have hgn : Gamma a ≠ 0 := Gamma_ne_zero_of_re_pos ha'
  have harg : (Real.pi : ℂ) * a / 2 = ((Real.pi / 4 : ℝ) : ℂ) := by
    push_cast
    dsimp [a]
    ring
  have hcn : c a ≠ 0 := by
    dsimp [c]
    rw [harg, ← Complex.ofReal_cos, Real.cos_pi_div_four]
    exact_mod_cast (ne_of_gt (by positivity : 0 < Real.sqrt 2 / 2))
  have hpd : HasDerivAt p (p a * Complex.log (2 * Real.pi) * (-1)) a :=
    (hasDerivAt_id a).neg.const_cpow (Or.inl ht)
  have hgd : DifferentiableAt ℂ Gamma a := Complex.hasDerivAt_Gamma_one_half.differentiableAt
  have hargd : HasDerivAt (fun z : ℂ => Real.pi * z / 2) (Real.pi * 1 / 2) a :=
    ((hasDerivAt_id a).const_mul (Real.pi : ℂ)).div_const (2 : ℂ)
  have hcd : DifferentiableAt ℂ c a := Complex.differentiableAt_cos.comp a hargd.differentiableAt
  have hzd := differentiableAt_riemannZeta (s := a) (by norm_num [a])
  have hfe : (riemannZeta ∘ fun z : ℂ => 1 - z) =ᶠ[𝓝 a]
      fun z => 2 * (p z * (Gamma z * (c z * riemannZeta z))) := by
    filter_upwards [Complex.continuous_re.continuousAt.eventually (lt_mem_nhds ha'),
      eventually_ne_nhds (by norm_num [a] : a ≠ 1)] with z hz' h1
    have hn (n : ℕ) : z ≠ -n := by
      intro he
      rw [he] at hz'
      change 0 < (- (n : ℂ)).re at hz'
      simp at hz'
      exact (not_lt_of_ge (Nat.cast_nonneg n : (0 : ℝ) ≤ n)) hz'
    rw [Function.comp_apply, riemannZeta_one_sub hn h1]
    dsimp [p, c]
    ring
  have hl := (logDeriv_congr_nhds hfe).self_of_nhds
  have hdsub : HasDerivAt (fun z : ℂ => 1-z) (-1) a := (hasDerivAt_id a).const_sub (1 : ℂ)
  rw [logDeriv_comp (f := riemannZeta) (g := fun z : ℂ => 1-z)
      (by change DifferentiableAt ℂ riemannZeta (1-a); rwa [ha]) hdsub.differentiableAt,
    ha, hdsub.deriv, logDeriv_const_mul _ _ (by norm_num),
    logDeriv_mul (f := p) (g := fun z => Gamma z * (c z * riemannZeta z)) a
      hpn (mul_ne_zero hgn (mul_ne_zero hcn hz)) hpd.differentiableAt
      (hgd.mul (hcd.mul hzd)),
    logDeriv_mul (f := Gamma) (g := fun z => c z * riemannZeta z) a
      hgn (mul_ne_zero hcn hz) hgd (hcd.mul hzd),
    logDeriv_mul (f := c) (g := riemannZeta) a hcn hz hcd hzd] at hl
  have hcp : logDeriv p a = -Complex.log (2 * Real.pi) := by
    rw [logDeriv_apply, hpd.deriv]
    change p a * _ * (-1) / p a = _
    field_simp [hpn]
  have hcc : logDeriv c a = -(Real.pi : ℂ) / 2 := by
    change logDeriv (Complex.cos ∘ fun z : ℂ => Real.pi * z / 2) a = _
    rw [logDeriv_comp (f := Complex.cos) (g := fun z : ℂ => Real.pi * z / 2)
        Complex.differentiableAt_cos hargd.differentiableAt,
      Complex.logDeriv_cos, hargd.deriv, Pi.neg_apply, harg, ← Complex.ofReal_tan,
      Real.tan_pi_div_four]
    simp [neg_div]
  have hpsi : logDeriv Gamma a = -2 * Complex.log 2 - Real.eulerMascheroniConstant :=
    Complex.digamma_one_half
  rw [hcp, hcc, hpsi] at hl
  change 2 * logDeriv riemannZeta a = _
  linear_combination -hl

theorem logDeriv_zeta_half_re_bound_of_ne (hz : riemannZeta (1 / 2) ≠ 0) :
    23 / 10 < (deriv riemannZeta (1 / 2) / riemannZeta (1 / 2)).re := by
  have h := congrArg Complex.re (logDeriv_zeta_half hz)
  have ht : (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; rfl
  rw [ht, ← Complex.ofReal_log (by positivity), ← Complex.ofReal_ofNat (n := 2),
    ← Complex.ofReal_log (by positivity)] at h
  norm_num [logDeriv_apply, Complex.add_re, Complex.mul_re] at h
  have hlog2 : (Complex.log 2).re = Real.log 2 := by
    rw [← Complex.ofReal_ofNat (n := 2), ← Complex.ofReal_log (by norm_num)]
    rfl
  rw [hlog2] at h
  have hl : Real.log (2 * 2) ≤ Real.log (2 * Real.pi) :=
    Real.log_le_log (by norm_num) (by linarith [Real.pi_gt_three])
  rw [Real.log_mul (by norm_num) (by norm_num)] at hl
  linarith [Real.log_two_gt_d9, Real.pi_gt_three, Real.one_half_lt_eulerMascheroniConstant]

open HurwitzZeta Set MeasureTheory

private noncomputable abbrev thetaPair := hurwitzEvenFEPair 0

private theorem thetaKernel_ge_one {t : ℝ} (ht : 0 < t) : 1 ≤ cosKernel 0 t := by
  have hs := hasSum_nat_cosKernel₀ 0 ht
  simp only [mul_zero, zero_mul, Real.cos_zero, mul_one, QuotientAddGroup.mk_zero] at hs
  exact sub_nonneg.mp (hs.nonneg (fun _ => by positivity))

private theorem thetaModif_nonneg {t : ℝ} (ht : 0 < t) : 0 ≤ (thetaPair.f_modif t).re := by
  rcases lt_trichotomy t 1 with h | rfl | h
  · simp only [WeakFEPair.f_modif, Pi.add_apply, indicator_of_notMem (notMem_Ioi.mpr h.le),
      indicator_of_mem (mem_Ioo.mpr ⟨ht, h⟩), zero_add]
    change 0 ≤ ((↑(evenKernel 0 t) : ℂ) - (1 * ↑(t ^ (-(1/2 : ℝ)))) * 1).re
    rw [one_mul, mul_one, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_re,
      evenKernel_functional_equation _ t, Real.rpow_neg ht.le]
    have hv := thetaKernel_ge_one (one_div_pos.mpr ht)
    have hp := Real.rpow_pos_of_pos ht (1 / 2 : ℝ)
    rw [one_div]
    nlinarith [mul_nonneg (inv_nonneg.mpr hp.le) (sub_nonneg.mpr hv)]
  · simp [WeakFEPair.f_modif]
  · simp only [WeakFEPair.f_modif, Pi.add_apply, indicator_of_mem (mem_Ioi.mpr h),
      indicator_of_notMem (notMem_Ioo_of_ge h.le), add_zero]
    change 0 ≤ ((↑(evenKernel 0 t) : ℂ) - (if (0 : UnitAddCircle) = 0 then 1 else 0)).re
    simpa [evenKernel_eq_cosKernel_of_zero] using thetaKernel_ge_one ht

private noncomputable def thetaIntegrand (s t : ℝ) : ℝ :=
  t ^ (s / 2 - 1) * (thetaPair.f_modif t).re

private theorem thetaIntegral (s : ℝ) :
    IntegrableOn (thetaIntegrand s) (Ioi 0) ∧
    (completedRiemannZeta₀ (s : ℂ)).re = (∫ t in Ioi 0, thetaIntegrand s t) / 2 := by
  let g (t : ℝ) := (t : ℂ) ^ ((s : ℂ) / 2 - 1) • thetaPair.f_modif t
  have hi : IntegrableOn g (Ioi 0) :=
    (thetaPair.isStrongFEPair_toStrongFEPair.hasMellin ((s : ℂ) / 2)).1
  have he : (fun t => (g t).re) =ᵐ[volume.restrict (Ioi 0)] thetaIntegrand s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    dsimp [g, thetaIntegrand]
    rw [show (s : ℂ) / 2 - 1 = ((s / 2 - 1 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cpow ht.le]
    simp
  refine ⟨hi.re.congr he, ?_⟩
  change ((∫ t in Ioi 0, g t) / 2).re = _
  rw [Complex.div_ofNat_re, ← integral_congr_ae he]
  congr 1
  exact (integral_re hi).symm

/-- At the center, the modified Mellin integrand is bounded by the sum of its
two endpoint integrands. This avoids numerical quadrature for the zeta value. -/
theorem riemannZeta_half_ne_zero : riemannZeta (1/2) ≠ 0 := by
  have h (t : ℝ) (ht : 0 < t) :
      thetaIntegrand (1/2) t ≤ thetaIntegrand 0 t + thetaIntegrand 1 t := by
    dsimp only [thetaIntegrand]
    rw [← add_mul]
    apply mul_le_mul_of_nonneg_right _ (thetaModif_nonneg ht)
    rcases le_total t 1 with h | h
    · exact (Real.rpow_le_rpow_of_exponent_ge ht h (by norm_num)).trans
        (le_add_of_nonneg_right (Real.rpow_nonneg ht.le _))
    · exact (Real.rpow_le_rpow_of_exponent_le h (by norm_num)).trans
        (le_add_of_nonneg_left (Real.rpow_nonneg ht.le _))
  have hbound := integral_mono_ae (thetaIntegral (1/2)).1
    ((thetaIntegral 0).1.add (thetaIntegral 1).1)
    ((ae_restrict_mem measurableSet_Ioi).mono h)
  simp only [Pi.add_apply, integral_add (thetaIntegral 0).1 (thetaIntegral 1).1] at hbound
  have h0 := (thetaIntegral 0).2
  have h1 := (thetaIntegral 1).2
  have hh := (thetaIntegral (1/2)).2
  norm_num only [Complex.ofReal_one, Complex.ofReal_zero, Complex.ofReal_div, Complex.ofReal_ofNat]
    at h0 h1 hh
  rw [completedRiemannZeta₀_zero] at h0
  rw [completedRiemannZeta₀_one] at h1
  have hlog : 0 ≤ (Complex.log (4 * (Real.pi : ℂ))).re := by
    rw [show 4 * (Real.pi : ℂ) = ((4 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_log (by positivity), Complex.ofReal_re]
    apply Real.log_nonneg
    linarith [Real.pi_gt_three]
  norm_num [Complex.add_re, Complex.sub_re] at h0 h1
  intro hz
  rw [riemannZeta_def_of_ne_zero (by norm_num), div_eq_zero_iff] at hz
  rcases hz with hz | hz
  · rw [completedRiemannZeta_eq] at hz
    have hz' := congrArg Complex.re hz
    norm_num [Complex.sub_re] at hz'
    linarith [Real.eulerMascheroniConstant_lt_two_thirds]
  · exact Gammaℝ_ne_zero_of_re_pos (by norm_num) hz

theorem logDeriv_zeta_half_re_bound :
    23 / 10 < (deriv riemannZeta (1 / 2) / riemannZeta (1 / 2)).re :=
  logDeriv_zeta_half_re_bound_of_ne riemannZeta_half_ne_zero

end ResidueWork

end

namespace ResidueWork

open Complex Filter
open scoped Topology
open OMA.S_mo_386245

/-- Separate the five low frequencies, with an explicit one-sided bound on
the real part of the entire remaining series. -/
theorem low_frequency_bound (a : ℕ → ℝ) (D : ℕ → ℂ)
    (ha : ∀ k, |a k| ≤ 1) (hm : ∀ k ∈ Finset.Icc 3 5, a k ≤ 0 ∧ (D k).re ≤ 0)
    (hd : ∀ j : ℕ, ‖D (j+6)‖ ≤ (23/80 : ℝ) * (5/7 : ℝ)^j) :
    ((a 1 : ℂ)*D 1 + (a 2 : ℂ)*D 2).re - 7/2 * (23/80) ≤
      (∑' k : ℕ+, (a k : ℂ) * D k).re := by
  let term (j : ℕ) := (a (j+1) : ℂ) * D (j+1)
  have hnorm (j : ℕ) : ‖term (j+5)‖ ≤ (23/80 : ℝ)*(5/7 : ℝ)^j := by
    change ‖(a (j+6) : ℂ) * D (j+6)‖ ≤ _
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) (ha _)).trans (hd j)
  have hs : Summable (fun j : ℕ ↦ term (j+5)) :=
    Summable.of_norm_bounded majorant_series.summable hnorm
  have ht : Summable term := (summable_nat_add_iff 5).mp hs
  have hrest := norm_tsum_le_tsum_norm (f := fun j : ℕ ↦ term (j+5)) hs.norm
  have hmaj := hs.norm.tsum_le_tsum hnorm majorant_series.summable
  rw [majorant_series.tsum_eq] at hmaj
  have hreal := (abs_le.mp (Complex.abs_re_le_norm (∑' j : ℕ, term (j+5)))).1
  have hm' (k : ℕ) (h : k ∈ Finset.Icc 3 5) : 0 ≤ ((a k : ℂ)*D k).re := by
    rw [Complex.re_ofReal_mul]
    exact mul_nonneg_of_nonpos_of_nonpos (hm k h).1 (hm k h).2
  rw [← Equiv.pnatEquivNat.symm.tsum_eq (fun k : ℕ+ ↦ (a k : ℂ) * D k)]
  change _ ≤ (∑' j : ℕ, term j).re
  rw [← ht.sum_add_tsum_nat_add 5]
  norm_num [Finset.sum_range_succ, term, Complex.add_re] at hreal ⊢
  have h3 := hm' 3 (by decide)
  have h4 := hm' 4 (by decide)
  have h5 := hm' 5 (by decide)
  simp only [Complex.re_ofReal_mul] at h3 h4 h5 ⊢
  dsimp only [term] at hrest hmaj
  linarith

/-- A summable majorant after the fifth frequency gives precisely the
absolute summability needed for divisor regrouping. -/
theorem norm_summable_pnat (D : ℕ → ℂ)
    (hd : ∀ j : ℕ, ‖D (j+6)‖ ≤ (23/80 : ℝ) * (5/7 : ℝ)^j) :
    Summable (fun k : ℕ+ ↦ ‖D k‖) := by
  apply Equiv.pnatEquivNat.symm.summable_iff.mp
  change Summable (fun j : ℕ ↦ ‖D (j+1)‖)
  apply (summable_nat_add_iff 5).mp
  exact majorant_series.summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hd

/-- A bound along the real half-line suffices to rule out the proposed complex limit. -/
theorem finish_of_real_lower (hhalf : 23/10 < (L (1/2)).re)
    (hlower : ∀ t : ℝ, 1/2 < t →
      (((Real.exp (-(1/2 : ℝ)) : ℂ)*L t + poleWeight*L (2*t)).re - 7/2*(23/80) ≤ (F t).re)) :
    ¬ Tendsto (fun s : ℂ ↦ F s + logCorrection / (s-1/2)) (𝓝[≠] (1/2 : ℂ)) (𝓝 0) := by
  intro hzero
  let c := Real.exp (-(1/2 : ℝ))
  have hn : riemannZeta (1/2) ≠ 0 := by
    intro h
    norm_num [L,h] at hhalf
  have ha : AnalyticAt ℂ riemannZeta (1/2) := analyticOn_riemannZeta _ (by norm_num)
  have hc : ContinuousAt L (1/2) := ha.deriv.continuousAt.div ha.continuousAt hn
  have hlim := ((hc.tendsto.mono_left nhdsWithin_le_nhds).const_mul (c : ℂ)).add poleBlock_limit
  have hemb : Tendsto (fun t : ℝ ↦ (t : ℂ)) (𝓝[>] (1/2:ℝ)) (𝓝[≠] (1/2:ℂ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · convert Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds using 1
      norm_num
    · filter_upwards [self_mem_nhdsWithin] with t ht
      change (t : ℂ) ≠ 1/2
      change 1/2 < t at ht
      intro h
      apply ht.ne'
      apply Complex.ofReal_injective
      push_cast
      exact h
  have hpos := (Complex.continuous_re.continuousAt.tendsto.comp (hlim.comp hemb)).sub_const
    (7/2*(23/80):ℝ)
  have hneg := Complex.continuous_re.continuousAt.tendsto.comp (hzero.comp hemb)
  have heq : poleWeight / 2 = logCorrection := by unfold poleWeight logCorrection; ring
  have hle := le_of_tendsto_of_tendsto hpos hneg (by
    filter_upwards [self_mem_nhdsWithin] with t ht
    change ((c:ℂ)*L t + (poleWeight*L (2*(t:ℂ)) + (poleWeight/2)/((t:ℂ)-1/2))).re - _ ≤ _
    rw [heq]
    change _ ≤ (F t + logCorrection / ((t:ℂ)-1/2)).re
    have h := hlower t ht
    simp only [Complex.add_re] at h ⊢
    dsimp [c]
    linarith)
  have hw : poleWeight = (((c^2/2-c : ℝ) : ℂ)) := by
    unfold poleWeight c
    push_cast
    rw [sq, ← Complex.exp_add]
    norm_num
  rw [hw] at hle
  simp only [Complex.zero_re, Complex.add_re, Complex.re_ofReal_mul, Complex.ofReal_re] at hle
  have hstrict := positive_margin exp_weight_bounds.1 exp_weight_bounds.2
    (show 0 < Real.eulerMascheroniConstant by linarith [Real.one_half_lt_eulerMascheroniConstant])
    Real.eulerMascheroniConstant_lt_two_thirds hhalf (le_refl (-(7/2*(23/80)):ℝ))
  change 0 < c * (L (1/2)).re + _ + _ at hstrict
  linarith

theorem real_lower (t : ℝ) (ht : 1/2 < t) :
    ((Real.exp (-(1/2 : ℝ)) : ℂ)*L t + poleWeight*L (2*t)).re - 7/2*(23/80) ≤ (F t).re := by
  let D (k : ℕ) := logDeriv riemannZeta ((k : ℂ)*(t : ℂ))
  have hd (j : ℕ) : ‖D (j+6)‖ ≤ (23/80 : ℝ)*(5/7 : ℝ)^j := by
    simpa [D, Nat.cast_add] using (norm_logDeriv_tail j (s := (t:ℂ)) ht.le).trans
      (geometric_column_bound j)
  have hm (k : ℕ) (hk : k ∈ Finset.Icc 3 5) : b k ≤ 0 ∧ (D k).re ≤ 0 := by
    obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hk
    constructor
    · interval_cases k <;> first | exact b_three_nonpos | exact b_four_nonpos | exact b_five_nonpos
    · have hkt : 1 < (k : ℝ)*t := by
        have hkl : (3:ℝ) ≤ k := by exact_mod_cast hl
        nlinarith [mul_nonneg (sub_nonneg.mpr hkl) (sub_nonneg.mpr ht.le)]
      simpa [D] using logDeriv_real_nonpos hkt
  have hg := F_eq_grouped (t:ℂ) (norm_summable_pnat D hd)
  rw [hg]
  have h := low_frequency_bound b D abs_b_le hm hd
  rw [b_one, b_two] at h
  simpa only [D, Nat.cast_one, one_mul, Nat.cast_ofNat, Complex.ofReal_sub,
    Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_ofNat,
    Complex.ofReal_exp, poleWeight, L, logDeriv_apply] using h

end ResidueWork

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_386245.main) :=
  ResidueWork.finish_of_real_lower ResidueWork.logDeriv_zeta_half_re_bound ResidueWork.real_lower
