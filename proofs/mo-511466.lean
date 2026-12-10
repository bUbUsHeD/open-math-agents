import OMAStatements.S_mo_511466

namespace Mathoverflow511466

private abbrev antidiag (n : ℕ) : Finset (ℕ × ℕ) := Finset.HasAntidiagonal.antidiagonal n

private lemma mem_antidiag {n : ℕ} {p : ℕ × ℕ} :
    p ∈ Finset.HasAntidiagonal.antidiagonal n ↔ p.1 + p.2 = n :=
  Finset.HasAntidiagonal.mem_antidiagonal

section PublicDefinitions

variable (k : Type*) [Field k]

/-- The formal affine chart algebra `k[x][[t]]`. -/
abbrev Chart : Type _ := PowerSeries (Polynomial k)

/-- The formal overlap algebra `k[x, x^{-1}][[t]]`. -/
abbrev Overlap : Type _ := PowerSeries (LaurentPolynomial k)

/-- The canonical inclusion `k[x][[t]] →+* k[x, x^{-1}][[t]]`. -/
noncomputable def toOverlap : Chart k →+* Overlap k :=
  PowerSeries.map (algebraMap (Polynomial k) (LaurentPolynomial k))

/-- The canonical embedding `k[x][t] →+* k[x][[t]]`. -/
noncomputable def polynomialInChart : Polynomial (Polynomial k) →+* Chart k :=
  Polynomial.eval₂RingHom PowerSeries.C PowerSeries.X

/-- The Laurent coordinate `x` in the overlap algebra `k[x, x^{-1}][[t]]`. -/
noncomputable def coordinateX : Overlap k :=
  PowerSeries.C (LaurentPolynomial.T 1)

/-- The inverse Laurent coordinate `x^{-1}` in the overlap algebra `k[x, x^{-1}][[t]]`. -/
noncomputable def inverseX : Overlap k :=
  PowerSeries.C (LaurentPolynomial.T (-1))

/-- The lacunary overlap series `∑_{j ≥ 1} t^{j^d} x^{-j}`. -/
noncomputable def sparseSeries (d : ℕ) : Overlap k :=
  PowerSeries.mk fun n =>
    ∑ j ∈ (Finset.range (n + 1)).filter (fun j => 0 < j ∧ j ^ d = n),
      LaurentPolynomial.T (-(j : ℤ))

/-- The tail lacunary overlap series `∑_{j ≥ m} t^{j^d} x^{-j}`. -/
noncomputable def tailSparseSeries (m d : ℕ) : Overlap k :=
  PowerSeries.mk fun n =>
    ∑ j ∈ (Finset.range (n + 1)).filter (fun j => m ≤ j ∧ j ^ d = n),
      LaurentPolynomial.T (-(j : ℤ))

/-- The `x`-image `x^{-1} + ∑_{j ≥ m} t^{j^a} x^{-j}` of the wild transition `φ_{m, a, b}`. -/
noncomputable def wildX (m a : ℕ) : Overlap k :=
  inverseX k + tailSparseSeries k m a

/-- The `t`-image `t x^{-1} + ∑_{j ≥ max m 2} t^{j^b} x^{-j}` of `φ_{m, a, b}`. -/
noncomputable def wildT (m b : ℕ) : Overlap k :=
  PowerSeries.X * inverseX k + tailSparseSeries k (max m 2) b

/-- Compatibility of a chart fraction `f / g` across the overlap transition `φ`, defining
membership in the field of formal-rational functions on the glued formal scheme. -/
def Compatible (φ : Overlap k ≃ₐ[k] Overlap k) (f g : Chart k) : Prop :=
  ∃ f' g' : Chart k, g' ≠ 0 ∧
    φ (toOverlap k f) * toOverlap k g' = toOverlap k f' * φ (toOverlap k g)

/-- Global formal regularity of a chart series `f ∈ k[x][[t]]` across `φ`. -/
def IsGlobalRegular (φ : Overlap k ≃ₐ[k] Overlap k) (f : Chart k) : Prop :=
  ∃ f' : Chart k, φ (toOverlap k f) = toOverlap k f'

/-- Membership of `f / g` in the rational function field `k(x, t)`. -/
def IsRational (f g : Chart k) : Prop :=
  ∃ p q : Polynomial (Polynomial k), q ≠ 0 ∧
    f * polynomialInChart k q = polynomialInChart k p * g

/-- Uniform boundedness of the `x`-degrees of the `t`-coefficients of a chart series, cutting out
the subring `k[[t]][x] ⊂ k[x][[t]]`. -/
def HasBoundedXDegree (P : Chart k) : Prop :=
  ∃ D : ℕ, ∀ n : ℕ, (PowerSeries.coeff n P).natDegree ≤ D

/-- Membership of `f / g` in `Frac(k[[t]][x]) = k((t))(x)`. -/
def IsXDegreeRational (f g : Chart k) : Prop :=
  ∃ P Q : Chart k, Q ≠ 0 ∧ HasBoundedXDegree k P ∧ HasBoundedXDegree k Q ∧ f * Q = P * g

/-- Membership of `f / g` in the constant field `k`. -/
def IsConstant (f g : Chart k) : Prop :=
  ∃ c : k, f = algebraMap k (Chart k) c * g

/-- The condition that `φ` glues the reduced projective line with normal bundle `O(1)`. -/
def GluesLine (φ : Overlap k ≃ₐ[k] Overlap k) : Prop :=
  PowerSeries.constantCoeff (φ (coordinateX k)) = LaurentPolynomial.T (-1) ∧
  PowerSeries.constantCoeff (φ PowerSeries.X) = 0 ∧
  PowerSeries.coeff 1 (φ PowerSeries.X) = LaurentPolynomial.T (-1)

/-- Continuity of an overlap `k`-algebra map with respect to the `(t)`-adic filtration. -/
def IsTAdicContinuous (φ : Overlap k →ₐ[k] Overlap k) : Prop :=
  ∀ N : ℕ, ∀ S₁ S₂ : Overlap k,
    (∀ n < N, PowerSeries.coeff n S₁ = PowerSeries.coeff n S₂) →
    ∀ n < N, PowerSeries.coeff n (φ S₁) = PowerSeries.coeff n (φ S₂)

/-- Support of an overlap series in nonpositive powers of `x`, cutting out `k[x^{-1}][[t]]`. -/
def IsOneSided (S : Overlap k) : Prop :=
  ∀ n : ℕ, ∀ e : ℤ, 0 < e → (PowerSeries.coeff n S).coeff e = 0

/-- The formal power series `∑_{n ≥ 0} [x^{-j} t^n] S · t^n ∈ k[[t]]` attached to `j ≥ 0`. -/
noncomputable def negCoeffSeries (S : Overlap k) (j : ℕ) : PowerSeries k :=
  PowerSeries.mk fun n => (PowerSeries.coeff n S).coeff (-(j : ℤ))

/-- Preservation of the defining ideal `(t)` by a chart automorphism. -/
def PreservesIdealT (ψ : Chart k ≃ₐ[k] Chart k) : Prop :=
  PowerSeries.constantCoeff (ψ PowerSeries.X) = 0

/-- Intertwining modulo `t^N` of two overlap transitions `φ₁, φ₂` by chart automorphisms `ψ₀, ψ₁`
admitting compatible overlap extensions `Ψ₀, Ψ₁`. -/
def IntertwinesMod (φ₁ φ₂ : Overlap k ≃ₐ[k] Overlap k)
    (ψ₀ ψ₁ : Chart k ≃ₐ[k] Chart k) (N : ℕ) : Prop :=
  ∃ Ψ₀ Ψ₁ : Overlap k ≃ₐ[k] Overlap k,
    (∀ f : Chart k, Ψ₀ (toOverlap k f) = toOverlap k (ψ₀ f)) ∧
    (∀ f : Chart k, Ψ₁ (toOverlap k f) = toOverlap k (ψ₁ f)) ∧
    ∀ S : Overlap k, ∀ n < N,
      PowerSeries.coeff n (Ψ₁ (φ₁ S)) = PowerSeries.coeff n (φ₂ (Ψ₀ S))

/-- Exact intertwining of two overlap transitions `φ₁, φ₂` by chart automorphisms `ψ₀, ψ₁`
admitting compatible overlap extensions `Ψ₀, Ψ₁`. -/
def Intertwines (φ₁ φ₂ : Overlap k ≃ₐ[k] Overlap k)
    (ψ₀ ψ₁ : Chart k ≃ₐ[k] Chart k) : Prop :=
  ∃ Ψ₀ Ψ₁ : Overlap k ≃ₐ[k] Overlap k,
    (∀ f : Chart k, Ψ₀ (toOverlap k f) = toOverlap k (ψ₀ f)) ∧
    (∀ f : Chart k, Ψ₁ (toOverlap k f) = toOverlap k (ψ₁ f)) ∧
    ∀ S : Overlap k, Ψ₁ (φ₁ S) = φ₂ (Ψ₀ S)

end PublicDefinitions

/-! ## Section 1: Basic overlap calculus and `(t)`-adic substitution automorphisms -/

section SubstAut

variable {k : Type*} [Field k]

private lemma algebraMap_overlap_apply (c : k) :
    algebraMap k (Overlap k) c = PowerSeries.C (LaurentPolynomial.C c) := by
  rw [PowerSeries.algebraMap_apply, ← LaurentPolynomial.C_eq_algebraMap]

private lemma algebraMap_chart_apply (c : k) :
    algebraMap k (Chart k) c = PowerSeries.C (Polynomial.C c) := by
  rw [PowerSeries.algebraMap_apply, Polynomial.algebraMap_eq]

private lemma coeff_toOverlap (f : Chart k) (n : ℕ) :
    PowerSeries.coeff n (toOverlap k f) = (PowerSeries.coeff n f).toLaurent := by
  simp [toOverlap, PowerSeries.coeff_map, LaurentPolynomial.algebraMap_eq_toLaurent]

private lemma toOverlap_injective : Function.Injective (toOverlap k) := by
  intro f g h
  apply PowerSeries.ext
  intro n
  have hn := congrArg (PowerSeries.coeff n) h
  rw [coeff_toOverlap, coeff_toOverlap] at hn
  exact Polynomial.toLaurent_injective hn

private lemma toOverlap_C (p : Polynomial k) :
    toOverlap k (PowerSeries.C p) = PowerSeries.C p.toLaurent := by
  simp [toOverlap, LaurentPolynomial.algebraMap_eq_toLaurent]

private lemma toOverlap_X :
    toOverlap k (PowerSeries.X : Chart k) = (PowerSeries.X : Overlap k) := by
  simp [toOverlap]

private lemma toOverlap_C_X :
    toOverlap k (PowerSeries.C Polynomial.X) = coordinateX k := by
  rw [toOverlap_C, Polynomial.toLaurent_X, coordinateX]

private lemma toOverlap_algebraMap (c : k) :
    toOverlap k (algebraMap k (Chart k) c) = algebraMap k (Overlap k) c := by
  rw [algebraMap_chart_apply, toOverlap_C, Polynomial.toLaurent_C, algebraMap_overlap_apply]

private lemma coeff_mul_zero_of_constantCoeff_zero {R : Type*} [CommSemiring R]
    (Z w : PowerSeries R) (hw : PowerSeries.constantCoeff w = 0) {m n : ℕ} (hmn : n < m) :
    PowerSeries.coeff n (Z * w ^ m) = 0 := by
  have hpow : ∀ r : ℕ, ∀ s < r, PowerSeries.coeff s (w ^ r) = 0 := by
    intro r
    induction r with
    | zero => intro s hs; exact absurd hs (Nat.not_lt_zero s)
    | succ r ih =>
      intro s hs
      rw [pow_succ, PowerSeries.coeff_mul]
      apply Finset.sum_eq_zero
      intro p hp
      rw [mem_antidiag] at hp
      by_cases h2 : p.2 = 0
      · have h0 : PowerSeries.coeff p.2 w = 0 := by
          rw [h2, PowerSeries.coeff_zero_eq_constantCoeff, hw]
        rw [h0, mul_zero]
      · have h1 : p.1 < r := by omega
        rw [ih p.1 h1, zero_mul]
  rw [PowerSeries.coeff_mul]
  apply Finset.sum_eq_zero
  intro p hp
  rw [mem_antidiag] at hp
  have h2 : p.2 < m := by omega
  rw [hpow m p.2 h2, mul_zero]

private lemma coeff_pow_eq_zero_of_lt {R : Type*} [CommSemiring R]
    (w : PowerSeries R) (hw : PowerSeries.constantCoeff w = 0) {m n : ℕ} (hmn : n < m) :
    PowerSeries.coeff n (w ^ m) = 0 := by
  simpa using coeff_mul_zero_of_constantCoeff_zero (1 : PowerSeries R) w hw hmn

private lemma coeff_diag_pow {R : Type*} [CommSemiring R]
    (w : PowerSeries R) (hw : PowerSeries.constantCoeff w = 0) (m : ℕ) :
    PowerSeries.coeff m (w ^ m) = (PowerSeries.coeff 1 w) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, PowerSeries.coeff_mul]
    rw [Finset.sum_eq_single (m, 1)]
    · rw [ih, pow_succ]
    · intro p hp hne
      rw [mem_antidiag] at hp
      by_cases h2 : p.2 = 0
      · rw [h2, PowerSeries.coeff_zero_eq_constantCoeff, hw, mul_zero]
      · have h21 : p.2 ≠ 1 := fun h1 => hne (Prod.ext (by omega) h1)
        have h1 : p.1 < m := by omega
        rw [coeff_pow_eq_zero_of_lt w hw h1, zero_mul]
    · intro h
      exact (h (mem_antidiag.mpr rfl)).elim

private lemma overlap_mul_congr_mod {N : ℕ} {A₁ A₂ B₁ B₂ : Overlap k}
    (hA : ∀ n < N, PowerSeries.coeff n A₁ = PowerSeries.coeff n A₂)
    (hB : ∀ n < N, PowerSeries.coeff n B₁ = PowerSeries.coeff n B₂) :
    ∀ n < N, PowerSeries.coeff n (A₁ * B₁) = PowerSeries.coeff n (A₂ * B₂) := by
  intro n hn
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  apply Finset.sum_congr rfl
  intro p hp
  rw [mem_antidiag] at hp
  rw [hA p.1 (by omega), hB p.2 (by omega)]

private lemma overlap_pow_congr_mod {N : ℕ} {A₁ A₂ : Overlap k}
    (hA : ∀ n < N, PowerSeries.coeff n A₁ = PowerSeries.coeff n A₂) (m : ℕ) :
    ∀ n < N, PowerSeries.coeff n (A₁ ^ m) = PowerSeries.coeff n (A₂ ^ m) := by
  induction m with
  | zero => intro n _; simp
  | succ m ih =>
    intro n hn
    rw [pow_succ, pow_succ]
    exact overlap_mul_congr_mod ih hA n hn

private lemma overlap_pow_congr_mod_succ {N : ℕ} {W₁ W₂ : Overlap k}
    (h0₁ : PowerSeries.constantCoeff W₁ = 0) (h0₂ : PowerSeries.constantCoeff W₂ = 0)
    (hW : ∀ n < N, PowerSeries.coeff n W₁ = PowerSeries.coeff n W₂) {m : ℕ} (hm : 2 ≤ m) :
    ∀ n < N + 1, PowerSeries.coeff n (W₁ ^ m) = PowerSeries.coeff n (W₂ ^ m) := by
  obtain ⟨r, rfl⟩ : ∃ r, m = r + 2 := ⟨m - 2, by omega⟩
  have htwo : ∀ n < N + 1, PowerSeries.coeff n (W₁ * W₁) = PowerSeries.coeff n (W₂ * W₂) := by
    intro n hn
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    apply Finset.sum_congr rfl
    intro p hp
    rw [mem_antidiag] at hp
    by_cases h1 : p.1 = 0
    · simp [h1, h0₁, h0₂]
    · by_cases h2 : p.2 = 0
      · simp [h2, h0₁, h0₂]
      · rw [hW p.1 (by omega), hW p.2 (by omega)]
  induction r with
  | zero => simpa [pow_two] using htwo
  | succ r ih =>
    intro n hn
    rw [show r + 1 + 2 = (r + 2) + 1 by omega, pow_succ W₁ (r + 2), pow_succ W₂ (r + 2),
      PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    apply Finset.sum_congr rfl
    intro p hp
    rw [mem_antidiag] at hp
    by_cases h1 : p.1 < r + 2
    · rw [coeff_pow_eq_zero_of_lt W₁ h0₁ h1, coeff_pow_eq_zero_of_lt W₂ h0₂ h1,
        zero_mul, zero_mul]
    · by_cases h2 : p.2 = 0
      · simp [h2, h0₁, h0₂]
      · rw [ih (by omega) p.1 (by omega), hW p.2 (by omega)]

private lemma overlap_units_inv_congr_mod {N : ℕ} (u₁ u₂ : (Overlap k)ˣ)
    (hu : ∀ n < N, PowerSeries.coeff n (u₁ : Overlap k) = PowerSeries.coeff n (u₂ : Overlap k)) :
    ∀ n < N,
      PowerSeries.coeff n ((u₁⁻¹ : (Overlap k)ˣ) : Overlap k) =
        PowerSeries.coeff n ((u₂⁻¹ : (Overlap k)ˣ) : Overlap k) := by
  have hprod : ∀ n < N,
      PowerSeries.coeff n
        (((u₁⁻¹ : (Overlap k)ˣ) : Overlap k) * (u₂ : Overlap k) *
          ((u₂⁻¹ : (Overlap k)ˣ) : Overlap k)) =
      PowerSeries.coeff n
        (((u₁⁻¹ : (Overlap k)ˣ) : Overlap k) * (u₁ : Overlap k) *
          ((u₂⁻¹ : (Overlap k)ˣ) : Overlap k)) := by
    apply overlap_mul_congr_mod
    · apply overlap_mul_congr_mod
      · intro n _; rfl
      · intro n hn; exact (hu n hn).symm
    · intro n _; rfl
  intro n hn
  have h := hprod n hn
  simp only [mul_assoc, Units.mul_inv, mul_one, Units.inv_mul_cancel_left] at h
  exact h

private lemma overlap_units_zpow_congr_mod {N : ℕ} (u₁ u₂ : (Overlap k)ˣ)
    (hu : ∀ n < N, PowerSeries.coeff n (u₁ : Overlap k) = PowerSeries.coeff n (u₂ : Overlap k))
    (e : ℤ) :
    ∀ n < N,
      PowerSeries.coeff n ((u₁ ^ e : (Overlap k)ˣ) : Overlap k) =
        PowerSeries.coeff n ((u₂ ^ e : (Overlap k)ˣ) : Overlap k) := by
  cases e with
  | ofNat m =>
    simpa using overlap_pow_congr_mod hu m
  | negSucc m =>
    have hinv := overlap_units_inv_congr_mod u₁ u₂ hu
    intro n hn
    have h1 : ((u₁ ^ Int.negSucc m : (Overlap k)ˣ) : Overlap k) =
        (((u₁⁻¹ : (Overlap k)ˣ) : Overlap k)) ^ (m + 1) := by
      rw [zpow_negSucc, ← Units.val_pow_eq_pow_val, inv_pow]
    have h2 : ((u₂ ^ Int.negSucc m : (Overlap k)ˣ) : Overlap k) =
        (((u₂⁻¹ : (Overlap k)ˣ) : Overlap k)) ^ (m + 1) := by
      rw [zpow_negSucc, ← Units.val_pow_eq_pow_val, inv_pow]
    rw [h1, h2]
    exact overlap_pow_congr_mod hinv (m + 1) n hn

private noncomputable def evalLaurentOverlap (u : (Overlap k)ˣ) :
    LaurentPolynomial k →ₐ[k] Overlap k where
  toRingHom := LaurentPolynomial.eval₂ (algebraMap k (Overlap k)) u
  commutes' c := by
    change LaurentPolynomial.eval₂ (algebraMap k (Overlap k)) u (LaurentPolynomial.C c) = _
    exact LaurentPolynomial.eval₂_C _ _ c

private lemma evalLaurentOverlap_T (u : (Overlap k)ˣ) (e : ℤ) :
    evalLaurentOverlap u (LaurentPolynomial.T e) = ((u ^ e : (Overlap k)ˣ) : Overlap k) :=
  LaurentPolynomial.eval₂_T (algebraMap k (Overlap k)) u e

private lemma evalLaurentOverlap_C (u : (Overlap k)ˣ) (c : k) :
    evalLaurentOverlap u (LaurentPolynomial.C c) = algebraMap k (Overlap k) c :=
  LaurentPolynomial.eval₂_C (algebraMap k (Overlap k)) u c

private lemma evalLaurentOverlap_congr_mod {N : ℕ} (u₁ u₂ : (Overlap k)ˣ)
    (hu : ∀ n < N, PowerSeries.coeff n (u₁ : Overlap k) = PowerSeries.coeff n (u₂ : Overlap k))
    (L : LaurentPolynomial k) :
    ∀ n < N, PowerSeries.coeff n (evalLaurentOverlap u₁ L) =
      PowerSeries.coeff n (evalLaurentOverlap u₂ L) := by
  induction L using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    intro n hn
    rw [map_add, map_add, map_add, map_add, hp n hn, hq n hn]
  | C_mul_T e c =>
    intro n hn
    rw [map_mul (evalLaurentOverlap u₁), map_mul (evalLaurentOverlap u₂),
      evalLaurentOverlap_C, evalLaurentOverlap_C,
      evalLaurentOverlap_T, evalLaurentOverlap_T]
    exact overlap_mul_congr_mod (fun _ _ => rfl)
      (overlap_units_zpow_congr_mod u₁ u₂ hu e) n hn

private lemma constantCoeff_evalLaurentOverlap (u : (Overlap k)ˣ) (L : LaurentPolynomial k)
    (u₀ : (LaurentPolynomial k)ˣ)
    (hu₀ : PowerSeries.constantCoeff (u : Overlap k) = (u₀ : LaurentPolynomial k)) :
    PowerSeries.constantCoeff (evalLaurentOverlap u L) =
      LaurentPolynomial.eval₂ LaurentPolynomial.C u₀ L := by
  have hzpow : ∀ e : ℤ,
      PowerSeries.constantCoeff ((u ^ e : (Overlap k)ˣ) : Overlap k) =
        ((u₀ ^ e : (LaurentPolynomial k)ˣ) : LaurentPolynomial k) := by
    intro e
    let ccUnits : (Overlap k)ˣ →* (LaurentPolynomial k)ˣ :=
      Units.map (PowerSeries.constantCoeff : Overlap k →+* LaurentPolynomial k).toMonoidHom
    have hcc : ccUnits u = u₀ := Units.ext hu₀
    have he := congrArg (fun x : (LaurentPolynomial k)ˣ => (x : LaurentPolynomial k))
      (map_zpow ccUnits u e)
    rw [hcc] at he
    exact he
  induction L using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    simp [map_add, hp, hq]
  | C_mul_T e c =>
    rw [map_mul (evalLaurentOverlap u), map_mul (PowerSeries.constantCoeff),
      map_mul (LaurentPolynomial.eval₂ LaurentPolynomial.C u₀),
      evalLaurentOverlap_C, evalLaurentOverlap_T,
      algebraMap_overlap_apply, PowerSeries.constantCoeff_C, hzpow,
      LaurentPolynomial.eval₂_C, LaurentPolynomial.eval₂_T]

private lemma evalLaurent_invert_apply (L : LaurentPolynomial k) :
    LaurentPolynomial.eval₂ LaurentPolynomial.C
      (LaurentPolynomial.isUnit_T (R := k) (-1)).unit L = LaurentPolynomial.invert L := by
  let u₀ : (LaurentPolynomial k)ˣ := (LaurentPolynomial.isUnit_T (R := k) (-1)).unit
  have hzpow : ∀ e : ℤ, ((u₀ ^ e : (LaurentPolynomial k)ˣ) : LaurentPolynomial k) =
      LaurentPolynomial.T (-e) := by
    intro e
    cases e with
    | ofNat m =>
      change (LaurentPolynomial.T (-1 : ℤ) : LaurentPolynomial k) ^ m = _
      rw [LaurentPolynomial.T_pow]
      congr 1; simp
    | negSucc m =>
      have hinv : ((u₀⁻¹ : (LaurentPolynomial k)ˣ) : LaurentPolynomial k) =
          LaurentPolynomial.T 1 := by
        symm
        apply Units.eq_inv_of_mul_eq_one_left
        change (LaurentPolynomial.T (-1) : LaurentPolynomial k) * LaurentPolynomial.T 1 = 1
        rw [← LaurentPolynomial.T_add]; simp
      rw [zpow_negSucc, ← inv_pow, Units.val_pow_eq_pow_val, hinv, LaurentPolynomial.T_pow]
      congr 1; simp [Int.negSucc_eq]
  change LaurentPolynomial.eval₂ LaurentPolynomial.C u₀ L = _
  induction L using LaurentPolynomial.induction_on' with
  | add p q hp hq => simp [map_add, hp, hq]
  | C_mul_T e c =>
    rw [map_mul, map_mul, LaurentPolynomial.eval₂_C, LaurentPolynomial.eval₂_T, hzpow,
      LaurentPolynomial.invert_C, LaurentPolynomial.invert_T]

private lemma substOverlap_map_mul (u : (Overlap k)ˣ) (w : Overlap k)
    (hw : PowerSeries.constantCoeff w = 0) (S₁ S₂ : Overlap k) :
    (PowerSeries.mk fun n => ∑ m ∈ Finset.range (n + 1),
        PowerSeries.coeff n (evalLaurentOverlap u (PowerSeries.coeff m (S₁ * S₂)) * w ^ m)) =
    (PowerSeries.mk fun n => ∑ m ∈ Finset.range (n + 1),
        PowerSeries.coeff n (evalLaurentOverlap u (PowerSeries.coeff m S₁) * w ^ m)) *
    (PowerSeries.mk fun n => ∑ m ∈ Finset.range (n + 1),
        PowerSeries.coeff n (evalLaurentOverlap u (PowerSeries.coeff m S₂) * w ^ m)) := by
  apply PowerSeries.ext
  intro n
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_mul]
  simp_rw [PowerSeries.coeff_mk]
  have htrunc : ∀ r ≤ n, ∀ S : Overlap k,
      ∑ m ∈ Finset.range (r + 1),
        PowerSeries.coeff r (evalLaurentOverlap u (PowerSeries.coeff m S) * w ^ m) =
      PowerSeries.coeff r
        (∑ m ∈ Finset.range (n + 1), evalLaurentOverlap u (PowerSeries.coeff m S) * w ^ m) := by
    intro r hr S
    rw [map_sum]
    refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hr)) fun m _ hm => ?_
    rw [Finset.mem_range] at hm
    exact coeff_mul_zero_of_constantCoeff_zero _ w hw (by omega)
  trans (PowerSeries.coeff n
      ((∑ m ∈ Finset.range (n + 1), evalLaurentOverlap u (PowerSeries.coeff m S₁) * w ^ m) *
       (∑ m ∈ Finset.range (n + 1), evalLaurentOverlap u (PowerSeries.coeff m S₂) * w ^ m)))
  swap
  · rw [PowerSeries.coeff_mul]
    symm
    apply Finset.sum_congr rfl
    intro p hp
    have hp' := mem_antidiag.mp hp
    exact congrArg₂ (· * ·) (htrunc p.1 (by omega) S₁) (htrunc p.2 (by omega) S₂)
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [map_sum]
  simp_rw [map_sum]
  trans (∑ m ∈ Finset.range (n + 1), ∑ p ∈ antidiag m,
      PowerSeries.coeff n
        (evalLaurentOverlap u (PowerSeries.coeff p.1 S₁) * w ^ p.1 *
          (evalLaurentOverlap u (PowerSeries.coeff p.2 S₂) * w ^ p.2)))
  · apply Finset.sum_congr rfl
    intro m _
    rw [PowerSeries.coeff_mul m S₁ S₂, map_sum, Finset.sum_mul, map_sum]
    apply Finset.sum_congr rfl
    intro p hp
    rw [mem_antidiag] at hp
    rw [map_mul (evalLaurentOverlap u), ← hp, pow_add]
    exact congrArg (PowerSeries.coeff n) (mul_mul_mul_comm _ _ _ _)
  · rw [← Finset.sum_product', Finset.sum_sigma']
    let sub := ((Finset.range (n + 1)) ×ˢ (Finset.range (n + 1))).filter
      (fun ab => ab.1 + ab.2 ≤ n)
    symm
    trans (∑ ab ∈ sub,
        PowerSeries.coeff n
          (evalLaurentOverlap u (PowerSeries.coeff ab.1 S₁) * w ^ ab.1 *
            (evalLaurentOverlap u (PowerSeries.coeff ab.2 S₂) * w ^ ab.2)))
    · symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro ab hab hns
      simp only [Finset.mem_filter] at hns
      have hgt : n < ab.1 + ab.2 := by
        by_contra hle; exact hns ⟨hab, by omega⟩
      rw [show evalLaurentOverlap u (PowerSeries.coeff ab.1 S₁) * w ^ ab.1 *
          (evalLaurentOverlap u (PowerSeries.coeff ab.2 S₂) * w ^ ab.2) =
        (evalLaurentOverlap u (PowerSeries.coeff ab.1 S₁) *
          evalLaurentOverlap u (PowerSeries.coeff ab.2 S₂)) * w ^ (ab.1 + ab.2) by
        rw [pow_add]; exact mul_mul_mul_comm _ _ _ _]
      exact coeff_mul_zero_of_constantCoeff_zero _ w hw hgt
    · apply Finset.sum_nbij' (fun ab => ⟨ab.1 + ab.2, ab⟩) (fun z => z.2)
      · intro ab hab
        simp only [sub, Finset.mem_filter, Finset.mem_sigma, Finset.mem_range,
          mem_antidiag] at hab ⊢
        exact ⟨by omega, trivial⟩
      · intro z hz
        simp only [sub, Finset.mem_filter, Finset.mem_product, Finset.mem_sigma,
          Finset.mem_range, mem_antidiag] at hz ⊢
        omega
      · intro _ _; rfl
      · intro z hz
        simp only [Finset.mem_sigma, mem_antidiag] at hz
        rcases z with ⟨m, ⟨a, b⟩⟩; have hab : a + b = m := hz.2; subst hab; rfl
      · intro _ _; rfl

private noncomputable def substOverlap (u : (Overlap k)ˣ) (w : Overlap k)
    (hw : PowerSeries.constantCoeff w = 0) : Overlap k →ₐ[k] Overlap k where
  toFun S := PowerSeries.mk fun n =>
    ∑ m ∈ Finset.range (n + 1),
      PowerSeries.coeff n (evalLaurentOverlap u (PowerSeries.coeff m S) * w ^ m)
  map_one' := by
    ext n
    rw [PowerSeries.coeff_mk, Finset.sum_eq_single 0]
    · simp
    · intro m _ hm
      have h0 : PowerSeries.coeff m (1 : Overlap k) = 0 := by
        rw [PowerSeries.coeff_one, if_neg hm]
      simp [h0]
    · simp
  map_mul' S₁ S₂ := substOverlap_map_mul u w hw S₁ S₂
  map_zero' := by
    ext n; simp
  map_add' S₁ S₂ := by
    ext n
    simp [PowerSeries.coeff_mk, map_add, add_mul, Finset.sum_add_distrib]
  commutes' c := by
    ext n
    rw [PowerSeries.coeff_mk, Finset.sum_eq_single 0]
    · simp [algebraMap_overlap_apply, evalLaurentOverlap_C]
    · intro m _ hm
      simp [algebraMap_overlap_apply, PowerSeries.coeff_C, hm]
    · simp

private lemma coeff_substOverlap (u : (Overlap k)ˣ) (w : Overlap k)
    (hw : PowerSeries.constantCoeff w = 0) (S : Overlap k) (n : ℕ) :
    PowerSeries.coeff n (substOverlap u w hw S) =
      ∑ m ∈ Finset.range (n + 1),
        PowerSeries.coeff n (evalLaurentOverlap u (PowerSeries.coeff m S) * w ^ m) := by
  simp [substOverlap]

private lemma substOverlap_C (u : (Overlap k)ˣ) (w : Overlap k)
    (hw : PowerSeries.constantCoeff w = 0) (L : LaurentPolynomial k) :
    substOverlap u w hw (PowerSeries.C L) = evalLaurentOverlap u L := by
  ext n
  rw [coeff_substOverlap, Finset.sum_eq_single 0]
  · simp
  · intro m _ hm
    simp [PowerSeries.coeff_C, hm]
  · simp

private lemma substOverlap_coordinateX (u : (Overlap k)ˣ) (w : Overlap k)
    (hw : PowerSeries.constantCoeff w = 0) :
    substOverlap u w hw (coordinateX k) = (u : Overlap k) := by
  rw [coordinateX, substOverlap_C, evalLaurentOverlap_T, zpow_one]

private lemma substOverlap_inverseX (u : (Overlap k)ˣ) (w : Overlap k)
    (hw : PowerSeries.constantCoeff w = 0) :
    substOverlap u w hw (inverseX k) = ((u⁻¹ : (Overlap k)ˣ) : Overlap k) := by
  rw [inverseX, substOverlap_C, evalLaurentOverlap_T, zpow_neg_one]

private lemma substOverlap_X (u : (Overlap k)ˣ) (w : Overlap k)
    (hw : PowerSeries.constantCoeff w = 0) :
    substOverlap u w hw PowerSeries.X = w := by
  ext n
  rw [coeff_substOverlap]
  by_cases hn : n = 0
  · subst hn
    simp [PowerSeries.coeff_zero_eq_constantCoeff, hw]
  · rw [Finset.sum_eq_single 1]
    · simp
    · intro m _ hm
      have h0 : PowerSeries.coeff m (PowerSeries.X : Overlap k) = 0 := by
        rw [PowerSeries.coeff_X, if_neg hm]
      simp [h0]
    · intro h1
      exact absurd (Finset.mem_range.mpr (by omega)) h1

private lemma substOverlap_isTAdicContinuous (u : (Overlap k)ˣ) (w : Overlap k)
    (hw : PowerSeries.constantCoeff w = 0) :
    IsTAdicContinuous k (substOverlap u w hw) := by
  intro N S₁ S₂ hS n hn
  rw [coeff_substOverlap, coeff_substOverlap]
  apply Finset.sum_congr rfl
  intro m hm
  rw [Finset.mem_range] at hm
  rw [hS m (by omega)]

private lemma tAdicContinuous_eq_of_gen {φ₁ φ₂ : Overlap k →ₐ[k] Overlap k}
    (h₁ : IsTAdicContinuous k φ₁) (h₂ : IsTAdicContinuous k φ₂)
    (hx : φ₁ (coordinateX k) = φ₂ (coordinateX k))
    (ht : φ₁ PowerSeries.X = φ₂ PowerSeries.X) :
    φ₁ = φ₂ := by
  have hxinv : φ₁ (inverseX k) = φ₂ (inverseX k) := by
    have hmul : coordinateX k * inverseX k = 1 := by
      rw [coordinateX, inverseX, ← map_mul, ← LaurentPolynomial.T_add]; simp
    have h1 : φ₁ (coordinateX k) * φ₁ (inverseX k) = 1 := by rw [← map_mul, hmul, map_one]
    have h2 : φ₂ (coordinateX k) * φ₂ (inverseX k) = 1 := by rw [← map_mul, hmul, map_one]
    rw [hx] at h1
    calc φ₁ (inverseX k)
        = φ₂ (inverseX k) * (φ₂ (coordinateX k) * φ₁ (inverseX k)) := by
            rw [← mul_assoc, mul_comm (φ₂ (inverseX k)), h2, one_mul]
      _ = φ₂ (inverseX k) := by rw [h1, mul_one]
  have hT : ∀ e : ℤ, φ₁ (PowerSeries.C (LaurentPolynomial.T e)) =
      φ₂ (PowerSeries.C (LaurentPolynomial.T e)) := by
    intro e
    cases e with
    | ofNat m =>
      have heq : (PowerSeries.C (LaurentPolynomial.T (Int.ofNat m)) : Overlap k) =
          coordinateX k ^ m := by
        change (PowerSeries.C (LaurentPolynomial.T (m : ℤ)) : Overlap k) = _
        rw [coordinateX, ← map_pow, LaurentPolynomial.T_pow, mul_one]
      rw [heq, map_pow, map_pow, hx]
    | negSucc m =>
      have heq : (PowerSeries.C (LaurentPolynomial.T (Int.negSucc m)) : Overlap k) =
          inverseX k ^ (m + 1) := by
        rw [inverseX, ← map_pow, LaurentPolynomial.T_pow]
        congr 2; simp [Int.negSucc_eq]
      rw [heq, map_pow, map_pow, hxinv]
  have hC : ∀ L : LaurentPolynomial k, φ₁ (PowerSeries.C L) = φ₂ (PowerSeries.C L) := by
    intro L
    induction L using LaurentPolynomial.induction_on' with
    | add p q hp hq => simp [map_add, hp, hq]
    | C_mul_T e c =>
      rw [map_mul, map_mul, map_mul, ← algebraMap_overlap_apply,
        AlgHom.commutes, AlgHom.commutes, hT]
  ext S : 1
  apply PowerSeries.ext
  intro n
  let S_trunc : Overlap k :=
    ∑ m ∈ Finset.range (n + 1), PowerSeries.C (PowerSeries.coeff m S) * PowerSeries.X ^ m
  have htr : ∀ r < n + 1, PowerSeries.coeff r S = PowerSeries.coeff r S_trunc := by
    intro r hr
    simp only [S_trunc, map_sum, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
    rw [Finset.sum_eq_single r]
    · simp
    · intro m _ hm; simp [Ne.symm hm]
    · intro h; exact absurd (Finset.mem_range.mpr hr) h
  have heq : φ₁ S_trunc = φ₂ S_trunc := by
    simp only [S_trunc, map_sum, map_mul, map_pow, ht]
    apply Finset.sum_congr rfl
    intro m _; rw [hC]
  rw [h₁ (n + 1) S S_trunc htr n (Nat.lt_succ_self n),
    h₂ (n + 1) S S_trunc htr n (Nat.lt_succ_self n), heq]

private lemma substOverlap_congr_mod {N : ℕ} (u₁ u₂ : (Overlap k)ˣ) (w₁ w₂ : Overlap k)
    (hw₁ : PowerSeries.constantCoeff w₁ = 0) (hw₂ : PowerSeries.constantCoeff w₂ = 0)
    (hu : ∀ n < N, PowerSeries.coeff n (u₁ : Overlap k) = PowerSeries.coeff n (u₂ : Overlap k))
    (hw : ∀ n < N, PowerSeries.coeff n w₁ = PowerSeries.coeff n w₂) (S : Overlap k) :
    ∀ n < N, PowerSeries.coeff n (substOverlap u₁ w₁ hw₁ S) =
      PowerSeries.coeff n (substOverlap u₂ w₂ hw₂ S) := by
  intro n hn
  rw [coeff_substOverlap, coeff_substOverlap]
  apply Finset.sum_congr rfl
  intro m _
  exact overlap_mul_congr_mod (evalLaurentOverlap_congr_mod u₁ u₂ hu _)
    (overlap_pow_congr_mod hw m) n hn

private lemma mkUnitOfConstT (u : Overlap k) (e : ℤ)
    (hu : PowerSeries.constantCoeff u = LaurentPolynomial.T e) : IsUnit u := by
  rw [PowerSeries.isUnit_iff_constantCoeff, hu]
  exact LaurentPolynomial.isUnit_T e

private lemma exists_rightInverse_stepU (u : Overlap k)
    (hu : PowerSeries.constantCoeff u = LaurentPolynomial.T (-1))
    (n : ℕ) (U W : Overlap k)
    (hU : PowerSeries.constantCoeff U = LaurentPolynomial.T (-1))
    (hW0 : PowerSeries.constantCoeff W = 0)
    (hu_eq : ∀ r < n + 1, PowerSeries.coeff r
      (substOverlap (mkUnitOfConstT U (-1) hU).unit W hW0 u) =
        PowerSeries.coeff r (coordinateX k)) :
    ∃ (a : LaurentPolynomial k)
      (hU' : PowerSeries.constantCoeff (U + PowerSeries.C a * PowerSeries.X ^ (n + 1)) =
        LaurentPolynomial.T (-1)),
      (∀ r < n + 1,
        PowerSeries.coeff r (((mkUnitOfConstT
          (U + PowerSeries.C a * PowerSeries.X ^ (n + 1)) (-1) hU').unit : Overlap k)) =
        PowerSeries.coeff r (((mkUnitOfConstT U (-1) hU).unit : Overlap k))) ∧
      (∀ r < n + 2, PowerSeries.coeff r
        (substOverlap (mkUnitOfConstT
          (U + PowerSeries.C a * PowerSeries.X ^ (n + 1)) (-1) hU').unit W hW0 u) =
        PowerSeries.coeff r (coordinateX k)) := by
  let uU : (Overlap k)ˣ := (mkUnitOfConstT U (-1) hU).unit
  let errU : LaurentPolynomial k :=
    PowerSeries.coeff (n + 1) (substOverlap uU W hW0 u)
  let a : LaurentPolynomial k := LaurentPolynomial.T (-2) * errU
  let U' : Overlap k := U + PowerSeries.C a * PowerSeries.X ^ (n + 1)
  have hU' : PowerSeries.constantCoeff U' = LaurentPolynomial.T (-1) := by
    simp [U', hU, zero_pow (Nat.succ_ne_zero n)]
  let uU' : (Overlap k)ˣ := (mkUnitOfConstT U' (-1) hU').unit
  have hUU' : ∀ r < n + 1, PowerSeries.coeff r (uU' : Overlap k) =
      PowerSeries.coeff r (uU : Overlap k) := by
    intro r hr
    change PowerSeries.coeff r U' = PowerSeries.coeff r U
    simp only [U', map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow,
      if_neg (show r ≠ n + 1 by omega), mul_zero, add_zero]
  have hU'_step : ∀ r < n + 2,
      PowerSeries.coeff r (substOverlap uU' W hW0 u) =
        PowerSeries.coeff r (coordinateX k) := by
    intro r hr
    by_cases hr' : r < n + 1
    · rw [substOverlap_congr_mod uU' uU W W hW0 hW0 hUU' (fun _ _ => rfl) u r hr']
      exact hu_eq r hr'
    · have hreq : r = n + 1 := by omega
      subst hreq
      have hcx : PowerSeries.coeff (n + 1) (coordinateX k) = 0 := by
        simp [coordinateX]
      rw [hcx, coeff_substOverlap]
      have htail : ∀ m ∈ Finset.range (n + 2), m ≠ 0 →
          PowerSeries.coeff (n + 1) (evalLaurentOverlap uU' (PowerSeries.coeff m u) * W ^ m) =
          PowerSeries.coeff (n + 1) (evalLaurentOverlap uU (PowerSeries.coeff m u) * W ^ m) := by
        intro m _ hm
        rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
        apply Finset.sum_congr rfl
        intro p hp
        rw [mem_antidiag] at hp
        by_cases h2 : p.2 = 0
        · have h0 : PowerSeries.coeff 0 (W ^ m) = 0 :=
            coeff_pow_eq_zero_of_lt W hW0 (Nat.pos_of_ne_zero hm)
          rw [h2, h0, mul_zero, mul_zero]
        · rw [evalLaurentOverlap_congr_mod uU' uU hUU' _ p.1 (by omega)]
      have hinv_diff :
          PowerSeries.coeff (n + 1) ((uU'⁻¹ : (Overlap k)ˣ) : Overlap k) =
          PowerSeries.coeff (n + 1) ((uU⁻¹ : (Overlap k)ˣ) : Overlap k) -
            LaurentPolynomial.T 2 * a := by
        have h1 : ((uU'⁻¹ : (Overlap k)ˣ) : Overlap k) * U' = 1 := uU'.inv_mul
        have h2 : ((uU⁻¹ : (Overlap k)ˣ) : Overlap k) * U = 1 := uU.inv_mul
        have hc1 := congrArg (PowerSeries.coeff (n + 1)) h1
        have hc2 := congrArg (PowerSeries.coeff (n + 1)) h2
        rw [show U' = U + PowerSeries.C a * PowerSeries.X ^ (n + 1) from rfl,
          mul_add, map_add] at hc1
        have hinv_mod := overlap_units_inv_congr_mod uU' uU hUU'
        have hcc_inv : PowerSeries.constantCoeff ((uU'⁻¹ : (Overlap k)ˣ) : Overlap k) =
            LaurentPolynomial.T 1 := by
          have h0 := congrArg PowerSeries.constantCoeff uU'.inv_mul
          rw [map_mul, show PowerSeries.constantCoeff (uU' : Overlap k) =
            LaurentPolynomial.T (-1) from hU', map_one] at h0
          calc PowerSeries.constantCoeff ((uU'⁻¹ : (Overlap k)ˣ) : Overlap k)
              = PowerSeries.constantCoeff ((uU'⁻¹ : (Overlap k)ˣ) : Overlap k) *
                  LaurentPolynomial.T (-1) * LaurentPolynomial.T 1 := by
                rw [mul_assoc, ← LaurentPolynomial.T_add]; simp
            _ = LaurentPolynomial.T 1 := by rw [h0, one_mul]
        have hterm2 : PowerSeries.coeff (n + 1)
            (((uU'⁻¹ : (Overlap k)ˣ) : Overlap k) *
              (PowerSeries.C a * PowerSeries.X ^ (n + 1))) =
            LaurentPolynomial.T 1 * a := by
          rw [PowerSeries.coeff_mul, Finset.sum_eq_single (0, n + 1)]
          · simp [PowerSeries.coeff_zero_eq_constantCoeff, hcc_inv]
          · intro p hp hne
            rw [mem_antidiag] at hp
            have hne2 : p.2 ≠ n + 1 := by intro h; apply hne; ext <;> omega
            simp [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, hne2]
          · intro h; exact (h (mem_antidiag.mpr (zero_add _))).elim
        rw [hterm2] at hc1
        have hdiff : PowerSeries.coeff (n + 1)
            (((uU'⁻¹ : (Overlap k)ˣ) : Overlap k) * U) -
          PowerSeries.coeff (n + 1)
            (((uU⁻¹ : (Overlap k)ˣ) : Overlap k) * U) =
          (PowerSeries.coeff (n + 1) ((uU'⁻¹ : (Overlap k)ˣ) : Overlap k) -
            PowerSeries.coeff (n + 1) ((uU⁻¹ : (Overlap k)ˣ) : Overlap k)) *
            LaurentPolynomial.T (-1) := by
          rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul, ← Finset.sum_sub_distrib,
            Finset.sum_eq_single (n + 1, 0)]
          · rw [← sub_mul, PowerSeries.coeff_zero_eq_constantCoeff, hU]
          · intro p hp hne
            rw [mem_antidiag] at hp
            have h1lt : p.1 < n + 1 := by
              by_contra hge
              apply hne; ext <;> omega
            rw [← sub_mul, hinv_mod p.1 h1lt, sub_self, zero_mul]
          · intro h; exact (h (mem_antidiag.mpr rfl)).elim
        have hzero : (PowerSeries.coeff (n + 1) ((uU'⁻¹ : (Overlap k)ˣ) : Overlap k) -
            PowerSeries.coeff (n + 1) ((uU⁻¹ : (Overlap k)ˣ) : Overlap k)) *
            LaurentPolynomial.T (-1) + LaurentPolynomial.T 1 * a = 0 := by
          rw [← hdiff, hc2, sub_add_eq_add_sub, hc1, sub_self]
        have hmulT := congrArg (fun z => z * LaurentPolynomial.T 1) hzero
        simp only [add_mul, zero_mul, mul_assoc] at hmulT
        rw [← LaurentPolynomial.T_add, show (-1 : ℤ) + 1 = 0 by omega,
          LaurentPolynomial.T_zero, mul_one,
          show a * LaurentPolynomial.T 1 = LaurentPolynomial.T 1 * a from
            (LaurentPolynomial.T_mul 1 a).symm,
          ← mul_assoc (LaurentPolynomial.T 1), ← LaurentPolynomial.T_add,
          show (1 : ℤ) + 1 = 2 by omega] at hmulT
        have hsub : PowerSeries.coeff (n + 1) ((uU'⁻¹ : (Overlap k)ˣ) : Overlap k) -
            PowerSeries.coeff (n + 1) ((uU⁻¹ : (Overlap k)ˣ) : Overlap k) =
            -(LaurentPolynomial.T 2 * a) := eq_neg_of_add_eq_zero_left hmulT
        rw [eq_add_of_sub_eq hsub, neg_add_eq_sub]
      have hm0 : PowerSeries.coeff (n + 1)
          (evalLaurentOverlap uU' (PowerSeries.coeff 0 u) * W ^ 0) =
        PowerSeries.coeff (n + 1)
          (evalLaurentOverlap uU (PowerSeries.coeff 0 u) * W ^ 0) -
          LaurentPolynomial.T 2 * a := by
        rw [pow_zero, mul_one, mul_one, PowerSeries.coeff_zero_eq_constantCoeff, hu,
          evalLaurentOverlap_T, evalLaurentOverlap_T, zpow_neg_one, zpow_neg_one, hinv_diff]
      have hsum_eq :
          ∑ m ∈ Finset.range (n + 2),
            PowerSeries.coeff (n + 1) (evalLaurentOverlap uU' (PowerSeries.coeff m u) * W ^ m) =
          (∑ m ∈ Finset.range (n + 2),
            PowerSeries.coeff (n + 1) (evalLaurentOverlap uU (PowerSeries.coeff m u) * W ^ m)) -
            LaurentPolynomial.T 2 * a := by
        have h0mem : (0 : ℕ) ∈ Finset.range (n + 2) := Finset.mem_range.mpr (Nat.succ_pos _)
        rw [← Finset.add_sum_erase _ _ h0mem,
          ← Finset.add_sum_erase (Finset.range (n + 2)) _ h0mem, hm0]
        have hrest :
            ∑ m ∈ (Finset.range (n + 2)).erase 0,
              PowerSeries.coeff (n + 1)
                (evalLaurentOverlap uU' (PowerSeries.coeff m u) * W ^ m) =
            ∑ m ∈ (Finset.range (n + 2)).erase 0,
              PowerSeries.coeff (n + 1)
                (evalLaurentOverlap uU (PowerSeries.coeff m u) * W ^ m) := by
          apply Finset.sum_congr rfl
          intro m hm
          rw [Finset.mem_erase] at hm
          exact htail m hm.2 hm.1
        rw [hrest]; ring
      rw [hsum_eq, ← coeff_substOverlap]
      change errU - LaurentPolynomial.T 2 * (LaurentPolynomial.T (-2) * errU) = 0
      rw [← mul_assoc, ← LaurentPolynomial.T_add, show (2 : ℤ) + (-2) = 0 by omega,
        LaurentPolynomial.T_zero, one_mul, sub_self]
  exact ⟨a, hU', hUU', hU'_step⟩

private lemma exists_rightInverse_step (u w : Overlap k) (s : ℤ)
    (hu : PowerSeries.constantCoeff u = LaurentPolynomial.T (-1))
    (hw0 : PowerSeries.constantCoeff w = 0)
    (hw1 : PowerSeries.coeff 1 w = LaurentPolynomial.T s) :
    ∀ n : ℕ, ∀ (U W : Overlap k)
    (hU : PowerSeries.constantCoeff U = LaurentPolynomial.T (-1))
    (hW0 : PowerSeries.constantCoeff W = 0),
    PowerSeries.coeff 1 W = LaurentPolynomial.T s →
    (∀ r < n + 1, PowerSeries.coeff r
      (substOverlap (mkUnitOfConstT U (-1) hU).unit W hW0 u) =
        PowerSeries.coeff r (coordinateX k)) →
    (∀ r < n + 2, PowerSeries.coeff r
      (substOverlap (mkUnitOfConstT U (-1) hU).unit W hW0 w) =
        PowerSeries.coeff r (PowerSeries.X : Overlap k)) →
    ∃ a b : LaurentPolynomial k,
      (let U' := U + PowerSeries.C a * PowerSeries.X ^ (n + 1)
       let W' := W + PowerSeries.C b * PowerSeries.X ^ (n + 2)
       ∃ (hU' : PowerSeries.constantCoeff U' = LaurentPolynomial.T (-1))
         (hW' : PowerSeries.constantCoeff W' = 0),
         PowerSeries.coeff 1 W' = LaurentPolynomial.T s ∧
         (∀ r < n + 2, PowerSeries.coeff r
           (substOverlap (mkUnitOfConstT U' (-1) hU').unit W' hW' u) =
             PowerSeries.coeff r (coordinateX k)) ∧
         (∀ r < n + 3, PowerSeries.coeff r
           (substOverlap (mkUnitOfConstT U' (-1) hU').unit W' hW' w) =
             PowerSeries.coeff r (PowerSeries.X : Overlap k))) := by
  intro n U W hU hW0 hW1 hu_eq hw_eq
  let uU : (Overlap k)ˣ := (mkUnitOfConstT U (-1) hU).unit
  rcases exists_rightInverse_stepU u hu n U W hU hW0 hu_eq with ⟨a, hU', hUU', hU'_step⟩
  let U' : Overlap k := U + PowerSeries.C a * PowerSeries.X ^ (n + 1)
  let uU' : (Overlap k)ˣ := (mkUnitOfConstT U' (-1) hU').unit
  let errW : LaurentPolynomial k :=
    PowerSeries.coeff (n + 2) (substOverlap uU' W hW0 w)
  let b : LaurentPolynomial k := -(LaurentPolynomial.T s * errW)
  let W' : Overlap k := W + PowerSeries.C b * PowerSeries.X ^ (n + 2)
  have hW0' : PowerSeries.constantCoeff W' = 0 := by
    simp [W', hW0, zero_pow (by omega : n + 2 ≠ 0)]
  have hW1' : PowerSeries.coeff 1 W' = LaurentPolynomial.T s := by
    simp [W', hW1, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
  have hWW' : ∀ r < n + 2, PowerSeries.coeff r W' = PowerSeries.coeff r W := by
    intro r hr
    simp [W', PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow,
      if_neg (show r ≠ n + 2 by omega)]
  refine ⟨a, b, hU', hW0', hW1', ?_, ?_⟩
  · intro r hr
    rw [substOverlap_congr_mod uU' uU' W' W hW0' hW0 (fun _ _ => rfl) hWW' u r hr]
    exact hU'_step r hr
  · intro r hr
    by_cases hr' : r < n + 2
    · rw [substOverlap_congr_mod uU' uU' W' W hW0' hW0 (fun _ _ => rfl) hWW' w r hr']
      by_cases hr'' : r < n + 2
      · have hsub : PowerSeries.coeff r (substOverlap uU' W hW0 w) =
            PowerSeries.coeff r (substOverlap uU W hW0 w) := by
          rw [coeff_substOverlap, coeff_substOverlap]
          apply Finset.sum_congr rfl
          intro m _
          by_cases hm : m = 0
          · simp [hm, PowerSeries.coeff_zero_eq_constantCoeff, hw0]
          · rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
            apply Finset.sum_congr rfl
            intro p hp
            rw [mem_antidiag] at hp
            by_cases h2 : p.2 = 0
            · rw [h2, coeff_pow_eq_zero_of_lt W hW0 (Nat.pos_of_ne_zero hm),
                mul_zero, mul_zero]
            · rw [evalLaurentOverlap_congr_mod uU' uU hUU' _ p.1 (by omega)]
        rw [hsub, hw_eq r hr']
      · exact absurd hr' hr''
    · have hreq : r = n + 2 := by omega
      subst hreq
      have htx : PowerSeries.coeff (n + 2) (PowerSeries.X : Overlap k) = 0 := by
        rw [PowerSeries.coeff_X, if_neg (by omega)]
      rw [htx, coeff_substOverlap]
      have hpow_ge2 : ∀ m : ℕ, 2 ≤ m →
          PowerSeries.coeff (n + 2)
            (evalLaurentOverlap uU' (PowerSeries.coeff m w) * W' ^ m) =
          PowerSeries.coeff (n + 2)
            (evalLaurentOverlap uU' (PowerSeries.coeff m w) * W ^ m) := by
        intro m hm
        exact overlap_mul_congr_mod (fun _ _ => rfl)
          (overlap_pow_congr_mod_succ hW0' hW0 hWW' hm) (n + 2) (Nat.lt_succ_self _)
      have hm0 : PowerSeries.coeff (n + 2)
          (evalLaurentOverlap uU' (PowerSeries.coeff 0 w) * W' ^ 0) =
        PowerSeries.coeff (n + 2)
          (evalLaurentOverlap uU' (PowerSeries.coeff 0 w) * W ^ 0) := by
        simp [PowerSeries.coeff_zero_eq_constantCoeff, hw0]
      have hcc_Ts : PowerSeries.constantCoeff
          (evalLaurentOverlap uU' (LaurentPolynomial.T s)) = LaurentPolynomial.T (-s) := by
        have h := constantCoeff_evalLaurentOverlap uU' (LaurentPolynomial.T s)
          (LaurentPolynomial.isUnit_T (R := k) (-1)).unit hU'
        rw [h, evalLaurent_invert_apply, LaurentPolynomial.invert_T]
      have hm1 : PowerSeries.coeff (n + 2)
          (evalLaurentOverlap uU' (PowerSeries.coeff 1 w) * W' ^ 1) =
        PowerSeries.coeff (n + 2)
          (evalLaurentOverlap uU' (PowerSeries.coeff 1 w) * W ^ 1) +
          LaurentPolynomial.T (-s) * b := by
        rw [pow_one, pow_one, hw1,
          show W' = W + PowerSeries.C b * PowerSeries.X ^ (n + 2) from rfl,
          mul_add, map_add]
        apply congrArg (_ + ·)
        rw [PowerSeries.coeff_mul, Finset.sum_eq_single (0, n + 2)]
        · simp [PowerSeries.coeff_zero_eq_constantCoeff, hcc_Ts]
        · intro p hp hne
          rw [mem_antidiag] at hp
          have hne2 : p.2 ≠ n + 2 := by intro h; apply hne; ext <;> omega
          simp [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, hne2]
        · intro h; exact (h (mem_antidiag.mpr (zero_add _))).elim
      have hsplit :
          ∑ m ∈ Finset.range (n + 3),
            PowerSeries.coeff (n + 2)
              (evalLaurentOverlap uU' (PowerSeries.coeff m w) * W' ^ m) =
          (∑ m ∈ Finset.range (n + 3),
            PowerSeries.coeff (n + 2)
              (evalLaurentOverlap uU' (PowerSeries.coeff m w) * W ^ m)) +
            LaurentPolynomial.T (-s) * b := by
        have h1mem : (1 : ℕ) ∈ Finset.range (n + 3) := Finset.mem_range.mpr (by omega)
        rw [← Finset.add_sum_erase _ _ h1mem,
          ← Finset.add_sum_erase (Finset.range (n + 3)) _ h1mem, hm1]
        have hrest :
            ∑ m ∈ (Finset.range (n + 3)).erase 1,
              PowerSeries.coeff (n + 2)
                (evalLaurentOverlap uU' (PowerSeries.coeff m w) * W' ^ m) =
            ∑ m ∈ (Finset.range (n + 3)).erase 1,
              PowerSeries.coeff (n + 2)
                (evalLaurentOverlap uU' (PowerSeries.coeff m w) * W ^ m) := by
          apply Finset.sum_congr rfl
          intro m hm
          rw [Finset.mem_erase] at hm
          by_cases hm0' : m = 0
          · subst hm0'; exact hm0
          · exact hpow_ge2 m (by omega)
        rw [hrest, add_right_comm]
      rw [hsplit, ← coeff_substOverlap]
      change errW + LaurentPolynomial.T (-s) * (-(LaurentPolynomial.T s * errW)) = 0
      rw [mul_neg, ← mul_assoc, ← LaurentPolynomial.T_add,
        show (-s) + s = 0 by omega, LaurentPolynomial.T_zero, one_mul, add_neg_cancel]

private lemma exists_rightInverse_subst (u w : Overlap k) (s : ℤ)
    (hu : PowerSeries.constantCoeff u = LaurentPolynomial.T (-1))
    (hw0 : PowerSeries.constantCoeff w = 0)
    (hw1 : PowerSeries.coeff 1 w = LaurentPolynomial.T s) :
    ∃ (u' w' : Overlap k)
      (_ : PowerSeries.constantCoeff u' = LaurentPolynomial.T (-1))
      (hw0' : PowerSeries.constantCoeff w' = 0),
      PowerSeries.coeff 1 w' = LaurentPolynomial.T s ∧
      ∀ uu : (Overlap k)ˣ, (uu : Overlap k) = u' →
        (substOverlap uu w' hw0').comp
          (substOverlap (mkUnitOfConstT u (-1) hu).unit w hw0) = AlgHom.id k (Overlap k) := by
  have step := exists_rightInverse_step u w s hu hw0 hw1
  let Good (n : ℕ) (p : Overlap k × Overlap k) : Prop :=
    ∃ (hU : PowerSeries.constantCoeff p.1 = LaurentPolynomial.T (-1))
      (hW : PowerSeries.constantCoeff p.2 = 0),
      PowerSeries.coeff 1 p.2 = LaurentPolynomial.T s ∧
      (∀ r < n + 1, PowerSeries.coeff r
        (substOverlap (mkUnitOfConstT p.1 (-1) hU).unit p.2 hW u) =
          PowerSeries.coeff r (coordinateX k)) ∧
      (∀ r < n + 2, PowerSeries.coeff r
        (substOverlap (mkUnitOfConstT p.1 (-1) hU).unit p.2 hW w) =
          PowerSeries.coeff r (PowerSeries.X : Overlap k))
  have base : Good 0
      (inverseX k, PowerSeries.C (LaurentPolynomial.T s) * PowerSeries.X) := by
    let U0 : Overlap k := inverseX k
    let W0 : Overlap k := PowerSeries.C (LaurentPolynomial.T s) * PowerSeries.X
    have hU0 : PowerSeries.constantCoeff U0 = LaurentPolynomial.T (-1) := by
      simp [U0, inverseX]
    have hW0 : PowerSeries.constantCoeff W0 = 0 := by simp [W0]
    have hW1 : PowerSeries.coeff 1 W0 = LaurentPolynomial.T s := by simp [W0]
    refine ⟨hU0, hW0, hW1, ?_, ?_⟩
    · intro r hr
      have hr0 : r = 0 := by omega
      subst hr0
      rw [coeff_substOverlap, Finset.sum_eq_single 0]
      · rw [pow_zero, mul_one, PowerSeries.coeff_zero_eq_constantCoeff, hu,
          evalLaurentOverlap_T, zpow_neg_one]
        have hcc := congrArg PowerSeries.constantCoeff
          (mkUnitOfConstT U0 (-1) hU0).unit.inv_mul
        rw [map_mul, show PowerSeries.constantCoeff
          (((mkUnitOfConstT U0 (-1) hU0).unit : Overlap k)) = LaurentPolynomial.T (-1) from hU0,
          map_one] at hcc
        simp only [coordinateX, PowerSeries.constantCoeff_C]
        calc PowerSeries.constantCoeff
              ((((mkUnitOfConstT U0 (-1) hU0).unit⁻¹ : (Overlap k)ˣ) : Overlap k))
            = PowerSeries.constantCoeff
                ((((mkUnitOfConstT U0 (-1) hU0).unit⁻¹ : (Overlap k)ˣ) : Overlap k)) *
                LaurentPolynomial.T (-1) * LaurentPolynomial.T 1 := by
              rw [mul_assoc, ← LaurentPolynomial.T_add]; simp
          _ = LaurentPolynomial.T 1 := by rw [hcc, one_mul]
      · intro m hm _; rw [Finset.mem_range] at hm; omega
      · simp
    · intro r hr
      rcases (show r = 0 ∨ r = 1 by omega) with rfl | rfl
      · simp [coeff_substOverlap, PowerSeries.coeff_zero_eq_constantCoeff, hw0]
      · rw [coeff_substOverlap, Finset.sum_eq_single 1]
        · rw [pow_one, hw1, PowerSeries.coeff_X, if_pos rfl, PowerSeries.coeff_mul,
            Finset.sum_eq_single (0, 1)]
          · rw [hW1, PowerSeries.coeff_zero_eq_constantCoeff,
              constantCoeff_evalLaurentOverlap _ _
                (LaurentPolynomial.isUnit_T (R := k) (-1)).unit hU0,
              evalLaurent_invert_apply, LaurentPolynomial.invert_T,
              ← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero]
          · intro p hp hne
            rw [mem_antidiag] at hp
            have hp0 : p.2 = 0 := by
              by_contra hp2
              exact hne (Prod.ext (by omega) (by omega))
            rw [hp0, PowerSeries.coeff_zero_eq_constantCoeff, hW0, mul_zero]
          · intro h; exact (h (mem_antidiag.mpr (zero_add 1))).elim
        · intro m hm hne
          rw [Finset.mem_range] at hm
          have hm0 : m = 0 := by omega
          simp [hm0, PowerSeries.coeff_zero_eq_constantCoeff, hw0]
        · simp
  let seq : ∀ n : ℕ, { p : Overlap k × Overlap k // Good n p } :=
    Nat.rec
      ⟨(inverseX k, PowerSeries.C (LaurentPolynomial.T s) * PowerSeries.X), base⟩
      (fun n prev => by
        let hprev := prev.2
        have hex : ∃ p' : Overlap k × Overlap k, Good (n + 1) p' ∧
            (∀ r < n + 1, PowerSeries.coeff r p'.1 = PowerSeries.coeff r prev.1.1) ∧
            (∀ r < n + 2, PowerSeries.coeff r p'.2 = PowerSeries.coeff r prev.1.2) := by
          rcases hprev with ⟨hU, hW, hW1, h1, h2⟩
          rcases step n prev.1.1 prev.1.2 hU hW hW1 h1 h2 with
            ⟨a, b, hU', hW', hW1', h1', h2'⟩
          refine ⟨(prev.1.1 + PowerSeries.C a * PowerSeries.X ^ (n + 1),
            prev.1.2 + PowerSeries.C b * PowerSeries.X ^ (n + 2)),
            ⟨hU', hW', hW1', h1', h2'⟩, ?_, ?_⟩
          · intro r hr
            simp [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow,
              if_neg (show r ≠ n + 1 by omega)]
          · intro r hr
            simp [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow,
              if_neg (show r ≠ n + 2 by omega)]
        exact ⟨Classical.epsilon (fun p' => Good (n + 1) p' ∧
          (∀ r < n + 1, PowerSeries.coeff r p'.1 = PowerSeries.coeff r prev.1.1) ∧
          (∀ r < n + 2, PowerSeries.coeff r p'.2 = PowerSeries.coeff r prev.1.2)),
          (Classical.epsilon_spec hex).1⟩)
  have hseq_step : ∀ n : ℕ,
      (∀ r < n + 1, PowerSeries.coeff r (seq (n + 1)).1.1 = PowerSeries.coeff r (seq n).1.1) ∧
      (∀ r < n + 2, PowerSeries.coeff r (seq (n + 1)).1.2 = PowerSeries.coeff r (seq n).1.2) := by
    intro n
    have hex : ∃ p' : Overlap k × Overlap k, Good (n + 1) p' ∧
        (∀ r < n + 1, PowerSeries.coeff r p'.1 = PowerSeries.coeff r (seq n).1.1) ∧
        (∀ r < n + 2, PowerSeries.coeff r p'.2 = PowerSeries.coeff r (seq n).1.2) := by
      rcases (seq n).2 with ⟨hU, hW, hW1, h1, h2⟩
      rcases step n (seq n).1.1 (seq n).1.2 hU hW hW1 h1 h2 with
        ⟨a, b, hU', hW', hW1', h1', h2'⟩
      refine ⟨((seq n).1.1 + PowerSeries.C a * PowerSeries.X ^ (n + 1),
        (seq n).1.2 + PowerSeries.C b * PowerSeries.X ^ (n + 2)),
        ⟨hU', hW', hW1', h1', h2'⟩, ?_, ?_⟩
      · intro r hr
        simp [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow,
          if_neg (show r ≠ n + 1 by omega)]
      · intro r hr
        simp [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow,
          if_neg (show r ≠ n + 2 by omega)]
    exact (Classical.epsilon_spec hex).2
  have hseq_stable : ∀ r m : ℕ, r ≤ m →
      PowerSeries.coeff r (seq m).1.1 = PowerSeries.coeff r (seq r).1.1 ∧
      PowerSeries.coeff r (seq m).1.2 = PowerSeries.coeff r (seq r).1.2 := by
    intro r m hrm
    induction hrm with
    | refl => exact ⟨rfl, rfl⟩
    | @step m hrm ih =>
      have h1 := (hseq_step m).1 r (Nat.lt_succ_of_le hrm)
      have h2 := (hseq_step m).2 r (Nat.lt_succ_of_lt (Nat.lt_succ_of_le hrm))
      exact ⟨h1.trans ih.1, h2.trans ih.2⟩
  let u' : Overlap k := PowerSeries.mk fun n => PowerSeries.coeff n (seq n).1.1
  let w' : Overlap k := PowerSeries.mk fun n => PowerSeries.coeff n (seq n).1.2
  have hu' : PowerSeries.constantCoeff u' = LaurentPolynomial.T (-1) := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_mk,
      PowerSeries.coeff_zero_eq_constantCoeff]
    rcases (seq 0).2 with ⟨hU0, _⟩; exact hU0
  have hw0' : PowerSeries.constantCoeff w' = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_mk,
      PowerSeries.coeff_zero_eq_constantCoeff]
    rcases (seq 0).2 with ⟨_, hW0, _⟩; exact hW0
  have hw1' : PowerSeries.coeff 1 w' = LaurentPolynomial.T s := by
    rw [PowerSeries.coeff_mk]
    rcases (seq 1).2 with ⟨_, _, hW1, _⟩; exact hW1
  refine ⟨u', w', hu', hw0', hw1', ?_⟩
  intro uu huu
  have hcont : IsTAdicContinuous k
      ((substOverlap uu w' hw0').comp (substOverlap (mkUnitOfConstT u (-1) hu).unit w hw0)) := by
    intro N S₁ S₂ hS
    exact substOverlap_isTAdicContinuous uu w' hw0' N _ _
      (substOverlap_isTAdicContinuous _ w hw0 N S₁ S₂ hS)
  have hid_cont : IsTAdicContinuous k (AlgHom.id k (Overlap k)) := fun _ _ _ h => h
  apply tAdicContinuous_eq_of_gen hcont hid_cont
  · apply PowerSeries.ext
    intro n
    simp only [AlgHom.comp_apply, AlgHom.id_apply, substOverlap_coordinateX]
    change PowerSeries.coeff n (substOverlap uu w' hw0' u) =
      PowerSeries.coeff n (coordinateX k)
    rcases (seq n).2 with ⟨hUn, hWn, _, hun, _⟩
    have h1 : ∀ r < n + 1, PowerSeries.coeff r (uu : Overlap k) =
        PowerSeries.coeff r ((mkUnitOfConstT (seq n).1.1 (-1) hUn).unit : Overlap k) := by
      intro r hr
      change PowerSeries.coeff r (uu : Overlap k) = PowerSeries.coeff r (seq n).1.1
      rw [huu, PowerSeries.coeff_mk, (hseq_stable r n (by omega)).1]
    have h2 : ∀ r < n + 1, PowerSeries.coeff r w' = PowerSeries.coeff r (seq n).1.2 := by
      intro r hr
      rw [PowerSeries.coeff_mk, (hseq_stable r n (by omega)).2]
    rw [substOverlap_congr_mod uu _ w' (seq n).1.2 hw0' hWn h1 h2 u n (Nat.lt_succ_self n)]
    exact hun n (Nat.lt_succ_self n)
  · apply PowerSeries.ext
    intro n
    simp only [AlgHom.comp_apply, AlgHom.id_apply, substOverlap_X]
    rcases (seq n).2 with ⟨hUn, hWn, _, _, hwn⟩
    have h1 : ∀ r < n + 1, PowerSeries.coeff r (uu : Overlap k) =
        PowerSeries.coeff r ((mkUnitOfConstT (seq n).1.1 (-1) hUn).unit : Overlap k) := by
      intro r hr
      change PowerSeries.coeff r (uu : Overlap k) = PowerSeries.coeff r (seq n).1.1
      rw [huu, PowerSeries.coeff_mk, (hseq_stable r n (by omega)).1]
    have h2 : ∀ r < n + 1, PowerSeries.coeff r w' = PowerSeries.coeff r (seq n).1.2 := by
      intro r hr
      rw [PowerSeries.coeff_mk, (hseq_stable r n (by omega)).2]
    rw [substOverlap_congr_mod uu _ w' (seq n).1.2 hw0' hWn h1 h2 w n (Nat.lt_succ_self n)]
    exact hwn n (by omega)

/-- Existence and uniqueness of `(t)`-adically continuous substitution `k`-algebra automorphisms of
the formal overlap algebra `k[x, x^{-1}][[t]]` with `φ(x) = u` and `φ(t) = w`, whenever
`u ≡ x^{-1} (mod t)` and `w ≡ x^s t (mod t^2)` for some `s ∈ ℤ`. -/
theorem overlap_subst_aut (k : Type*) [Field k] (u w : Overlap k) (s : ℤ)
    (hu : PowerSeries.constantCoeff u = LaurentPolynomial.T (-1))
    (hw0 : PowerSeries.constantCoeff w = 0)
    (hw1 : PowerSeries.coeff 1 w = LaurentPolynomial.T s) :
    ∃ φ : Overlap k ≃ₐ[k] Overlap k,
      φ (coordinateX k) = u ∧
      φ PowerSeries.X = w ∧
      IsTAdicContinuous k φ.toAlgHom ∧
      ∀ ψ : Overlap k →ₐ[k] Overlap k,
        IsTAdicContinuous k ψ → ψ (coordinateX k) = u → ψ PowerSeries.X = w →
          ψ = φ.toAlgHom := by
  let f : Overlap k →ₐ[k] Overlap k :=
    substOverlap (mkUnitOfConstT u (-1) hu).unit w hw0
  rcases exists_rightInverse_subst u w s hu hw0 hw1 with ⟨u', w', hu', hw0', hw1', hgf⟩
  let g : Overlap k →ₐ[k] Overlap k :=
    substOverlap (mkUnitOfConstT u' (-1) hu').unit w' hw0'
  have hgf' : g.comp f = AlgHom.id k (Overlap k) := hgf _ rfl
  rcases exists_rightInverse_subst u' w' s hu' hw0' hw1' with ⟨u'', w'', hu'', hw0'', _, hhg⟩
  let h : Overlap k →ₐ[k] Overlap k :=
    substOverlap (mkUnitOfConstT u'' (-1) hu'').unit w'' hw0''
  have hhg' : h.comp g = AlgHom.id k (Overlap k) := hhg _ rfl
  have hfeqh : f = h := by
    ext S : 1
    have h1 := congrArg (fun H : Overlap k →ₐ[k] Overlap k => H (f S)) hhg'
    have h2 := congrArg (fun H : Overlap k →ₐ[k] Overlap k => h (H S)) hgf'
    simp only [AlgHom.comp_apply, AlgHom.id_apply] at h1 h2
    exact h1.symm.trans h2
  have hfg' : f.comp g = AlgHom.id k (Overlap k) := by rw [hfeqh]; exact hhg'
  let φ : Overlap k ≃ₐ[k] Overlap k := AlgEquiv.ofAlgHom f g hfg' hgf'
  have hcont : IsTAdicContinuous k φ.toAlgHom :=
    substOverlap_isTAdicContinuous (mkUnitOfConstT u (-1) hu).unit w hw0
  have hφx : φ (coordinateX k) = u := substOverlap_coordinateX _ w hw0
  have hφt : φ PowerSeries.X = w := substOverlap_X _ w hw0
  refine ⟨φ, hφx, hφt, hcont, ?_⟩
  intro ψ hψ hψx hψt
  exact tAdicContinuous_eq_of_gen hψ hcont (hψx.trans hφx.symm) (hψt.trans hφt.symm)

private noncomputable def stdTransition (k : Type*) [Field k] (s : ℤ) :
    Overlap k ≃ₐ[k] Overlap k :=
  let u : Overlap k := inverseX k
  let w : Overlap k := PowerSeries.X * PowerSeries.C (LaurentPolynomial.T s)
  have hu : PowerSeries.constantCoeff u = LaurentPolynomial.T (-1) := by simp [u, inverseX]
  have hw0 : PowerSeries.constantCoeff w = 0 := by simp [w]
  let f : Overlap k →ₐ[k] Overlap k := substOverlap (mkUnitOfConstT u (-1) hu).unit w hw0
  have hinv : f.comp f = AlgHom.id k (Overlap k) := by
    have hcont : IsTAdicContinuous k f := substOverlap_isTAdicContinuous _ w hw0
    have hcc : IsTAdicContinuous k (f.comp f) :=
      fun N S₁ S₂ hS => hcont N _ _ (hcont N S₁ S₂ hS)
    have hid : IsTAdicContinuous k (AlgHom.id k (Overlap k)) := fun _ _ _ h => h
    apply tAdicContinuous_eq_of_gen hcc hid
    · simp only [AlgHom.comp_apply, AlgHom.id_apply]
      have hfx : f (coordinateX k) = inverseX k := substOverlap_coordinateX _ w hw0
      rw [hfx, substOverlap_inverseX]
      symm
      apply Units.eq_inv_of_mul_eq_one_left
      change inverseX k * coordinateX k = 1
      rw [coordinateX, inverseX, ← map_mul, ← LaurentPolynomial.T_add]; simp
    · simp only [AlgHom.comp_apply, AlgHom.id_apply]
      have hft : f PowerSeries.X = w := substOverlap_X _ w hw0
      rw [hft]
      simp only [w, map_mul, hft]
      have hzs : (((mkUnitOfConstT u (-1) hu).unit ^ s : (Overlap k)ˣ) : Overlap k) =
          PowerSeries.C (LaurentPolynomial.T (-s)) := by
        cases s with
        | ofNat m =>
          change u ^ m = _
          simp [u, inverseX, ← map_pow, LaurentPolynomial.T_pow]
        | negSucc m =>
          have hiu : (((mkUnitOfConstT u (-1) hu).unit⁻¹ : (Overlap k)ˣ) : Overlap k) =
              coordinateX k := by
            symm
            apply Units.eq_inv_of_mul_eq_one_left
            change inverseX k * coordinateX k = 1
            rw [coordinateX, inverseX, ← map_mul, ← LaurentPolynomial.T_add]; simp
          rw [zpow_negSucc, ← inv_pow, Units.val_pow_eq_pow_val, hiu, coordinateX,
            ← map_pow, LaurentPolynomial.T_pow]
          congr 2; simp [Int.negSucc_eq]
      have hfCs : f (PowerSeries.C (LaurentPolynomial.T s)) =
          PowerSeries.C (LaurentPolynomial.T (-s)) := by
        change substOverlap _ w hw0 (PowerSeries.C (LaurentPolynomial.T s)) = _
        rw [substOverlap_C, evalLaurentOverlap_T, hzs]
      rw [hfCs, mul_assoc, ← map_mul, ← LaurentPolynomial.T_add]
      simp
  AlgEquiv.ofAlgHom f f hinv hinv

private lemma stdTransition_coordinateX (s : ℤ) :
    stdTransition k s (coordinateX k) = inverseX k :=
  substOverlap_coordinateX _ (PowerSeries.X * PowerSeries.C (LaurentPolynomial.T s)) (by simp)

private lemma stdTransition_X (s : ℤ) :
    stdTransition k s PowerSeries.X = PowerSeries.X * PowerSeries.C (LaurentPolynomial.T s) :=
  substOverlap_X _ (PowerSeries.X * PowerSeries.C (LaurentPolynomial.T s)) (by simp)

private lemma stdTransition_symm (s : ℤ) (S : Overlap k) :
    stdTransition k s (stdTransition k s S) = S :=
  (stdTransition k s).apply_symm_apply S

private lemma stdTransition_isTAdicContinuous (s : ℤ) :
    IsTAdicContinuous k (stdTransition k s).toAlgHom :=
  substOverlap_isTAdicContinuous _ (PowerSeries.X * PowerSeries.C (LaurentPolynomial.T s))
    (by simp)

private lemma coeff_stdTransition (s : ℤ) (S : Overlap k) (n : ℕ) :
    PowerSeries.coeff n (stdTransition k s S) =
      LaurentPolynomial.invert (PowerSeries.coeff n S) * LaurentPolynomial.T ((n : ℤ) * s) := by
  let u : Overlap k := inverseX k
  have hu : PowerSeries.constantCoeff u = LaurentPolynomial.T (-1) := by simp [u, inverseX]
  have heval : ∀ L : LaurentPolynomial k,
      evalLaurentOverlap (mkUnitOfConstT u (-1) hu).unit L =
        PowerSeries.C (LaurentPolynomial.invert L) := by
    intro L
    induction L using LaurentPolynomial.induction_on' with
    | add p q hp hq => simp [map_add, hp, hq]
    | C_mul_T e c =>
      rw [map_mul, evalLaurentOverlap_C, evalLaurentOverlap_T, algebraMap_overlap_apply]
      have hze : (((mkUnitOfConstT u (-1) hu).unit ^ e : (Overlap k)ˣ) : Overlap k) =
          PowerSeries.C (LaurentPolynomial.T (-e)) := by
        cases e with
        | ofNat m =>
          change u ^ m = _
          simp [u, inverseX, ← map_pow, LaurentPolynomial.T_pow]
        | negSucc m =>
          have hiu : (((mkUnitOfConstT u (-1) hu).unit⁻¹ : (Overlap k)ˣ) : Overlap k) =
              coordinateX k := by
            symm
            apply Units.eq_inv_of_mul_eq_one_left
            change inverseX k * coordinateX k = 1
            rw [coordinateX, inverseX, ← map_mul, ← LaurentPolynomial.T_add]; simp
          rw [zpow_negSucc, ← inv_pow, Units.val_pow_eq_pow_val, hiu, coordinateX,
            ← map_pow, LaurentPolynomial.T_pow]
          congr 2; simp [Int.negSucc_eq]
      rw [hze, ← map_mul]
      congr 1
      rw [map_mul, LaurentPolynomial.invert_C, LaurentPolynomial.invert_T]
  change PowerSeries.coeff n (substOverlap (mkUnitOfConstT u (-1) hu).unit
    (PowerSeries.X * PowerSeries.C (LaurentPolynomial.T s)) (by simp) S) = _
  rw [coeff_substOverlap, Finset.sum_eq_single n]
  · rw [heval, mul_pow, ← map_pow, LaurentPolynomial.T_pow,
      mul_comm (PowerSeries.X ^ n), ← mul_assoc, ← map_mul,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, if_pos rfl, mul_one]
  · intro m _ hm
    rw [heval, mul_pow, ← map_pow, LaurentPolynomial.T_pow,
      mul_comm (PowerSeries.X ^ m), ← mul_assoc, ← map_mul,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, if_neg (Ne.symm hm), mul_zero]
  · simp

private lemma coeff_invert_toLaurent (p : Polynomial k) (e : ℤ) :
    (LaurentPolynomial.invert p.toLaurent).coeff e =
      if e ≤ 0 then p.coeff (-e).toNat else 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    have hadd : (LaurentPolynomial.invert (p + q).toLaurent).coeff e =
        (LaurentPolynomial.invert p.toLaurent).coeff e +
          (LaurentPolynomial.invert q.toLaurent).coeff e := by
      simp [map_add]
    rw [hadd, Polynomial.coeff_add, hp, hq]
    split_ifs <;> ring
  | monomial m c =>
    have htl : (Polynomial.monomial m c).toLaurent =
        LaurentPolynomial.C c * LaurentPolynomial.T (m : ℤ) := by
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, Polynomial.toLaurent_C,
        Polynomial.toLaurent_X_pow]
    have hinv : LaurentPolynomial.invert (Polynomial.monomial m c).toLaurent =
        AddMonoidAlgebra.single (-(m : ℤ)) c := by
      rw [htl, map_mul, LaurentPolynomial.invert_C, LaurentPolynomial.invert_T,
        LaurentPolynomial.single_eq_C_mul_T]
    rw [hinv]
    change (Finsupp.single (-(m : ℤ)) c) e = _
    rw [Finsupp.single_apply, Polynomial.coeff_monomial]
    by_cases he : e ≤ 0
    · rw [if_pos he]
      by_cases hm : -(m : ℤ) = e
      · rw [if_pos hm, if_pos (by omega)]
      · rw [if_neg hm, if_neg (by omega)]
    · rw [if_neg he, if_neg (by omega)]

private lemma coeff_toLaurent_apply (p : Polynomial k) (e : ℤ) :
    p.toLaurent.coeff e = if 0 ≤ e then p.coeff e.toNat else 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    have hadd : (p + q).toLaurent.coeff e = p.toLaurent.coeff e + q.toLaurent.coeff e := by
      simp [map_add]
    rw [hadd, Polynomial.coeff_add, hp, hq]
    split_ifs <;> ring
  | monomial m c =>
    have htl : (Polynomial.monomial m c).toLaurent = AddMonoidAlgebra.single (m : ℤ) c := by
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, Polynomial.toLaurent_C,
        Polynomial.toLaurent_X_pow, LaurentPolynomial.single_eq_C_mul_T]
    rw [htl]
    change (Finsupp.single (m : ℤ) c) e = _
    rw [Finsupp.single_apply, Polynomial.coeff_monomial]
    by_cases he : 0 ≤ e
    · rw [if_pos he]
      by_cases hm : (m : ℤ) = e
      · rw [if_pos hm, if_pos (by omega)]
      · rw [if_neg hm, if_neg (by omega)]
    · rw [if_neg he, if_neg (by omega)]

private lemma coeff_mul_T (L : LaurentPolynomial k) (s e : ℤ) :
    (L * LaurentPolynomial.T s).coeff e = L.coeff (e - s) := by
  induction L using LaurentPolynomial.induction_on' with
  | add p q hp hq => simp [add_mul, hp, hq]
  | C_mul_T m c =>
    rw [mul_assoc, ← LaurentPolynomial.T_add, ← LaurentPolynomial.single_eq_C_mul_T,
      ← LaurentPolynomial.single_eq_C_mul_T]
    change (Finsupp.single (m + s) c) e = (Finsupp.single m c) (e - s)
    simp only [Finsupp.single_apply]
    by_cases h : m + s = e
    · rw [if_pos h, if_pos (by omega)]
    · rw [if_neg h, if_neg (by omega)]

private lemma laurent_coeff_add (p q : LaurentPolynomial k) (e : ℤ) :
    (p + q).coeff e = p.coeff e + q.coeff e := rfl

private lemma laurent_coeff_smul (c : k) (p : LaurentPolynomial k)
    (e : ℤ) : (c • p).coeff e = c * p.coeff e := rfl

private lemma laurent_coeff_sum {ι : Type*} (s : Finset ι) (f : ι → LaurentPolynomial k) (e : ℤ) :
    (∑ i ∈ s, f i).coeff e = ∑ i ∈ s, (f i).coeff e := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    change (f a).coeff e + (∑ i ∈ s, f i).coeff e = _
    rw [ih]

end SubstAut

/-! ## Section 2: Weighted standard thickenings (`d ≥ 1`) and first-order rationality -/

section StandardRational

variable {k : Type*} [Field k]

private lemma laurent_isDomain : IsDomain (LaurentPolynomial k) := by
  infer_instance

private lemma firstTIndex_spec {R : Type*} [Semiring R] {S : PowerSeries R} (hS : S ≠ 0) :
    ∃ b : ℕ, PowerSeries.coeff b S ≠ 0 ∧ ∀ n < b, PowerSeries.coeff n S = 0 := by
  classical
  have hex : ∃ n : ℕ, PowerSeries.coeff n S ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hS
    ext n; simpa using hall n
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  intro n hn
  by_contra hne
  exact Nat.find_min hex hn hne

private lemma firstXIndex_spec {p : Polynomial k} (hp : p ≠ 0) :
    ∃ v : ℕ, p.coeff v ≠ 0 ∧ ∀ j < v, p.coeff j = 0 := by
  classical
  have hex : ∃ j : ℕ, p.coeff j ≠ 0 := by
    by_contra hall
    apply hp
    ext j
    by_contra hne
    exact hall ⟨j, hne⟩
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  intro j hj
  by_contra hne
  exact Nat.find_min hex hj hne

private lemma exists_first_coeff_mul {R : Type*} [CommRing R] [IsDomain R]
    {A B : PowerSeries R} {a b : ℕ}
    (ha : PowerSeries.coeff a A ≠ 0) (ha0 : ∀ n < a, PowerSeries.coeff n A = 0)
    (hb : PowerSeries.coeff b B ≠ 0) (hb0 : ∀ n < b, PowerSeries.coeff n B = 0) :
    PowerSeries.coeff (a + b) (A * B) = PowerSeries.coeff a A * PowerSeries.coeff b B ∧
    PowerSeries.coeff (a + b) (A * B) ≠ 0 ∧
    ∀ n < a + b, PowerSeries.coeff n (A * B) = 0 := by
  have hmain : PowerSeries.coeff (a + b) (A * B) =
      PowerSeries.coeff a A * PowerSeries.coeff b B := by
    rw [PowerSeries.coeff_mul, Finset.sum_eq_single (a, b)]
    · intro p hp hne
      rw [mem_antidiag] at hp
      by_cases h1 : p.1 < a
      · rw [ha0 p.1 h1, zero_mul]
      · have hne1 : p.1 ≠ a := fun h => hne (Prod.ext h (by omega))
        rw [hb0 p.2 (by omega), mul_zero]
    · intro h; exact (h (mem_antidiag.mpr rfl)).elim
  refine ⟨hmain, hmain ▸ mul_ne_zero ha hb, ?_⟩
  intro n hn
  rw [PowerSeries.coeff_mul]
  apply Finset.sum_eq_zero
  intro p hp
  rw [mem_antidiag] at hp
  by_cases h1 : p.1 < a
  · rw [ha0 p.1 h1, zero_mul]
  · rw [hb0 p.2 (by omega), mul_zero]

private def laurentSupport (L : LaurentPolynomial k) : Finset ℤ :=
  L.coeff.support

private lemma mem_laurentSupport_iff {L : LaurentPolynomial k} {e : ℤ} :
    e ∈ laurentSupport L ↔ L.coeff e ≠ 0 :=
  Finsupp.mem_support_iff

private lemma laurent_maxExp_spec {L : LaurentPolynomial k} (hL : L ≠ 0) :
    ∃ e : ℤ, L.coeff e ≠ 0 ∧ ∀ m : ℤ, e < m → L.coeff m = 0 := by
  have hne : (laurentSupport L).Nonempty :=
    Finsupp.support_nonempty_iff.mpr (fun hc => hL (LaurentPolynomial.ext fun a => by simp [hc]))
  refine ⟨(laurentSupport L).max' hne, mem_laurentSupport_iff.mp (Finset.max'_mem _ hne), ?_⟩
  intro m hm
  by_contra hcm
  have hmem : m ∈ laurentSupport L := mem_laurentSupport_iff.mpr hcm
  exact not_le_of_gt hm (Finset.le_max' _ m hmem)

private lemma laurent_coeff_mul (L₁ L₂ : LaurentPolynomial k) (m : ℤ) :
    (L₁ * L₂).coeff m = ∑ a ∈ laurentSupport L₁, L₁.coeff a * L₂.coeff (m - a) := by
  induction L₁ using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    have hadd : ((p + q) * L₂).coeff m = (p * L₂).coeff m + (q * L₂).coeff m := by
      simp [add_mul]
    rw [hadd, hp, hq]
    let S := laurentSupport p ∪ laurentSupport q
    have hsubp : ∑ a ∈ laurentSupport p, p.coeff a * L₂.coeff (m - a) =
        ∑ a ∈ S, p.coeff a * L₂.coeff (m - a) :=
      Finset.sum_subset Finset.subset_union_left
        (fun a _ ha => by rw [not_not.mp (mt mem_laurentSupport_iff.mpr ha), zero_mul])
    have hsubq : ∑ a ∈ laurentSupport q, q.coeff a * L₂.coeff (m - a) =
        ∑ a ∈ S, q.coeff a * L₂.coeff (m - a) :=
      Finset.sum_subset Finset.subset_union_right
        (fun a _ ha => by rw [not_not.mp (mt mem_laurentSupport_iff.mpr ha), zero_mul])
    have hsubpq : ∑ a ∈ laurentSupport (p + q), (p + q).coeff a * L₂.coeff (m - a) =
        ∑ a ∈ S, (p + q).coeff a * L₂.coeff (m - a) :=
      Finset.sum_subset
        (show (p + q).coeff.support ⊆ p.coeff.support ∪ q.coeff.support from Finsupp.support_add)
        (fun a _ ha => by rw [not_not.mp (mt mem_laurentSupport_iff.mpr ha), zero_mul])
    rw [hsubpq, hsubp, hsubq, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a _
    have : (p + q).coeff a = p.coeff a + q.coeff a := rfl
    rw [this, add_mul]
  | C_mul_T a c =>
    have h1 : (LaurentPolynomial.C c * LaurentPolynomial.T a * L₂).coeff m =
        c * L₂.coeff (m - a) := by
      rw [mul_assoc, LaurentPolynomial.T_mul, ← LaurentPolynomial.smul_eq_C_mul]
      change c * (L₂ * LaurentPolynomial.T a).coeff m = c * L₂.coeff (m - a)
      rw [coeff_mul_T]
    rw [h1]
    by_cases hc : c = 0
    · simp [hc, laurentSupport]
    · have hsup : laurentSupport (LaurentPolynomial.C c * LaurentPolynomial.T a) = {a} :=
        LaurentPolynomial.support_coeff_C_mul_T_of_ne_zero hc a
      rw [hsup, Finset.sum_singleton, ← LaurentPolynomial.single_eq_C_mul_T]
      change c * L₂.coeff (m - a) = (Finsupp.single a c) a * L₂.coeff (m - a)
      simp

private lemma laurent_maxExp_mul {L₁ L₂ : LaurentPolynomial k} {e₁ e₂ : ℤ}
    (h₁ : L₁.coeff e₁ ≠ 0) (h₁0 : ∀ m : ℤ, e₁ < m → L₁.coeff m = 0)
    (h₂ : L₂.coeff e₂ ≠ 0) (h₂0 : ∀ m : ℤ, e₂ < m → L₂.coeff m = 0) :
    (L₁ * L₂).coeff (e₁ + e₂) ≠ 0 ∧ ∀ m : ℤ, e₁ + e₂ < m → (L₁ * L₂).coeff m = 0 := by
  refine ⟨?_, ?_⟩
  · rw [laurent_coeff_mul, Finset.sum_eq_single e₁]
    · rw [add_sub_cancel_left]
      exact mul_ne_zero h₁ h₂
    · intro a ha hne
      by_cases hgt : e₁ < a
      · rw [h₁0 a hgt, zero_mul]
      · rw [h₂0 (e₁ + e₂ - a) (by omega), mul_zero]
    · intro h; exact (h (mem_laurentSupport_iff.mpr h₁)).elim
  · intro m hm
    rw [laurent_coeff_mul]
    apply Finset.sum_eq_zero
    intro a _
    by_cases hgt : e₁ < a
    · rw [h₁0 a hgt, zero_mul]
    · rw [h₂0 (m - a) (by omega), mul_zero]

private lemma toLaurent_maxExp {p : Polynomial k} (hp : p ≠ 0) :
    p.toLaurent.coeff (p.natDegree : ℤ) ≠ 0 ∧
    ∀ m : ℤ, (p.natDegree : ℤ) < m → p.toLaurent.coeff m = 0 := by
  refine ⟨?_, ?_⟩
  · rw [coeff_toLaurent_apply, if_pos (Int.natCast_nonneg _), Int.toNat_natCast]
    exact Polynomial.leadingCoeff_ne_zero.mpr hp
  · intro m hm
    rw [coeff_toLaurent_apply]
    split_ifs with h0
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    · rfl

private lemma invert_toLaurent_maxExp {p : Polynomial k} {v : ℕ}
    (hv : p.coeff v ≠ 0) (hv0 : ∀ j < v, p.coeff j = 0) :
    (LaurentPolynomial.invert p.toLaurent).coeff (-(v : ℤ)) ≠ 0 ∧
    ∀ m : ℤ, -(v : ℤ) < m → (LaurentPolynomial.invert p.toLaurent).coeff m = 0 := by
  refine ⟨?_, ?_⟩
  · rw [coeff_invert_toLaurent, if_pos (by omega)]
    simpa using hv
  · intro m hm
    rw [coeff_invert_toLaurent]
    split_ifs with h0
    · exact hv0 (-m).toNat (by omega)
    · rfl

private lemma coeff_polynomialInChart (p : Polynomial (Polynomial k)) (n : ℕ) :
    PowerSeries.coeff n (polynomialInChart k p) = p.coeff n := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [map_add, hp, hq]
  | monomial m a =>
    rw [polynomialInChart, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, Polynomial.coeff_monomial]
    by_cases h : n = m
    · rw [if_pos h, if_pos h.symm, mul_one]
    · rw [if_neg h, if_neg (Ne.symm h), mul_zero]

private lemma polynomialInChart_injective : Function.Injective (polynomialInChart k) := by
  intro p q h
  ext n j
  have hn := congrArg (PowerSeries.coeff n) h
  rw [coeff_polynomialInChart, coeff_polynomialInChart] at hn
  exact congrArg (fun r : Polynomial k => r.coeff j) hn

private noncomputable def revWeightedPoly (d D : ℕ) (p : Polynomial (Polynomial k)) :
    Polynomial (Polynomial k) :=
  ∑ n ∈ Finset.range (D + 1),
    Polynomial.monomial n
      (∑ j ∈ Finset.range (D + 1),
        if d * n + j ≤ D then
          Polynomial.monomial (D - d * n - j) ((p.coeff n).coeff j)
        else 0)

private lemma stdTransition_polynomialInChart_rev (d D : ℕ) (hd : 1 ≤ d)
    (p : Polynomial (Polynomial k))
    (hp : ∀ n j : ℕ, D < d * n + j → (p.coeff n).coeff j = 0) :
    PowerSeries.C (LaurentPolynomial.T (D : ℤ)) *
        stdTransition k (-(d : ℤ)) (toOverlap k (polynomialInChart k p)) =
      toOverlap k (polynomialInChart k (revWeightedPoly d D p)) := by
  ext n e
  rw [PowerSeries.coeff_C_mul, coeff_stdTransition, coeff_toOverlap, coeff_toOverlap,
    coeff_polynomialInChart, coeff_polynomialInChart,
    LaurentPolynomial.T_mul (D : ℤ), mul_assoc, ← LaurentPolynomial.T_add,
    coeff_mul_T, coeff_invert_toLaurent, coeff_toLaurent_apply]
  have hrev_coeff : ∀ j : ℕ, ((revWeightedPoly d D p).coeff n).coeff j =
      if d * n + j ≤ D then (p.coeff n).coeff (D - d * n - j) else 0 := by
    intro j
    simp only [revWeightedPoly, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
    by_cases hn : n ≤ D
    · rw [Finset.sum_eq_single n]
      · rw [if_pos rfl, Polynomial.finsetSum_coeff]
        by_cases hle : d * n + j ≤ D
        · rw [if_pos hle, Finset.sum_eq_single (D - d * n - j)]
          · have hsub : d * n + (D - d * n - j) ≤ D := by omega
            have hjj : D - d * n - (D - d * n - j) = j := by omega
            simp [hsub, hjj]
          · intro i _ hne
            split_ifs with hi
            · rw [Polynomial.coeff_monomial, if_neg (by omega)]
            · simp
          · intro hmem
            exact absurd (Finset.mem_range.mpr (by omega)) hmem
        · rw [if_neg hle]
          apply Finset.sum_eq_zero
          intro i _
          split_ifs with hi
          · rw [Polynomial.coeff_monomial, if_neg (by omega)]
          · simp
      · intro m _ hne; simp [hne]
      · intro hmem; exact absurd (Finset.mem_range.mpr (by omega)) hmem
    · have hgt : ¬ d * n + j ≤ D := by nlinarith
      rw [if_neg hgt]
      apply Finset.sum_eq_zero
      intro m hm
      rw [Finset.mem_range] at hm
      rw [if_neg (show m ≠ n by omega), Polynomial.coeff_zero]
  by_cases he : 0 ≤ e
  · rw [if_pos he, hrev_coeff]
    have hdn_le : (d : ℤ) * (n : ℤ) = ((d * n : ℕ) : ℤ) := by push_cast; rfl
    have hshift : (e - ((n : ℤ) * -(d : ℤ) + (D : ℤ)) ≤ 0) ↔ d * n + e.toNat ≤ D := by
      have h1 : (e.toNat : ℤ) = e := Int.toNat_of_nonneg he
      have h2 : (n : ℤ) * -(d : ℤ) = -((d * n : ℕ) : ℤ) := by push_cast; ring
      rw [h2]
      constructor <;> intro h <;> omega
    have h2 : (n : ℤ) * -(d : ℤ) = -((d * n : ℕ) : ℤ) := by push_cast; ring
    by_cases hle : d * n + e.toNat ≤ D
    · rw [if_pos (hshift.mpr hle), if_pos hle, h2]
      congr 1; omega
    · rw [if_neg (mt hshift.mp hle), if_neg hle]
  · rw [if_neg he]
    have h2 : (n : ℤ) * -(d : ℤ) = -((d * n : ℕ) : ℤ) := by push_cast; ring
    split_ifs with hle
    · apply hp
      rw [h2] at hle
      omega
    · rfl

private lemma exists_ne_zero_ker_of_card_lt {α β : Type*} [Fintype α] [Fintype β]
    (L : (α → k) →ₗ[k] (β → k)) (hcard : Fintype.card β < Fintype.card α) :
    ∃ v : α → k, v ≠ 0 ∧ L v = 0 := by
  classical
  induction hn : Fintype.card β generalizing α β with
  | zero =>
    have hβ : IsEmpty β := Fintype.card_eq_zero_iff.mp hn
    rcases Fintype.card_pos_iff.mp (show 0 < Fintype.card α by omega) with ⟨a₀⟩
    refine ⟨fun a => if a = a₀ then (1 : k) else 0, ?_, ?_⟩
    · intro h
      have h1 : (1 : k) = 0 := by simpa only [↓reduceIte, Pi.zero_apply] using congrFun h a₀
      exact one_ne_zero h1
    · ext b; exact (hβ.false b).elim
  | succ m ih =>
    rcases Fintype.card_pos_iff.mp (show 0 < Fintype.card β by omega) with ⟨b₀⟩
    have hcβ : Fintype.card { b : β // b ≠ b₀ } = m := by
      have h1 := Fintype.card_subtype_compl (fun b : β => b = b₀)
      rw [Fintype.card_subtype_eq, hn] at h1
      exact h1
    by_cases hall : ∀ v : α → k, L v b₀ = 0
    · let L' : (α → k) →ₗ[k] ({ b : β // b ≠ b₀ } → k) :=
        { toFun := fun v b => L v b.1
          map_add' := fun u v => by ext b; simp
          map_smul' := fun c v => by ext b; simp }
      rcases ih L' (by omega) hcβ with ⟨v, hv, hLv⟩
      refine ⟨v, hv, ?_⟩
      ext b
      by_cases hb : b = b₀
      · subst hb; exact hall v
      · exact congrFun hLv ⟨b, hb⟩
    · push Not at hall
      rcases hall with ⟨v₀, hv₀⟩
      have hex : ∃ a₀ : α, L (fun a => if a = a₀ then (1 : k) else 0) b₀ ≠ 0 := by
        by_contra h0; push Not at h0; apply hv₀
        have hv_eq : v₀ = ∑ a₀ : α, v₀ a₀ • (fun a : α => if a = a₀ then (1 : k) else 0) := by
          ext a; simp
        rw [hv_eq, map_sum, Finset.sum_apply]
        exact Finset.sum_eq_zero (fun a₀ _ => by simp [h0 a₀])
      rcases hex with ⟨a₀, ha₀⟩
      let e₀ : α → k := fun a => if a = a₀ then (1 : k) else 0
      let extVec : ({ a : α // a ≠ a₀ } → k) →ₗ[k] (α → k) :=
        { toFun := fun w a => if h : a = a₀ then 0 else w ⟨a, h⟩
          map_add' := fun w₁ w₂ => by
            ext a; by_cases h : a = a₀ <;> simp [h]
          map_smul' := fun c w => by
            ext a; by_cases h : a = a₀ <;> simp [h] }
      let proj : ({ a : α // a ≠ a₀ } → k) →ₗ[k] (α → k) :=
        { toFun := fun w => extVec w - ((L (extVec w) b₀) * (L e₀ b₀)⁻¹) • e₀
          map_add' := fun w₁ w₂ => by ext a; simp [add_mul]; ring
          map_smul' := fun c w => by ext a; simp; ring }
      let L' : ({ a : α // a ≠ a₀ } → k) →ₗ[k] ({ b : β // b ≠ b₀ } → k) :=
        { toFun := fun w b => L (proj w) b.1
          map_add' := fun w₁ w₂ => by ext b; simp
          map_smul' := fun c w => by ext b; simp }
      have hcα : Fintype.card { a : α // a ≠ a₀ } = Fintype.card α - 1 := by
        have h1 := Fintype.card_subtype_compl (fun a : α => a = a₀)
        rwa [Fintype.card_subtype_eq] at h1
      rcases ih L' (by omega) hcβ with ⟨w, hw, hLw⟩
      refine ⟨proj w, ?_, ?_⟩
      · intro hz; apply hw; ext ⟨a, ha⟩
        simpa [proj, extVec, e₀, ha] using congrFun hz a
      · ext b
        by_cases hb : b = b₀
        · subst hb
          change L (extVec w - (L (extVec w) b * (L e₀ b)⁻¹) • e₀) b = 0
          rw [map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
            inv_mul_cancel_right₀ ha₀, sub_self]
        · exact congrFun hLw ⟨b, hb⟩

private lemma weighted_triangle_card_lt (d C₀ : ℕ) (hd : 1 ≤ d) :
    let D := 4 * C₀ + 4 * d
    let S := D + C₀
    let idx (M : ℕ) := (Finset.range (M + 1) ×ˢ Finset.range (M + 1)).filter
      (fun p : ℕ × ℕ => d * p.1 + p.2 ≤ M)
    (idx S).card < 2 * (idx D).card := by
  intro D S idx
  have hsum : ∀ M : ℕ, (idx M).card = ∑ n ∈ Finset.range (M / d + 1), (M + 1 - d * n) := by
    intro M
    have heq : idx M = (Finset.range (M / d + 1)).biUnion
        (fun n => (Finset.range (M + 1 - d * n)).map
          ⟨fun j => (n, j), fun _ _ h => (Prod.mk.inj h).2⟩) := by
      ext ⟨n, j⟩
      simp only [idx, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
        Finset.mem_biUnion, Finset.mem_map]
      constructor
      · rintro ⟨_, hle⟩
        have hnd : n ≤ M / d :=
          (Nat.le_div_iff_mul_le (by omega)).mpr
            (by rw [mul_comm]; exact le_trans (Nat.le_add_right _ _) hle)
        exact ⟨n, Nat.lt_succ_of_le hnd, j, by omega, rfl⟩
      · rintro ⟨n', hn', j', hj', hpair⟩
        rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
        have hnd' : n' * d ≤ M :=
          (Nat.le_div_iff_mul_le (by omega)).mp (Nat.le_of_lt_succ hn')
        have hmul : d * n' ≤ M := by rwa [mul_comm]
        exact ⟨⟨by nlinarith, by omega⟩, by omega⟩
    rw [heq, Finset.card_biUnion]
    · apply Finset.sum_congr rfl; intro n _; simp
    · intro n₁ _ n₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro p hp₁ hp₂
      simp only [Finset.mem_map] at hp₁ hp₂
      rcases hp₁ with ⟨_, _, rfl⟩
      rcases hp₂ with ⟨_, _, h⟩
      exact hne (Prod.mk.inj h).1.symm
  have hbounds : ∀ M : ℕ,
      (M + 1) * (M + 1) ≤ 2 * d * (idx M).card ∧
      2 * d * (idx M).card ≤ (M + d + 1) * (M + d + 1) := by
    intro M
    let Q := M / d
    let R := M % d
    have hdiv : d * Q + R = M := Nat.div_add_mod M d
    have hR : R < d := Nat.mod_lt M (by omega)
    have h2 : 2 * (idx M).card = (Q + 1) * (2 * (M + 1) - d * Q) := by
      rw [hsum]
      have hterm : ∀ n ∈ Finset.range (Q + 1), M + 1 - d * n = (R + 1) + d * (Q - n) := by
        intro n hn
        rw [Finset.mem_range] at hn
        have hle : d * n ≤ d * Q := Nat.mul_le_mul_left d (by omega)
        have hsub : d * (Q - n) = d * Q - d * n := Nat.mul_sub_left_distrib d Q n
        omega
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_range, smul_eq_mul, ← Finset.mul_sum]
      have hrev : ∑ n ∈ Finset.range (Q + 1), (Q - n) = ∑ n ∈ Finset.range (Q + 1), n :=
        Finset.sum_range_reflect (fun x => x) (Q + 1)
      have hgauss : ∀ q : ℕ, 2 * ∑ n ∈ Finset.range (q + 1), n = q * (q + 1) := by
        intro q
        induction q with
        | zero => simp
        | succ m ih =>
          rw [Finset.sum_range_succ, mul_add, ih]; ring
      rw [hrev, mul_add, show 2 * (d * ∑ n ∈ Finset.range (Q + 1), n) =
        d * (2 * ∑ n ∈ Finset.range (Q + 1), n) by ring, hgauss Q]
      have hsub2 : 2 * (M + 1) - d * Q = 2 * (R + 1) + d * Q := by omega
      rw [hsub2]; ring
    have heq2d : 2 * d * (idx M).card = (d * Q + d) * (d * Q + 2 * R + 2) := by
      have h1 : 2 * d * (idx M).card = d * (2 * (idx M).card) := by ring
      have hsub2 : 2 * (M + 1) - d * Q = d * Q + 2 * R + 2 := by omega
      rw [h1, h2, hsub2]; ring
    rw [heq2d]
    constructor
    · have : M + 1 = d * Q + R + 1 := by omega
      rw [this]; nlinarith
    · have : M + d + 1 = d * Q + R + d + 1 := by omega
      rw [this]; nlinarith
  have hD := (hbounds D).1
  have hS := (hbounds S).2
  have hcmp : (S + d + 1) * (S + d + 1) < 2 * ((D + 1) * (D + 1)) := by
    simp only [S, D]; nlinarith
  nlinarith

/-- **Weighted standard thickenings theorem (resolving Question 1 at `d = 1`).**
For every field `k` and every integer `d ≥ 1`, the standard transition `φ(x) = x^{-1}`,
`φ(t) = t x^{-d}` is an involutive `k`-algebra automorphism of `k[x, x^{-1}][[t]]` whose global
formal functions are precisely the constants `k` and whose formal-rational functions are
precisely the rational functions `k(x, t)`. -/
theorem standard_thickening_rational (k : Type*) [Field k] (d : ℕ) (hd : 1 ≤ d) :
    ∃ φ : Overlap k ≃ₐ[k] Overlap k,
      φ (coordinateX k) = inverseX k ∧
      φ PowerSeries.X = PowerSeries.X * PowerSeries.C (LaurentPolynomial.T (-(d : ℤ))) ∧
      (∀ S : Overlap k, φ (φ S) = S) ∧
      (∀ f : Chart k,
        IsGlobalRegular k φ f ↔ ∃ c : k, f = algebraMap k (Chart k) c) ∧
      (∀ f g : Chart k, g ≠ 0 → (Compatible k φ f g ↔ IsRational k f g)) := by
  let φ := stdTransition k (-(d : ℤ))
  refine ⟨φ, stdTransition_coordinateX (-(d : ℤ)), stdTransition_X (-(d : ℤ)),
    stdTransition_symm (-(d : ℤ)), ?_, ?_⟩
  · intro f
    constructor
    · rintro ⟨f', hf'⟩
      refine ⟨(PowerSeries.coeff 0 f).coeff 0, ?_⟩
      ext n j
      have hn := congrArg (fun S => (PowerSeries.coeff n S).coeff (-(j : ℤ) - (n : ℤ) * (d : ℤ)))
        hf'
      simp only [φ, coeff_stdTransition, coeff_toOverlap, coeff_mul_T,
        coeff_invert_toLaurent, coeff_toLaurent_apply] at hn
      have hsub : -(j : ℤ) - (n : ℤ) * (d : ℤ) - (n : ℤ) * -(d : ℤ) = -(j : ℤ) := by ring
      rw [hsub, if_pos (by omega), show (- -(j : ℤ)).toNat = j by omega] at hn
      by_cases h0 : n = 0 ∧ j = 0
      · rcases h0 with ⟨rfl, rfl⟩
        simp [algebraMap_chart_apply]
      · have hneg : ¬ (0 ≤ -(j : ℤ) - (n : ℤ) * (d : ℤ)) := by
          have hd' : (1 : ℤ) ≤ (d : ℤ) := by exact_mod_cast hd
          rcases (show 1 ≤ n ∨ 0 < j by omega) with hn' | hj'
          · have hn'' : (1 : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn'
            have : (1 : ℤ) ≤ (n : ℤ) * (d : ℤ) :=
              one_le_mul_of_one_le_of_one_le hn'' hd'
            omega
          · have : (0 : ℤ) ≤ (n : ℤ) * (d : ℤ) := by positivity
            omega
        rw [if_neg hneg] at hn
        rw [hn, algebraMap_chart_apply, PowerSeries.coeff_C]
        split_ifs with hn0
        · subst hn0
          rw [Polynomial.coeff_C, if_neg (by omega)]
        · simp
    · rintro ⟨c, rfl⟩
      refine ⟨algebraMap k (Chart k) c, ?_⟩
      rw [toOverlap_algebraMap, AlgEquiv.commutes]
  · intro f g hg
    constructor
    · rintro ⟨f', g', hg', hcompat⟩
      rcases firstTIndex_spec hg with ⟨b, hgb, hgb0⟩
      rcases firstTIndex_spec hg' with ⟨b', hgb', hgb'0⟩
      let δ : ℕ := (PowerSeries.coeff b g).natDegree
      let δ' : ℕ := (PowerSeries.coeff b' g').natDegree
      let C₀ : ℕ := d * b + δ + δ'
      let D : ℕ := 4 * C₀ + 4 * d
      let S : ℕ := D + C₀
      let idx (M : ℕ) : Finset (ℕ × ℕ) :=
        (Finset.range (M + 1) ×ˢ Finset.range (M + 1)).filter
          (fun p : ℕ × ℕ => d * p.1 + p.2 ≤ M)
      let embedPoly : (idx D → k) →ₗ[k] Polynomial (Polynomial k) :=
        { toFun := fun v =>
            ∑ x : idx D, Polynomial.monomial x.1.1 (Polynomial.monomial x.1.2 (v x))
          map_add' := fun v₁ v₂ => by
            simp [map_add (Polynomial.monomial _), Finset.sum_add_distrib]
          map_smul' := fun c v => by
            simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum]
            apply Finset.sum_congr rfl
            intro x _
            change Polynomial.monomial x.1.1 (Polynomial.monomial x.1.2 (c • v x)) = _
            rw [← Polynomial.smul_monomial, ← Polynomial.smul_monomial] }
      have hembed_coeff : ∀ (v : idx D → k) (n j : ℕ),
          ((embedPoly v).coeff n).coeff j =
            if h : (n, j) ∈ idx D then v ⟨(n, j), h⟩ else 0 := by
        intro v n j
        change ((∑ x : idx D,
          Polynomial.monomial x.1.1 (Polynomial.monomial x.1.2 (v x))).coeff n).coeff j = _
        simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
        by_cases h : (n, j) ∈ idx D
        · rw [dif_pos h, Finset.sum_eq_single (⟨(n, j), h⟩ : idx D)]
          · simp
          · intro x _ hne
            by_cases h1 : x.1.1 = n
            · rw [if_pos h1, Polynomial.coeff_monomial, if_neg]
              intro h2; apply hne; apply Subtype.ext; exact Prod.ext h1 h2
            · simp [h1]
          · intro hm; exact (hm (Finset.mem_univ _)).elim
        · rw [dif_neg h]
          apply Finset.sum_eq_zero
          intro x _
          by_cases h1 : x.1.1 = n
          · rw [if_pos h1, Polynomial.coeff_monomial, if_neg]
            intro h2; apply h
            have hx := x.2
            rwa [← h1, ← h2]
          · simp [h1]
      let evalMap : (Sum (idx D) (idx D) → k) →ₗ[k] (idx S → k) :=
        { toFun := fun w y =>
            (PowerSeries.coeff y.1.1
              (f * polynomialInChart k (embedPoly (w ∘ Sum.inr)) -
                polynomialInChart k (embedPoly (w ∘ Sum.inl)) * g)).coeff y.1.2
          map_add' := fun w₁ w₂ => by
            ext y
            have hl : (w₁ + w₂) ∘ Sum.inl = w₁ ∘ Sum.inl + w₂ ∘ Sum.inl := rfl
            have hr : (w₁ + w₂) ∘ Sum.inr = w₁ ∘ Sum.inr + w₂ ∘ Sum.inr := rfl
            rw [hl, hr, map_add, map_add, map_add, map_add, mul_add, add_mul]
            simp only [Pi.add_apply, map_sub, map_add, Polynomial.coeff_sub, Polynomial.coeff_add]
            ring
          map_smul' := fun c w => by
            ext y
            have hchart_smul : ∀ (r : k) (P : Polynomial (Polynomial k)),
                polynomialInChart k (r • P) = algebraMap k (Chart k) r * polynomialInChart k P := by
              intro r P
              induction P using Polynomial.induction_on' with
              | add P₁ P₂ h₁ h₂ => simp [smul_add, map_add, mul_add, h₁, h₂]
              | monomial m A =>
                rw [Polynomial.smul_monomial]
                simp only [polynomialInChart, Polynomial.coe_eval₂RingHom,
                  Polynomial.eval₂_monomial, algebraMap_chart_apply, ← mul_assoc, ← map_mul,
                  Polynomial.smul_eq_C_mul]
            have hcoeff_smul : ∀ (r : k) (Z : Chart k) (n j : ℕ),
                (PowerSeries.coeff n (algebraMap k (Chart k) r * Z)).coeff j =
                  r * (PowerSeries.coeff n Z).coeff j := by
              intro r Z n j
              simp [algebraMap_chart_apply, PowerSeries.coeff_C_mul]
            have hl : (c • w) ∘ Sum.inl = c • (w ∘ Sum.inl) := rfl
            have hr : (c • w) ∘ Sum.inr = c • (w ∘ Sum.inr) := rfl
            rw [hl, hr, LinearMap.map_smul, LinearMap.map_smul, hchart_smul, hchart_smul]
            simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, map_sub, Polynomial.coeff_sub]
            rw [show f * (algebraMap k (Chart k) c *
                polynomialInChart k (embedPoly (w ∘ Sum.inr))) =
              algebraMap k (Chart k) c *
                (f * polynomialInChart k (embedPoly (w ∘ Sum.inr))) by ring,
              mul_assoc (algebraMap k (Chart k) c), hcoeff_smul, hcoeff_smul]
            ring }
      have hcard : (idx S).card < 2 * (idx D).card := weighted_triangle_card_lt d C₀ hd
      have hcard' : Fintype.card (idx S) < Fintype.card (Sum (idx D) (idx D)) := by
        simp only [Fintype.card_sum, Fintype.card_coe]; omega
      rcases exists_ne_zero_ker_of_card_lt evalMap hcard' with ⟨w, hw_ne, hker⟩
      let vp : idx D → k := w ∘ Sum.inl
      let vq : idx D → k := w ∘ Sum.inr
      have hne0 : (vp, vq) ≠ 0 := by
        intro hz
        apply hw_ne; ext s
        cases s with
        | inl x => exact congrFun (congrArg Prod.fst hz) x
        | inr x => exact congrFun (congrArg Prod.snd hz) x
      let p := embedPoly vp
      let q := embedPoly vq
      have hp_deg : ∀ n j : ℕ, D < d * n + j → (p.coeff n).coeff j = 0 := by
        intro n j hgt
        rw [hembed_coeff, dif_neg]
        simp only [idx, Finset.mem_filter]; intro ⟨_, hle⟩; omega
      have hq_deg : ∀ n j : ℕ, D < d * n + j → (q.coeff n).coeff j = 0 := by
        intro n j hgt
        rw [hembed_coeff, dif_neg]
        simp only [idx, Finset.mem_filter]; intro ⟨_, hle⟩; omega
      let H : Chart k := f * polynomialInChart k q - polynomialInChart k p * g
      have hH_eq : H = 0 := by
        by_contra hHne
        rcases firstTIndex_spec hHne with ⟨N, hHN, hHN0⟩
        rcases firstXIndex_spec hHN with ⟨v, hHNv, hHNv0⟩
        have hNv_gt : S < d * N + v := by
          by_contra hle
          push Not at hle
          have hmem : (N, v) ∈ idx S := by
            simp only [idx, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
            exact ⟨⟨by nlinarith, by omega⟩, hle⟩
          have hz := congrFun hker ⟨(N, v), hmem⟩
          exact hHNv hz
        let p' := revWeightedPoly d D p
        let q' := revWeightedPoly d D q
        let H' : Chart k := f' * polynomialInChart k q' - polynomialInChart k p' * g'
        have hp' : PowerSeries.C (LaurentPolynomial.T (D : ℤ)) *
            φ (toOverlap k (polynomialInChart k p)) =
            toOverlap k (polynomialInChart k p') :=
          stdTransition_polynomialInChart_rev d D hd p hp_deg
        have hq' : PowerSeries.C (LaurentPolynomial.T (D : ℤ)) *
            φ (toOverlap k (polynomialInChart k q)) =
            toOverlap k (polynomialInChart k q') :=
          stdTransition_polynomialInChart_rev d D hd q hq_deg
        have hmaster : toOverlap k g' *
            (PowerSeries.C (LaurentPolynomial.T (D : ℤ)) * φ (toOverlap k H)) =
            φ (toOverlap k g) * toOverlap k H' := by
          simp only [H, H', map_sub, map_mul]
          calc toOverlap k g' * (PowerSeries.C (LaurentPolynomial.T (D : ℤ)) *
                (φ (toOverlap k f) * φ (toOverlap k (polynomialInChart k q)) -
                  φ (toOverlap k (polynomialInChart k p)) * φ (toOverlap k g)))
              = (φ (toOverlap k f) * toOverlap k g') *
                  (PowerSeries.C (LaurentPolynomial.T (D : ℤ)) *
                    φ (toOverlap k (polynomialInChart k q))) -
                toOverlap k g' *
                  (PowerSeries.C (LaurentPolynomial.T (D : ℤ)) *
                    φ (toOverlap k (polynomialInChart k p))) * φ (toOverlap k g) := by ring
            _ = (toOverlap k f' * φ (toOverlap k g)) * toOverlap k (polynomialInChart k q') -
                toOverlap k g' * toOverlap k (polynomialInChart k p') * φ (toOverlap k g) := by
                rw [hcompat, hp', hq']
            _ = φ (toOverlap k g) *
                (toOverlap k f' * toOverlap k (polynomialInChart k q') -
                  toOverlap k (polynomialInChart k p') * toOverlap k g') := by ring
        have hφH_coeff : ∀ r : ℕ,
            PowerSeries.coeff r
              (PowerSeries.C (LaurentPolynomial.T (D : ℤ)) * φ (toOverlap k H)) =
            LaurentPolynomial.invert (PowerSeries.coeff r H).toLaurent *
              LaurentPolynomial.T ((D : ℤ) - (d : ℤ) * (r : ℤ)) := by
          intro r
          rw [PowerSeries.coeff_C_mul, coeff_stdTransition, coeff_toOverlap,
            LaurentPolynomial.T_mul (D : ℤ), mul_assoc, ← LaurentPolynomial.T_add]
          congr 2; ring
        have hφH_N : PowerSeries.coeff N
            (PowerSeries.C (LaurentPolynomial.T (D : ℤ)) * φ (toOverlap k H)) ≠ 0 := by
          rw [hφH_coeff]
          intro hz
          have h1 := congrArg (fun L => L.coeff ((D : ℤ) - (d : ℤ) * (N : ℤ) - (v : ℤ))) hz
          rw [coeff_mul_T] at h1
          have hsub : (D : ℤ) - (d : ℤ) * (N : ℤ) - (v : ℤ) -
              ((D : ℤ) - (d : ℤ) * (N : ℤ)) = -(v : ℤ) := by ring
          rw [hsub, coeff_invert_toLaurent, if_pos (by omega)] at h1
          exact hHNv (by simpa using h1)
        have hφH_lt : ∀ r < N, PowerSeries.coeff r
            (PowerSeries.C (LaurentPolynomial.T (D : ℤ)) * φ (toOverlap k H)) = 0 := by
          intro r hr
          rw [hφH_coeff, hHN0 r hr, map_zero, map_zero, zero_mul]
        have hg'_b' : PowerSeries.coeff b' (toOverlap k g') ≠ 0 := by
          rw [coeff_toOverlap]; exact Polynomial.toLaurent_ne_zero.mpr hgb'
        have hg'_lt : ∀ r < b', PowerSeries.coeff r (toOverlap k g') = 0 := by
          intro r hr; rw [coeff_toOverlap, hgb'0 r hr, map_zero]
        have hLHS := exists_first_coeff_mul hg'_b' hg'_lt hφH_N hφH_lt
        have hH'_ne : H' ≠ 0 := by
          intro hz
          rw [hz, map_zero, mul_zero] at hmaster
          exact hLHS.2.1 (by rw [hmaster]; simp)
        rcases firstTIndex_spec hH'_ne with ⟨N', hH'N', hH'N'0⟩
        have hφg_b : PowerSeries.coeff b (φ (toOverlap k g)) ≠ 0 := by
          rw [coeff_stdTransition, coeff_toOverlap]
          exact mul_ne_zero
            ((map_ne_zero_iff _ (LaurentPolynomial.invert).injective).mpr
              (Polynomial.toLaurent_ne_zero.mpr hgb))
            (LaurentPolynomial.isUnit_T _).ne_zero
        have hφg_lt : ∀ r < b, PowerSeries.coeff r (φ (toOverlap k g)) = 0 := by
          intro r hr; rw [coeff_stdTransition, coeff_toOverlap, hgb0 r hr]; simp
        have hH'_N' : PowerSeries.coeff N' (toOverlap k H') ≠ 0 := by
          rw [coeff_toOverlap]; exact Polynomial.toLaurent_ne_zero.mpr hH'N'
        have hH'_lt : ∀ r < N', PowerSeries.coeff r (toOverlap k H') = 0 := by
          intro r hr; rw [coeff_toOverlap, hH'N'0 r hr, map_zero]
        have hRHS := exists_first_coeff_mul hφg_b hφg_lt hH'_N' hH'_lt
        have hidx : b' + N = b + N' := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact hLHS.2.1 (by rw [hmaster]; exact hRHS.2.2 _ hlt)
          · exact hRHS.2.1 (by rw [← hmaster]; exact hLHS.2.2 _ hgt)
        have hlead : PowerSeries.coeff b' (toOverlap k g') *
            PowerSeries.coeff N
              (PowerSeries.C (LaurentPolynomial.T (D : ℤ)) * φ (toOverlap k H)) =
            PowerSeries.coeff b (φ (toOverlap k g)) *
              PowerSeries.coeff N' (toOverlap k H') := by
          rw [← hLHS.1, hmaster, hidx, hRHS.1]
        -- Compare maximum Laurent exponents of both sides of hlead.
        have hmax_g' := toLaurent_maxExp hgb'
        have hmax_H0 := invert_toLaurent_maxExp hHNv hHNv0
        let eH : ℤ := (D : ℤ) - (d : ℤ) * (N : ℤ) - (v : ℤ)
        have hmax_φH :
            (PowerSeries.coeff N
              (PowerSeries.C (LaurentPolynomial.T (D : ℤ)) * φ (toOverlap k H))).coeff eH ≠ 0 ∧
            ∀ m : ℤ, eH < m →
              (PowerSeries.coeff N
                (PowerSeries.C (LaurentPolynomial.T (D : ℤ)) *
                  φ (toOverlap k H))).coeff m = 0 := by
          rw [hφH_coeff]
          refine ⟨?_, ?_⟩
          · rw [coeff_mul_T, show eH - ((D : ℤ) - (d : ℤ) * (N : ℤ)) = -(v : ℤ) by
              simp [eH]]
            exact hmax_H0.1
          · intro m hm
            rw [coeff_mul_T]
            exact hmax_H0.2 _ (by simp only [eH] at hm; omega)
        rw [coeff_toOverlap] at hlead
        have hmax_L := laurent_maxExp_mul hmax_g'.1 hmax_g'.2 hmax_φH.1 hmax_φH.2
        -- Lower-bound the maximum Laurent exponent of RHS by -(d * b + δ) + natDeg(H'_{N'}).
        rcases firstXIndex_spec hgb with ⟨vg, hgbv, hgbv0⟩
        have hvg_le : vg ≤ δ := Polynomial.le_natDegree_of_ne_zero hgbv
        have hmax_g0 := invert_toLaurent_maxExp hgbv hgbv0
        let eg : ℤ := -((d : ℤ) * (b : ℤ)) - (vg : ℤ)
        have hmax_φg :
            (PowerSeries.coeff b (φ (toOverlap k g))).coeff eg ≠ 0 ∧
            ∀ m : ℤ, eg < m → (PowerSeries.coeff b (φ (toOverlap k g))).coeff m = 0 := by
          rw [coeff_stdTransition, coeff_toOverlap]
          refine ⟨?_, ?_⟩
          · rw [coeff_mul_T, show eg - (b : ℤ) * -(d : ℤ) = -(vg : ℤ) by simp [eg]; ring]
            exact hmax_g0.1
          · intro m hm
            rw [coeff_mul_T]
            exact hmax_g0.2 _ (by have : eg = -((d : ℤ) * (b : ℤ)) - (vg : ℤ) := rfl; linarith)
        have hmax_H' := toLaurent_maxExp hH'N'
        have hmax_R := laurent_maxExp_mul hmax_φg.1 hmax_φg.2 hmax_H'.1 hmax_H'.2
        rw [coeff_toOverlap] at hlead
        have heq_max : (δ' : ℤ) + eH = eg + ((PowerSeries.coeff N' H').natDegree : ℤ) := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact hmax_R.1 (by rw [← hlead]; exact hmax_L.2 _ hlt)
          · exact hmax_L.1 (by rw [hlead]; exact hmax_R.2 _ hgt)
        have hle_final : d * N + v ≤ S := by
          simp only [eH, eg, S, C₀] at heq_max ⊢
          omega
        omega
      have hfq : f * polynomialInChart k q = polynomialInChart k p * g :=
        sub_eq_zero.mp hH_eq
      have hq_ne : q ≠ 0 := by
        intro hq0
        have hp0 : p = 0 := by
          rw [hq0, map_zero, mul_zero] at hfq
          have hpg0 : polynomialInChart k p = 0 :=
            (mul_eq_zero.mp hfq.symm).resolve_right hg
          exact polynomialInChart_injective (by simpa using hpg0)
        apply hne0
        ext x
        · rcases x with ⟨⟨xn, xj⟩, hx⟩
          have h1 := hembed_coeff vp xn xj
          rw [dif_pos hx, show embedPoly vp = p from rfl, hp0] at h1
          simpa using h1.symm
        · rcases x with ⟨⟨xn, xj⟩, hx⟩
          have h1 := hembed_coeff vq xn xj
          rw [dif_pos hx, show embedPoly vq = q from rfl, hq0] at h1
          simpa using h1.symm
      exact ⟨p, q, hq_ne, hfq⟩
    · rintro ⟨p, q, hq, hfq⟩
      let Dp : ℕ := p.support.sup (fun n => d * n + (p.coeff n).natDegree)
      let Dq : ℕ := q.support.sup (fun n => d * n + (q.coeff n).natDegree)
      let D : ℕ := max Dp Dq
      have hpD : ∀ n j : ℕ, D < d * n + j → (p.coeff n).coeff j = 0 := by
        intro n j hgt
        by_cases hn : n ∈ p.support
        · have hle : d * n + (p.coeff n).natDegree ≤ D :=
            le_trans (Finset.le_sup (f := fun m => d * m + (p.coeff m).natDegree) hn)
              (le_max_left _ _)
          exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        · rw [Polynomial.notMem_support_iff.mp hn, Polynomial.coeff_zero]
      have hqD : ∀ n j : ℕ, D < d * n + j → (q.coeff n).coeff j = 0 := by
        intro n j hgt
        by_cases hn : n ∈ q.support
        · have hle : d * n + (q.coeff n).natDegree ≤ D :=
            le_trans (Finset.le_sup (f := fun m => d * m + (q.coeff m).natDegree) hn)
              (le_max_right _ _)
          exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        · rw [Polynomial.notMem_support_iff.mp hn, Polynomial.coeff_zero]
      have hp' := stdTransition_polynomialInChart_rev d D hd p hpD
      have hq' := stdTransition_polynomialInChart_rev d D hd q hqD
      let f' : Chart k := polynomialInChart k (revWeightedPoly d D p)
      let g' : Chart k := polynomialInChart k (revWeightedPoly d D q)
      have hg' : g' ≠ 0 := by
        intro hz
        have hqz : toOverlap k (polynomialInChart k q) = 0 := by
          have h1 : PowerSeries.C (LaurentPolynomial.T (D : ℤ)) *
              φ (toOverlap k (polynomialInChart k q)) = 0 := by
            rw [hq']; change toOverlap k g' = 0; rw [hz, map_zero]
          have hT_ne : (PowerSeries.C (LaurentPolynomial.T (D : ℤ)) : Overlap k) ≠ 0 := by
            intro hC
            have := congrArg PowerSeries.constantCoeff hC
            simp only [PowerSeries.constantCoeff_C, map_zero] at this
            exact (LaurentPolynomial.isUnit_T (D : ℤ)).ne_zero this
          have h2 : φ (toOverlap k (polynomialInChart k q)) = 0 :=
            (mul_eq_zero.mp h1).resolve_left hT_ne
          exact φ.injective (by simpa using h2)
        exact hq (polynomialInChart_injective (toOverlap_injective (by simpa using hqz)))
      refine ⟨f', g', hg', ?_⟩
      rw [← hp', ← hq']
      have hmap := congrArg (fun Z => φ (toOverlap k Z)) hfq
      simp only [map_mul] at hmap
      calc φ (toOverlap k f) *
            (PowerSeries.C (LaurentPolynomial.T (D : ℤ)) *
              φ (toOverlap k (polynomialInChart k q)))
          = PowerSeries.C (LaurentPolynomial.T (D : ℤ)) *
              (φ (toOverlap k f) * φ (toOverlap k (polynomialInChart k q))) := by ring
        _ = PowerSeries.C (LaurentPolynomial.T (D : ℤ)) *
              (φ (toOverlap k (polynomialInChart k p)) * φ (toOverlap k g)) := by rw [hmap]
        _ = PowerSeries.C (LaurentPolynomial.T (D : ℤ)) *
              φ (toOverlap k (polynomialInChart k p)) * φ (toOverlap k g) := by ring

end StandardRational

/-! ## Section 3: Weierstrass preparation, formal GAGA descent, and the `d ≤ 0` contrast -/

section FormalGAGA

variable {k : Type*} [Field k]

/-- **Formal Weierstrass preparation in `k[x][[t]]`.**
Every nonzero chart series `g ∈ k[x][[t]]` can be multiplied by a unit `u ∈ (k[x][[t]])ˣ` to the
form `t^r P`, where `P ∈ k[x][[t]]` has monic constant term of degree `d` and every `t`-coefficient
of `P` has `x`-degree at most `d`. -/
theorem weierstrass_preparation_chart (k : Type*) [Field k] (g : Chart k) (hg : g ≠ 0) :
    ∃ (u P : Chart k) (r d : ℕ),
      IsUnit u ∧
      u * g = PowerSeries.X ^ r * P ∧
      P ≠ 0 ∧
      (PowerSeries.constantCoeff P).Monic ∧
      (PowerSeries.constantCoeff P).natDegree = d ∧
      ∀ n : ℕ, (PowerSeries.coeff n P).natDegree ≤ d := by
  rcases firstTIndex_spec hg with ⟨r, hgr, hgr0⟩
  let g₁ : Chart k := PowerSeries.mk fun n => PowerSeries.coeff (n + r) g
  have hshift : g = PowerSeries.X ^ r * g₁ := by
    apply PowerSeries.ext; intro n
    rw [PowerSeries.coeff_X_pow_mul']
    split_ifs with hle
    · simp [g₁, Nat.sub_add_cancel hle]
    · exact hgr0 n (by omega)
  let g₀ : Polynomial k := PowerSeries.coeff r g
  have hg₁0 : PowerSeries.constantCoeff g₁ = g₀ := by
    simp [g₁, g₀]
  let c : k := g₀.leadingCoeff
  have hc : c ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hgr
  let g₀m : Polynomial k := Polynomial.C c⁻¹ * g₀
  have hmon : g₀m.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      show g₀.leadingCoeff = c from rfl, inv_mul_cancel₀ hc]
  let d : ℕ := g₀.natDegree
  have hdegm : g₀m.natDegree = d := by
    rw [Polynomial.natDegree_mul (Polynomial.C_ne_zero.mpr (inv_ne_zero hc)) hgr,
      Polynomial.natDegree_C, zero_add]
  -- Construct Weierstrass division X^d = q * g₁ + R with deg(R_n) < d for all n.
  let qrHist : ℕ → (ℕ → Polynomial k × Polynomial k) :=
    Nat.rec (fun _ => (0, 0)) fun m prev k' =>
      if k' < m then prev k'
      else if k' = m then
        let target : Polynomial k :=
          (if m = 0 then Polynomial.X ^ d else 0) -
            ∑ j ∈ Finset.range m, (prev j).1 * PowerSeries.coeff (m - j) g₁
        (Polynomial.C c⁻¹ * (target /ₘ g₀m), target %ₘ g₀m)
      else (0, 0)
  have hqrHist_lt : ∀ m k' : ℕ, k' < m → qrHist (m + 1) k' = qrHist m k' := by
    intro m k' hk
    change (if k' < m then qrHist m k' else _) = qrHist m k'
    exact if_pos hk
  have hqrHist_stable : ∀ j m : ℕ, j < m → qrHist m j = qrHist (j + 1) j := by
    intro j m hjm
    induction hjm with
    | refl => rfl
    | @step m' hjm' ih => exact (hqrHist_lt m' j hjm').trans ih
  let qr : ℕ → Polynomial k × Polynomial k := fun m => qrHist (m + 1) m
  have hqr_eq : ∀ m : ℕ,
      let target : Polynomial k :=
        (if m = 0 then Polynomial.X ^ d else 0) -
          ∑ j ∈ Finset.range m, (qr j).1 * PowerSeries.coeff (m - j) g₁
      qr m = (Polynomial.C c⁻¹ * (target /ₘ g₀m), target %ₘ g₀m) := by
    intro m
    have hsum :
        ∑ j ∈ Finset.range m, (qrHist m j).1 * PowerSeries.coeff (m - j) g₁ =
        ∑ j ∈ Finset.range m, (qr j).1 * PowerSeries.coeff (m - j) g₁ := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [hqrHist_stable j m (Finset.mem_range.mp hj)]
    change (if m < m then _ else if m = m then _ else _) = _
    rw [if_neg (lt_irrefl m), if_pos rfl]
    dsimp only
    rw [hsum]
  let u : Chart k := PowerSeries.mk fun n => (qr n).1
  let R : Chart k := PowerSeries.mk fun n => (qr n).2
  have hdiv : PowerSeries.C (Polynomial.X ^ d) = u * g₁ + R := by
    apply PowerSeries.ext; intro m
    rw [map_add, PowerSeries.coeff_mul, PowerSeries.coeff_mk]
    have hsplit :
        ∑ p ∈ antidiag m, PowerSeries.coeff p.1 u * PowerSeries.coeff p.2 g₁ =
        (qr m).1 * g₀ + ∑ j ∈ Finset.range m, (qr j).1 * PowerSeries.coeff (m - j) g₁ := by
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j => PowerSeries.coeff i u * PowerSeries.coeff j g₁),
        Finset.sum_range_succ, add_comm]
      congr 1
      · simp [u, PowerSeries.coeff_zero_eq_constantCoeff, hg₁0]
      · apply Finset.sum_congr rfl
        intro j _; simp [u]
    rw [hsplit]
    have hm := hqr_eq m
    dsimp only at hm
    set target : Polynomial k :=
      (if m = 0 then Polynomial.X ^ d else 0) -
        ∑ j ∈ Finset.range m, (qr j).1 * PowerSeries.coeff (m - j) g₁
    have hq : (qr m).1 = Polynomial.C c⁻¹ * (target /ₘ g₀m) := congrArg Prod.fst hm
    have hr' : (qr m).2 = target %ₘ g₀m := congrArg Prod.snd hm
    have hmod : (qr m).1 * g₀ + (qr m).2 = target := by
      rw [hq, hr',
        show Polynomial.C c⁻¹ * (target /ₘ g₀m) * g₀ = g₀m * (target /ₘ g₀m) by
          simp only [g₀m]; ring,
        add_comm, Polynomial.modByMonic_add_div target g₀m]
    have hrearr : (qr m).1 * g₀ +
        (∑ j ∈ Finset.range m, (qr j).1 * PowerSeries.coeff (m - j) g₁) + (qr m).2 =
        if m = 0 then Polynomial.X ^ d else 0 := by
      calc (qr m).1 * g₀ +
            (∑ j ∈ Finset.range m, (qr j).1 * PowerSeries.coeff (m - j) g₁) + (qr m).2
          = ((qr m).1 * g₀ + (qr m).2) +
              ∑ j ∈ Finset.range m, (qr j).1 * PowerSeries.coeff (m - j) g₁ := by ring
        _ = target + ∑ j ∈ Finset.range m, (qr j).1 * PowerSeries.coeff (m - j) g₁ := by
            rw [hmod]
        _ = if m = 0 then Polynomial.X ^ d else 0 := sub_add_cancel _ _
    rw [hrearr, PowerSeries.coeff_C]
  have hR_deg : ∀ m : ℕ, (PowerSeries.coeff m R).degree < (d : WithBot ℕ) := by
    intro m
    rw [PowerSeries.coeff_mk, congrArg Prod.snd (hqr_eq m), ← hdegm,
      ← Polynomial.degree_eq_natDegree hmon.ne_zero]
    exact Polynomial.degree_modByMonic_lt _ hmon
  have hu_unit : IsUnit u := by
    rw [PowerSeries.isUnit_iff_constantCoeff, ← PowerSeries.coeff_zero_eq_constantCoeff,
      PowerSeries.coeff_mk, congrArg Prod.fst (hqr_eq 0)]
    simp only [↓reduceIte, Finset.range_zero, Finset.sum_empty, sub_zero]
    have hdiv1 : Polynomial.X ^ d /ₘ g₀m = 1 := by
      have h1 := Polynomial.modByMonic_add_div (Polynomial.X ^ d) g₀m
      have hlt : (Polynomial.X ^ d %ₘ g₀m).degree < g₀m.degree :=
        Polynomial.degree_modByMonic_lt _ hmon
      have hq_ne : Polynomial.X ^ d /ₘ g₀m ≠ 0 := by
        intro hz
        rw [hz, mul_zero, add_zero] at h1
        rw [h1, Polynomial.degree_X_pow, Polynomial.degree_eq_natDegree hmon.ne_zero, hdegm] at hlt
        exact lt_irrefl _ hlt
      have hdeg_eq : (g₀m * (Polynomial.X ^ d /ₘ g₀m)).natDegree = d := by
        have heq : g₀m * (Polynomial.X ^ d /ₘ g₀m) =
            Polynomial.X ^ d - Polynomial.X ^ d %ₘ g₀m := eq_sub_of_add_eq' h1
        by_cases hmodz : Polynomial.X ^ d %ₘ g₀m = 0
        · rw [heq, hmodz, sub_zero, Polynomial.natDegree_X_pow]
        · have hlt' : (Polynomial.X ^ d %ₘ g₀m).natDegree <
              (Polynomial.X ^ d : Polynomial k).natDegree := by
            rw [Polynomial.degree_eq_natDegree hmodz,
              Polynomial.degree_eq_natDegree hmon.ne_zero, hdegm] at hlt
            simpa [Polynomial.natDegree_X_pow] using WithBot.coe_lt_coe.mp hlt
          rw [heq, Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt',
            Polynomial.natDegree_X_pow]
      rw [Polynomial.natDegree_mul hmon.ne_zero hq_ne, hdegm] at hdeg_eq
      have hdeg0 : (Polynomial.X ^ d /ₘ g₀m).natDegree = 0 := by omega
      rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0] at h1 ⊢
      have hlc : (Polynomial.X ^ d /ₘ g₀m).coeff 0 = 1 := by
        have htop := congrArg (fun p : Polynomial k => p.coeff d) h1
        have hmod0 : (Polynomial.X ^ d %ₘ g₀m).coeff d = 0 := by
          apply Polynomial.coeff_eq_zero_of_degree_lt
          simpa [Polynomial.degree_eq_natDegree hmon.ne_zero, hdegm] using hlt
        rw [Polynomial.coeff_add, hmod0, zero_add, mul_comm g₀m, Polynomial.coeff_C_mul,
          ← hdegm, show g₀m.coeff g₀m.natDegree = 1 from hmon.leadingCoeff, mul_one,
          hdegm, Polynomial.coeff_X_pow, if_pos rfl] at htop
        exact htop
      rw [hlc, map_one]
    rw [hdiv1, mul_one]
    exact (IsUnit.mk0 c⁻¹ (inv_ne_zero hc)).map Polynomial.C
  let P : Chart k := PowerSeries.C (Polynomial.X ^ d) - R
  have hP_eq : u * g₁ = P := eq_sub_of_add_eq hdiv.symm
  have hP0_mon : (PowerSeries.constantCoeff P).Monic := by
    have h0 : PowerSeries.constantCoeff P = Polynomial.X ^ d - PowerSeries.coeff 0 R := by
      simp [P, PowerSeries.coeff_zero_eq_constantCoeff]
    rw [h0]
    exact (Polynomial.monic_X_pow d).sub_of_left (by
      simpa [Polynomial.degree_X_pow] using hR_deg 0)
  have hP0_deg : (PowerSeries.constantCoeff P).natDegree = d := by
    have h0 : PowerSeries.constantCoeff P = Polynomial.X ^ d - PowerSeries.coeff 0 R := by
      simp [P, PowerSeries.coeff_zero_eq_constantCoeff]
    rw [h0]
    by_cases hR0 : PowerSeries.coeff 0 R = 0
    · simp [hR0]
    · have hlt0 : (PowerSeries.coeff 0 R).natDegree <
          (Polynomial.X ^ d : Polynomial k).natDegree := by
        have h := hR_deg 0
        rw [Polynomial.degree_eq_natDegree hR0] at h
        simpa [Polynomial.natDegree_X_pow] using WithBot.coe_lt_coe.mp h
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt0, Polynomial.natDegree_X_pow]
  have hP_ne : P ≠ 0 := by
    intro hz
    have := hP0_mon.ne_zero
    simp [hz] at this
  have hP_deg : ∀ n : ℕ, (PowerSeries.coeff n P).natDegree ≤ d := by
    intro n
    by_cases hn : n = 0
    · subst hn; rw [PowerSeries.coeff_zero_eq_constantCoeff, hP0_deg]
    · have hcn : PowerSeries.coeff n P = -PowerSeries.coeff n R := by
        simp only [P, map_sub, PowerSeries.coeff_C, if_neg hn, zero_sub]
      rw [hcn, Polynomial.natDegree_neg]
      by_cases hRn : PowerSeries.coeff n R = 0
      · simp [hRn]
      · have hlt := hR_deg n
        rw [Polynomial.degree_eq_natDegree hRn] at hlt
        exact le_of_lt (WithBot.coe_lt_coe.mp hlt)
  refine ⟨u, P, r, d, hu_unit, ?_, hP_ne, hP0_mon, hP0_deg, hP_deg⟩
  rw [hshift, ← mul_assoc, mul_comm u (PowerSeries.X ^ r), mul_assoc, hP_eq]

private noncomputable def negChartToOverlap : Chart k →+* Overlap k :=
  (PowerSeries.map (LaurentPolynomial.invert (R := k)).toRingHom).comp
    (toOverlap k)

private lemma coeff_negChartToOverlap (G : Chart k) (n : ℕ) :
    PowerSeries.coeff n (negChartToOverlap G) =
      LaurentPolynomial.invert (PowerSeries.coeff n G).toLaurent := by
  simp [negChartToOverlap, PowerSeries.coeff_map, coeff_toOverlap]

private lemma oneSided_iff_mem_negChart (S : Overlap k) :
    IsOneSided k S ↔ ∃ G : Chart k, negChartToOverlap G = S := by
  constructor
  · intro hS
    refine ⟨PowerSeries.mk fun n =>
      LaurentPolynomial.trunc (LaurentPolynomial.invert (PowerSeries.coeff n S)), ?_⟩
    ext n e
    rw [coeff_negChartToOverlap, PowerSeries.coeff_mk]
    have hsup : ∀ m : ℤ, m < 0 →
        (LaurentPolynomial.invert (PowerSeries.coeff n S)).coeff m = 0 := by
      intro m hm
      have hinv : (LaurentPolynomial.invert (PowerSeries.coeff n S)).coeff m =
          (PowerSeries.coeff n S).coeff (-m) := by
        generalize PowerSeries.coeff n S = L
        induction L using LaurentPolynomial.induction_on' with
        | add p q hp hq => simp [map_add, hp, hq]
        | C_mul_T a c =>
          rw [map_mul, LaurentPolynomial.invert_C, LaurentPolynomial.invert_T,
            ← LaurentPolynomial.single_eq_C_mul_T, ← LaurentPolynomial.single_eq_C_mul_T]
          change (Finsupp.single (-a) c) m = (Finsupp.single a c) (-m)
          simp only [Finsupp.single_apply]
          by_cases h : -a = m
          · rw [if_pos h, if_pos (by omega)]
          · rw [if_neg h, if_neg (by omega)]
      rw [hinv]
      exact hS n (-m) (by omega)
    have htr : (LaurentPolynomial.trunc
        (LaurentPolynomial.invert (PowerSeries.coeff n S))).toLaurent =
        LaurentPolynomial.invert (PowerSeries.coeff n S) := by
      generalize LaurentPolynomial.invert (PowerSeries.coeff n S) = M at hsup ⊢
      ext m
      rw [coeff_toLaurent_apply]
      have htrunc_coeff : ∀ j : ℕ, (LaurentPolynomial.trunc M).coeff j = M.coeff (j : ℤ) := by
        intro j
        clear hsup
        induction M using LaurentPolynomial.induction_on' with
        | add p q hp hq => simp [map_add, hp, hq]
        | C_mul_T a c =>
          rw [LaurentPolynomial.trunc_C_mul_T, ← LaurentPolynomial.single_eq_C_mul_T]
          change _ = (Finsupp.single a c) (j : ℤ)
          rw [Finsupp.single_apply]
          split_ifs with ha h1 h2
          · simp [show a.toNat = j by omega]
          · rw [Polynomial.coeff_monomial, if_neg (by omega)]
          · omega
          · simp
      split_ifs with hm
      · rw [htrunc_coeff, Int.toNat_of_nonneg hm]
      · exact (hsup m (by omega)).symm
    rw [htr, LaurentPolynomial.involutive_invert]
  · rintro ⟨G, rfl⟩ n e he
    rw [coeff_negChartToOverlap, coeff_invert_toLaurent, if_neg (by omega)]

private lemma isOneSided_mul {S₁ S₂ : Overlap k}
    (h₁ : IsOneSided k S₁) (h₂ : IsOneSided k S₂) : IsOneSided k (S₁ * S₂) := by
  rcases (oneSided_iff_mem_negChart S₁).mp h₁ with ⟨G₁, rfl⟩
  rcases (oneSided_iff_mem_negChart S₂).mp h₂ with ⟨G₂, rfl⟩
  exact (oneSided_iff_mem_negChart _).mpr ⟨G₁ * G₂, map_mul _ _ _⟩

private noncomputable def revXChart (d : ℕ) (Q : Chart k) : Chart k :=
  PowerSeries.mk fun n =>
    ∑ j ∈ Finset.range (d + 1), Polynomial.monomial (d - j) ((PowerSeries.coeff n Q).coeff j)

private lemma toOverlap_revXChart (d : ℕ) (Q : Chart k)
    (hQ : ∀ n : ℕ, (PowerSeries.coeff n Q).natDegree ≤ d) :
    toOverlap k (revXChart d Q) =
      PowerSeries.C (LaurentPolynomial.T (d : ℤ)) * negChartToOverlap Q := by
  ext n e
  rw [coeff_toOverlap, revXChart, PowerSeries.coeff_mk, PowerSeries.coeff_C_mul,
    coeff_negChartToOverlap, LaurentPolynomial.T_mul, coeff_mul_T, coeff_toLaurent_apply,
    coeff_invert_toLaurent]
  have hrc : ∀ i : ℕ,
      (∑ j ∈ Finset.range (d + 1),
        Polynomial.monomial (d - j) ((PowerSeries.coeff n Q).coeff j)).coeff i =
      if i ≤ d then (PowerSeries.coeff n Q).coeff (d - i) else 0 := by
    intro i
    rw [Polynomial.finsetSum_coeff]
    by_cases hi : i ≤ d
    · rw [if_pos hi, Finset.sum_eq_single (d - i)]
      · simp [show d - (d - i) = i by omega]
      · intro j hj hne
        rw [Finset.mem_range] at hj
        rw [Polynomial.coeff_monomial, if_neg (by omega)]
      · intro hm; exact absurd (Finset.mem_range.mpr (by omega)) hm
    · rw [if_neg hi]
      apply Finset.sum_eq_zero
      intro j _
      rw [Polynomial.coeff_monomial, if_neg (by omega)]
  by_cases he : 0 ≤ e
  · rw [if_pos he, hrc]
    by_cases hle : e.toNat ≤ d
    · rw [if_pos hle, if_pos (by omega)]
      congr 1; omega
    · rw [if_neg hle, if_neg (by omega)]
  · rw [if_neg he]
    split_ifs with hle
    · symm
      apply Polynomial.coeff_eq_zero_of_natDegree_lt
      have := hQ n; omega
    · rfl

private lemma natDegree_revXChart_le (d : ℕ) (Q : Chart k) (n : ℕ) :
    (PowerSeries.coeff n (revXChart d Q)).natDegree ≤ d := by
  rw [revXChart, PowerSeries.coeff_mk]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro j _
  exact le_trans (Polynomial.natDegree_monomial_le _) (Nat.sub_le d j)

/-- **Formal GAGA rationality and polynomial recurrence theorem.**
Let `φ` be a `k`-algebra automorphism of `k[x, x^{-1}][[t]]` carrying `k[x][[t]]` into the
nonpositive-`x` subring `k[x^{-1}][[t]]`. If `f, g ∈ k[x][[t]]` (`g ≠ 0`) are `φ`-compatible:
1. There exist `D ≥ 0` and `A₀, B₀ ∈ k[[t]][x]` of `x`-degree at most `D` with `B₀ ≠ 0` such
   that `f' B₀ = g' A₀` (for the partner fraction) and `φ(f) B₀ = φ(g) A₀`.
2. If moreover every negative-`x` coefficient series `negCoeffSeries (φ f) j` and
   `negCoeffSeries (φ g) j` comes from a polynomial `p_j, q_j ∈ k[t]`, then linear descent from
   `Frac(k[[t]])` to `Frac(k[t])` produces polynomials `a_i, b_i ∈ k[t]` (`0 ≤ i ≤ D`), not all
   `b_i` zero, satisfying `∑_{i ≤ D} b_i p_{J - i} = ∑_{i ≤ D} a_i q_{J - i}` for all `J ≥ D`. -/
theorem formal_gaga_polynomial_recurrence (k : Type*) [Field k]
    (φ : Overlap k ≃ₐ[k] Overlap k)
    (hφ : ∀ h : Chart k, IsOneSided k (φ (toOverlap k h)))
    (f g : Chart k) (hg : g ≠ 0) (hcompat : Compatible k φ f g) :
    (∃ (D : ℕ) (A₀ B₀ : Chart k),
      B₀ ≠ 0 ∧
      (∀ n : ℕ, (PowerSeries.coeff n A₀).natDegree ≤ D) ∧
      (∀ n : ℕ, (PowerSeries.coeff n B₀).natDegree ≤ D) ∧
      φ (toOverlap k f) * toOverlap k B₀ = φ (toOverlap k g) * toOverlap k A₀) ∧
    (∀ p q : ℕ → Polynomial k,
      (∀ j : ℕ, negCoeffSeries k (φ (toOverlap k f)) j = (p j : PowerSeries k)) →
      (∀ j : ℕ, negCoeffSeries k (φ (toOverlap k g)) j = (q j : PowerSeries k)) →
      ∃ (D : ℕ) (a b : ℕ → Polynomial k),
        (∃ i ≤ D, b i ≠ 0) ∧
        ∀ J : ℕ, D ≤ J →
          ∑ i ∈ Finset.range (D + 1), b i * p (J - i) =
            ∑ i ∈ Finset.range (D + 1), a i * q (J - i)) := by
  have hpart1 : ∃ (D : ℕ) (A₀ B₀ : Chart k),
      B₀ ≠ 0 ∧
      (∀ n : ℕ, (PowerSeries.coeff n A₀).natDegree ≤ D) ∧
      (∀ n : ℕ, (PowerSeries.coeff n B₀).natDegree ≤ D) ∧
      φ (toOverlap k f) * toOverlap k B₀ = φ (toOverlap k g) * toOverlap k A₀ := by
    rcases hcompat with ⟨f', g', hg', hfg⟩
    rcases weierstrass_preparation_chart k g' hg' with
      ⟨u', P', r', d', hu', hu'g', hP'ne, _, _, hP'deg⟩
    rcases (oneSided_iff_mem_negChart (φ (toOverlap k g))).mp (hφ g) with ⟨G, hG⟩
    have hφg_ne : φ (toOverlap k g) ≠ 0 := by
      intro hz
      apply hg
      exact toOverlap_injective (φ.injective (by simpa using hz))
    have hG_ne : G ≠ 0 := by
      intro hz; apply hφg_ne; rw [← hG, hz, map_zero]
    rcases weierstrass_preparation_chart k G hG_ne with
      ⟨u, Q, r, d, hu, huG, hQne, _, _, hQdeg⟩
    let Qrev : Chart k := revXChart d Q
    have hQrev_ov : toOverlap k Qrev =
        PowerSeries.C (LaurentPolynomial.T (d : ℤ)) * negChartToOverlap Q :=
      toOverlap_revXChart d Q hQdeg
    have hT_ne : ∀ e : ℤ, (PowerSeries.C (LaurentPolynomial.T e) : Overlap k) ≠ 0 := by
      intro e hz
      have := congrArg PowerSeries.constantCoeff hz
      simp only [PowerSeries.constantCoeff_C, map_zero] at this
      exact (LaurentPolynomial.isUnit_T e).ne_zero this
    have hQrev_ne : Qrev ≠ 0 := by
      intro hz
      have h1 : PowerSeries.C (LaurentPolynomial.T (d : ℤ)) * negChartToOverlap Q = 0 := by
        rw [← hQrev_ov, hz, map_zero]
      have h2 : negChartToOverlap Q = 0 := (mul_eq_zero.mp h1).resolve_left (hT_ne _)
      apply hQne
      ext n j
      have hn := congrArg (fun S => (PowerSeries.coeff n S).coeff (-(j : ℤ))) h2
      rw [coeff_negChartToOverlap, coeff_invert_toLaurent, if_pos (by omega)] at hn
      simpa using hn
    let D : ℕ := d' + d
    let B₀ : Chart k := PowerSeries.X ^ (r + r') * (P' * Qrev)
    have hX' : (PowerSeries.X : Overlap k) ^ r' * toOverlap k P' =
        toOverlap k u' * toOverlap k g' := by
      calc (PowerSeries.X : Overlap k) ^ r' * toOverlap k P'
          = toOverlap k (PowerSeries.X ^ r' * P') := by simp [toOverlap_X]
        _ = toOverlap k (u' * g') := by rw [hu'g']
        _ = toOverlap k u' * toOverlap k g' := map_mul _ _ _
    have hQeq : (PowerSeries.X : Overlap k) ^ r * negChartToOverlap Q =
        negChartToOverlap u * φ (toOverlap k g) := by
      have hmapX : negChartToOverlap (PowerSeries.X : Chart k) = PowerSeries.X := by
        simp [negChartToOverlap, toOverlap_X]
      calc (PowerSeries.X : Overlap k) ^ r * negChartToOverlap Q
          = negChartToOverlap (PowerSeries.X ^ r * Q) := by simp [hmapX]
        _ = negChartToOverlap (u * G) := by rw [huG]
        _ = negChartToOverlap u * φ (toOverlap k g) := by rw [map_mul, hG]
    let A₂ : Chart k := PowerSeries.X ^ r * (Qrev * u' * f')
    let T₂ : Overlap k := (PowerSeries.X : Overlap k) ^ r' *
      (toOverlap k P' * PowerSeries.C (LaurentPolynomial.T (d : ℤ)) *
        (negChartToOverlap u * φ (toOverlap k f)))
    have hA₂T₂ : toOverlap k A₂ = T₂ := by
      have hne : toOverlap k g' * φ (toOverlap k g) ≠ 0 :=
        mul_ne_zero (fun hz => hg' (toOverlap_injective (by simpa using hz))) hφg_ne
      apply mul_right_cancel₀ hne
      calc toOverlap k A₂ * (toOverlap k g' * φ (toOverlap k g))
          = (PowerSeries.X : Overlap k) ^ r * toOverlap k Qrev * toOverlap k u' *
              (toOverlap k f' * φ (toOverlap k g)) * toOverlap k g' := by
              simp only [A₂, map_mul, map_pow, toOverlap_X]; ring
        _ = PowerSeries.C (LaurentPolynomial.T (d : ℤ)) *
              ((PowerSeries.X : Overlap k) ^ r * negChartToOverlap Q) *
              (toOverlap k u' * toOverlap k g') *
              (φ (toOverlap k f) * toOverlap k g') := by
              rw [hfg, hQrev_ov]; ring
        _ = PowerSeries.C (LaurentPolynomial.T (d : ℤ)) *
              (negChartToOverlap u * φ (toOverlap k g)) *
              ((PowerSeries.X : Overlap k) ^ r' * toOverlap k P') *
              (φ (toOverlap k f) * toOverlap k g') := by
              rw [hQeq, hX']
        _ = T₂ * (toOverlap k g' * φ (toOverlap k g)) := by
              simp only [T₂]; ring
    have hA₂_deg : ∀ n : ℕ, (PowerSeries.coeff n A₂).natDegree ≤ D := by
      intro n
      have hne_oneSided : IsOneSided k (negChartToOverlap u * φ (toOverlap k f)) :=
        isOneSided_mul ((oneSided_iff_mem_negChart _).mpr ⟨u, rfl⟩) (hφ f)
      have hP'T_sup : ∀ m : ℕ, ∀ e : ℤ, (D : ℤ) < e →
          (PowerSeries.coeff m
            (toOverlap k P' * PowerSeries.C (LaurentPolynomial.T (d : ℤ)))).coeff e = 0 := by
        intro m e he
        rw [mul_comm, PowerSeries.coeff_C_mul, LaurentPolynomial.T_mul, coeff_mul_T,
          coeff_toOverlap, coeff_toLaurent_apply]
        split_ifs with h0
        · apply Polynomial.coeff_eq_zero_of_natDegree_lt
          have := hP'deg m; simp only [D] at he; omega
        · rfl
      have hT₂_sup : ∀ e : ℤ, (D : ℤ) < e → (PowerSeries.coeff n T₂).coeff e = 0 := by
        intro e he
        simp only [T₂]
        rw [PowerSeries.coeff_X_pow_mul']
        split_ifs with hle
        · rw [PowerSeries.coeff_mul, laurent_coeff_sum]
          apply Finset.sum_eq_zero
          intro p hp
          let L₁ := PowerSeries.coeff p.1
            (toOverlap k P' * PowerSeries.C (LaurentPolynomial.T (d : ℤ)))
          let L₂ := PowerSeries.coeff p.2 (negChartToOverlap u * φ (toOverlap k f))
          change (L₁ * L₂).coeff e = 0
          rw [laurent_coeff_mul]
          apply Finset.sum_eq_zero
          intro a _
          by_cases ha : (D : ℤ) < a
          · rw [show L₁.coeff a = 0 from hP'T_sup p.1 a ha, zero_mul]
          · rw [show L₂.coeff (e - a) = 0 from hne_oneSided p.2 (e - a) (by omega), mul_zero]
        · simp
      rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro j hj
      have hc := hT₂_sup (j : ℤ) (by exact_mod_cast hj)
      rw [← hA₂T₂, coeff_toOverlap, coeff_toLaurent_apply, if_pos (Int.natCast_nonneg j),
        Int.toNat_natCast] at hc
      exact hc
    have hB₀_ne : B₀ ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ PowerSeries.X_ne_zero) (mul_ne_zero hP'ne hQrev_ne)
    have hB₀_deg : ∀ n : ℕ, (PowerSeries.coeff n B₀).natDegree ≤ D := by
      intro n
      simp only [B₀]
      rw [PowerSeries.coeff_X_pow_mul']
      split_ifs with hle
      · rw [PowerSeries.coeff_mul]
        apply Polynomial.natDegree_sum_le_of_forall_le
        intro p _
        exact le_trans Polynomial.natDegree_mul_le
          (Nat.add_le_add (hP'deg p.1) (natDegree_revXChart_le d Q p.2))
      · simp
    have hrel : φ (toOverlap k f) * toOverlap k B₀ = φ (toOverlap k g) * toOverlap k A₂ := by
      rw [hA₂T₂]
      simp only [B₀, T₂, map_mul, map_pow, toOverlap_X, pow_add]
      rw [hQrev_ov]
      calc φ (toOverlap k f) *
            ((PowerSeries.X : Overlap k) ^ r * (PowerSeries.X : Overlap k) ^ r' *
              (toOverlap k P' *
                (PowerSeries.C (LaurentPolynomial.T (d : ℤ)) * negChartToOverlap Q)))
          = (PowerSeries.X : Overlap k) ^ r' * toOverlap k P' *
              PowerSeries.C (LaurentPolynomial.T (d : ℤ)) *
              ((PowerSeries.X : Overlap k) ^ r * negChartToOverlap Q) *
              φ (toOverlap k f) := by ring
        _ = φ (toOverlap k g) *
              ((PowerSeries.X : Overlap k) ^ r' *
                (toOverlap k P' * PowerSeries.C (LaurentPolynomial.T (d : ℤ)) *
                  (negChartToOverlap u * φ (toOverlap k f)))) := by rw [hQeq]; ring
    exact ⟨D, A₂, B₀, hB₀_ne, hA₂_deg, hB₀_deg, hrel⟩
  refine ⟨hpart1, ?_⟩
  intro p q hp hq
  rcases hpart1 with ⟨D, A₀, B₀, hB₀_ne, hA₀_deg, hB₀_deg, hrel⟩
  let aPS : ℕ → PowerSeries k := fun i =>
    if i ≤ D then PowerSeries.mk (fun n => (PowerSeries.coeff n A₀).coeff (D - i)) else 0
  let bPS : ℕ → PowerSeries k := fun i =>
    if i ≤ D then PowerSeries.mk (fun n => (PowerSeries.coeff n B₀).coeff (D - i)) else 0
  have hbPS_ne : ∃ i ≤ D, bPS i ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hB₀_ne
    ext n j
    by_cases hj : j ≤ D
    · have hz := congrArg (PowerSeries.coeff n) (hall (D - j) (by omega))
      simp only [bPS, if_pos (show D - j ≤ D by omega), PowerSeries.coeff_mk,
        show D - (D - j) = j by omega, map_zero] at hz
      simpa using hz
    · simpa using Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hB₀_deg n) (by omega))
  have hPS_rec : ∀ J : ℕ, D ≤ J →
      ∑ i ∈ Finset.range (D + 1), bPS i * (p (J - i) : PowerSeries k) =
        ∑ i ∈ Finset.range (D + 1), aPS i * (q (J - i) : PowerSeries k) := by
    intro J hJ
    ext n
    have hside : ∀ (S : Overlap k) (C₀ : Chart k)
        (hC : ∀ m : ℕ, (PowerSeries.coeff m C₀).natDegree ≤ D),
        PowerSeries.coeff n
          (∑ i ∈ Finset.range (D + 1),
            (if i ≤ D then PowerSeries.mk (fun m => (PowerSeries.coeff m C₀).coeff (D - i))
              else 0) * negCoeffSeries k S (J - i)) =
        (PowerSeries.coeff n (S * toOverlap k C₀)).coeff ((D : ℤ) - (J : ℤ)) := by
      intro S C₀ hC
      rw [map_sum, PowerSeries.coeff_mul]
      simp_rw [PowerSeries.coeff_mul]
      have hswap : ∀ p ∈ antidiag n,
          (PowerSeries.coeff p.1 S * PowerSeries.coeff p.2 (toOverlap k C₀)).coeff
            ((D : ℤ) - (J : ℤ)) =
          ∑ i ∈ Finset.range (D + 1),
            (PowerSeries.coeff p.2 C₀).coeff (D - i) *
              (PowerSeries.coeff p.1 S).coeff (-((J - i : ℕ) : ℤ)) := by
        intro p _
        rw [coeff_toOverlap]
        have hC_sum : (PowerSeries.coeff p.2 C₀).toLaurent =
            ∑ i ∈ Finset.range (D + 1),
              LaurentPolynomial.C ((PowerSeries.coeff p.2 C₀).coeff (D - i)) *
                LaurentPolynomial.T ((D - i : ℕ) : ℤ) := by
          ext e
          rw [coeff_toLaurent_apply, laurent_coeff_sum]
          by_cases he : 0 ≤ e ∧ e ≤ (D : ℤ)
          · rw [if_pos he.1, Finset.sum_eq_single (D - e.toNat)]
            · have hsub : ((D - (D - e.toNat) : ℕ) : ℤ) = e := by omega
              rw [← LaurentPolynomial.single_eq_C_mul_T, hsub]
              change _ = (Finsupp.single e _) e
              simp [show D - (D - e.toNat) = e.toNat by omega]
            · intro i hi hne
              rw [Finset.mem_range] at hi
              rw [← LaurentPolynomial.single_eq_C_mul_T]
              change (Finsupp.single _ _) e = 0
              rw [Finsupp.single_apply, if_neg (by omega)]
            · intro hm; exact absurd (Finset.mem_range.mpr (by omega)) hm
          · have hlhs : (if 0 ≤ e then (PowerSeries.coeff p.2 C₀).coeff e.toNat else 0) = 0 := by
              split_ifs with h0
              · exact Polynomial.coeff_eq_zero_of_natDegree_lt
                  (lt_of_le_of_lt (hC p.2) (by omega))
              · rfl
            rw [hlhs]
            symm
            apply Finset.sum_eq_zero
            intro i hi
            rw [Finset.mem_range] at hi
            rw [← LaurentPolynomial.single_eq_C_mul_T]
            change (Finsupp.single _ _) e = 0
            rw [Finsupp.single_apply, if_neg (by omega)]
        rw [hC_sum, Finset.mul_sum, laurent_coeff_sum]
        apply Finset.sum_congr rfl
        intro i hi
        rw [Finset.mem_range] at hi
        rw [← mul_assoc, mul_comm (PowerSeries.coeff p.1 S),
          show LaurentPolynomial.C ((PowerSeries.coeff p.2 C₀).coeff (D - i)) *
              PowerSeries.coeff p.1 S * LaurentPolynomial.T ((D - i : ℕ) : ℤ) =
            ((PowerSeries.coeff p.2 C₀).coeff (D - i)) •
              (PowerSeries.coeff p.1 S * LaurentPolynomial.T ((D - i : ℕ) : ℤ)) by
            rw [LaurentPolynomial.smul_eq_C_mul, mul_assoc]]
        change ((PowerSeries.coeff p.2 C₀).coeff (D - i)) *
            (PowerSeries.coeff p.1 S * LaurentPolynomial.T ((D - i : ℕ) : ℤ)).coeff _ = _
        rw [coeff_mul_T]
        congr 2; omega
      symm
      rw [laurent_coeff_sum, Finset.sum_congr rfl hswap, Finset.sum_comm]
      symm
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' : i < D + 1 := Finset.mem_range.mp hi
      rw [if_pos (by omega)]
      rw [← Finset.Nat.sum_antidiagonal_swap]
      apply Finset.sum_congr rfl
      intro p _
      simp [negCoeffSeries]
    have hL := hside (φ (toOverlap k f)) B₀ hB₀_deg
    have hR := hside (φ (toOverlap k g)) A₀ hA₀_deg
    simp_rw [hp] at hL
    simp_rw [hq] at hR
    change PowerSeries.coeff n (∑ i ∈ Finset.range (D + 1), bPS i * (p (J - i) : PowerSeries k)) =
      PowerSeries.coeff n (∑ i ∈ Finset.range (D + 1), aPS i * (q (J - i) : PowerSeries k))
    rw [map_sum, map_sum] at *
    rw [hL, hR, hrel]
  -- Linear descent from PowerSeries k ⊂ FractionRing (PowerSeries k) to Polynomial k.
  let F := FractionRing (Polynomial k)
  let K := FractionRing (PowerSeries k)
  let polyToPS : Polynomial k →+* PowerSeries k := Polynomial.coeToPowerSeries.ringHom
  have hpolyToPS_inj : Function.Injective polyToPS := Polynomial.coe_injective k
  let fToK : F →+* K :=
    IsLocalization.map K polyToPS
      (show nonZeroDivisors (Polynomial k) ≤
          (nonZeroDivisors (PowerSeries k)).comap polyToPS from
        fun y hy => mem_nonZeroDivisors_of_ne_zero
          (fun hz => mem_nonZeroDivisors_iff_ne_zero.mp hy
            (hpolyToPS_inj (by simpa using hz))))
  let _ : Algebra F K := fToK.toAlgebra
  let bas := Module.Basis.ofVectorSpace F K
  let toK : PowerSeries k →+* K := algebraMap (PowerSeries k) K
  have htoK_inj : Function.Injective toK :=
    IsFractionRing.injective (PowerSeries k) K
  have hfToK_poly : ∀ r : Polynomial k,
      fToK (algebraMap (Polynomial k) F r) = toK (r : PowerSeries k) := by
    intro r
    exact IsLocalization.map_eq _ r
  rcases hbPS_ne with ⟨i₀, hi₀D, hbi₀⟩
  have hbi₀K : toK (bPS i₀) ≠ 0 :=
    fun hz => hbi₀ (htoK_inj (by simpa using hz))
  have hex_coord : ∃ idx, bas.repr (toK (bPS i₀)) idx ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hbi₀K
    apply bas.repr.injective
    ext idx; simp [hall idx]
  rcases hex_coord with ⟨idx, hidx⟩
  let coord : K →ₗ[F] F := (Finsupp.lapply idx).comp bas.repr.toLinearMap
  let aF : ℕ → F := fun i => coord (toK (aPS i))
  let bF : ℕ → F := fun i => coord (toK (bPS i))
  have hbF_ne : bF i₀ ≠ 0 := hidx
  have hF_rec : ∀ J : ℕ, D ≤ J →
      ∑ i ∈ Finset.range (D + 1), algebraMap (Polynomial k) F (p (J - i)) * bF i =
        ∑ i ∈ Finset.range (D + 1), algebraMap (Polynomial k) F (q (J - i)) * aF i := by
    intro J hJ
    have hK := congrArg (fun z => coord (toK z)) (hPS_rec J hJ)
    have hsmul : ∀ (r : Polynomial k) (z : PowerSeries k),
        coord (toK (z * (r : PowerSeries k))) =
          algebraMap (Polynomial k) F r * coord (toK z) := by
      intro r z
      have : toK (z * (r : PowerSeries k)) = algebraMap (Polynomial k) F r • toK z := by
        rw [map_mul, mul_comm, Algebra.smul_def]
        change toK (r : PowerSeries k) * toK z = fToK (algebraMap (Polynomial k) F r) * toK z
        rw [hfToK_poly]
      rw [this, LinearMap.map_smul, smul_eq_mul]
    simp only [map_sum, hsmul] at hK
    exact hK
  -- Clear the finitely many denominators of aF 0..D and bF 0..D in Polynomial k.
  have hdenA : ∀ i : ℕ, ∃ d : Polynomial k, d ≠ 0 ∧
      ∃ n : Polynomial k, algebraMap (Polynomial k) F d * aF i = algebraMap (Polynomial k) F n := by
    intro i
    rcases IsFractionRing.div_surjective (A := Polynomial k) (aF i) with ⟨n, d, hd, hnd⟩
    have hd0 : d ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hd
    have hdF : algebraMap (Polynomial k) F d ≠ 0 :=
      fun hz => hd0 (IsFractionRing.injective (Polynomial k) F (by simpa using hz))
    refine ⟨d, hd0, n, ?_⟩
    rw [← hnd, mul_div_cancel₀ _ hdF]
  have hdenB : ∀ i : ℕ, ∃ d : Polynomial k, d ≠ 0 ∧
      ∃ n : Polynomial k, algebraMap (Polynomial k) F d * bF i = algebraMap (Polynomial k) F n := by
    intro i
    rcases IsFractionRing.div_surjective (A := Polynomial k) (bF i) with ⟨n, d, hd, hnd⟩
    have hd0 : d ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hd
    have hdF : algebraMap (Polynomial k) F d ≠ 0 :=
      fun hz => hd0 (IsFractionRing.injective (Polynomial k) F (by simpa using hz))
    refine ⟨d, hd0, n, ?_⟩
    rw [← hnd, mul_div_cancel₀ _ hdF]
  let dA : ℕ → Polynomial k := fun i => Classical.epsilon (fun d => d ≠ 0 ∧
    ∃ n : Polynomial k, algebraMap (Polynomial k) F d * aF i = algebraMap (Polynomial k) F n)
  let dB : ℕ → Polynomial k := fun i => Classical.epsilon (fun d => d ≠ 0 ∧
    ∃ n : Polynomial k, algebraMap (Polynomial k) F d * bF i = algebraMap (Polynomial k) F n)
  let M : Polynomial k := ∏ i ∈ Finset.range (D + 1), (dA i * dB i)
  have hM_ne : M ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    exact mul_ne_zero (Classical.epsilon_spec (hdenA i)).1 (Classical.epsilon_spec (hdenB i)).1
  have hMa : ∀ i ∈ Finset.range (D + 1), ∃ n : Polynomial k,
      algebraMap (Polynomial k) F M * aF i = algebraMap (Polynomial k) F n := by
    intro i hi
    rcases (Classical.epsilon_spec (hdenA i)).2 with ⟨n, hn⟩
    have hdvd : dA i ∣ M := dvd_trans (dvd_mul_right _ _) (Finset.dvd_prod_of_mem _ hi)
    rcases hdvd with ⟨c, hc⟩
    refine ⟨c * n, ?_⟩
    rw [hc, map_mul, map_mul, mul_comm (algebraMap (Polynomial k) F (dA i)), mul_assoc, hn]
  have hMb : ∀ i ∈ Finset.range (D + 1), ∃ n : Polynomial k,
      algebraMap (Polynomial k) F M * bF i = algebraMap (Polynomial k) F n := by
    intro i hi
    rcases (Classical.epsilon_spec (hdenB i)).2 with ⟨n, hn⟩
    have hdvd : dB i ∣ M := dvd_trans (dvd_mul_left _ _) (Finset.dvd_prod_of_mem _ hi)
    rcases hdvd with ⟨c, hc⟩
    refine ⟨c * n, ?_⟩
    rw [hc, map_mul, map_mul, mul_comm (algebraMap (Polynomial k) F (dB i)), mul_assoc, hn]
  let a : ℕ → Polynomial k := fun i =>
    if i ∈ Finset.range (D + 1) then
      Classical.epsilon (fun n =>
        algebraMap (Polynomial k) F M * aF i = algebraMap (Polynomial k) F n)
    else 0
  let b : ℕ → Polynomial k := fun i =>
    if i ∈ Finset.range (D + 1) then
      Classical.epsilon (fun n =>
        algebraMap (Polynomial k) F M * bF i = algebraMap (Polynomial k) F n)
    else 0
  have ha_eq : ∀ i ∈ Finset.range (D + 1),
      algebraMap (Polynomial k) F (a i) = algebraMap (Polynomial k) F M * aF i := by
    intro i hi
    simp only [a, if_pos hi]
    exact (Classical.epsilon_spec (hMa i hi)).symm
  have hb_eq : ∀ i ∈ Finset.range (D + 1),
      algebraMap (Polynomial k) F (b i) = algebraMap (Polynomial k) F M * bF i := by
    intro i hi
    simp only [b, if_pos hi]
    exact (Classical.epsilon_spec (hMb i hi)).symm
  refine ⟨D, a, b, ⟨i₀, hi₀D, ?_⟩, ?_⟩
  · intro hz
    have hhi := hb_eq i₀ (Finset.mem_range.mpr (by omega))
    rw [hz, map_zero] at hhi
    have hMF : algebraMap (Polynomial k) F M ≠ 0 :=
      fun h0 => hM_ne (IsFractionRing.injective (Polynomial k) F (by simpa using h0))
    exact mul_ne_zero hMF hbF_ne hhi.symm
  · intro J hJ
    apply IsFractionRing.injective (Polynomial k) F
    simp only [map_sum, map_mul]
    calc ∑ i ∈ Finset.range (D + 1),
          algebraMap (Polynomial k) F (b i) * algebraMap (Polynomial k) F (p (J - i))
        = algebraMap (Polynomial k) F M *
            ∑ i ∈ Finset.range (D + 1),
              algebraMap (Polynomial k) F (p (J - i)) * bF i := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro i hi; rw [hb_eq i hi]; ring
      _ = algebraMap (Polynomial k) F M *
            ∑ i ∈ Finset.range (D + 1),
              algebraMap (Polynomial k) F (q (J - i)) * aF i := by rw [hF_rec J hJ]
      _ = ∑ i ∈ Finset.range (D + 1),
            algebraMap (Polynomial k) F (a i) * algebraMap (Polynomial k) F (q (J - i)) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro i hi; rw [ha_eq i hi]; ring

private noncomputable def lacunaryTSeries (k : Type*) [Field k] : Chart k :=
  PowerSeries.mk fun n =>
    @ite _ (∃ j : ℕ, 1 ≤ j ∧ j ^ 2 = n) (Classical.propDecidable _) (1 : Polynomial k) 0

private lemma lacunaryTSeries_not_isRational :
    ¬ IsRational k (lacunaryTSeries k) 1 := by
  classical
  rintro ⟨p, q, hq, hfq⟩
  -- Factor out the smallest x-index j₀ occurring among the t-coefficients of q.
  have hex_j : ∃ j : ℕ, ∃ n : ℕ, (q.coeff n).coeff j ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hq
    ext n j; exact hall j n
  let j₀ : ℕ := Nat.find hex_j
  have hj₀_spec : ∃ n : ℕ, (q.coeff n).coeff j₀ ≠ 0 := Nat.find_spec hex_j
  have hj₀_min : ∀ j < j₀, ∀ n : ℕ, (q.coeff n).coeff j = 0 := by
    intro j hj n
    by_contra hne
    exact Nat.find_min hex_j hj ⟨n, hne⟩
  let q₀ : Polynomial k := ∑ n ∈ q.support, Polynomial.monomial n ((q.coeff n).coeff j₀)
  let p₀ : Polynomial k := ∑ n ∈ p.support, Polynomial.monomial n ((p.coeff n).coeff j₀)
  have hq₀_coeff : ∀ n : ℕ, q₀.coeff n = (q.coeff n).coeff j₀ := by
    intro n
    simp only [q₀, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
    by_cases hn : n ∈ q.support
    · rw [Finset.sum_eq_single n]
      · simp
      · intro m _ hne; exact if_neg hne
      · intro hm; exact (hm hn).elim
    · rw [Finset.sum_eq_zero (fun m hm => if_neg (by rintro rfl; exact hn hm)),
        Polynomial.notMem_support_iff.mp hn, Polynomial.coeff_zero]
  have hp₀_coeff : ∀ n : ℕ, p₀.coeff n = (p.coeff n).coeff j₀ := by
    intro n
    simp only [p₀, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
    by_cases hn : n ∈ p.support
    · rw [Finset.sum_eq_single n]
      · simp
      · intro m _ hne; exact if_neg hne
      · intro hm; exact (hm hn).elim
    · rw [Finset.sum_eq_zero (fun m hm => if_neg (by rintro rfl; exact hn hm)),
        Polynomial.notMem_support_iff.mp hn, Polynomial.coeff_zero]
  have hq₀_ne : q₀ ≠ 0 := by
    rcases hj₀_spec with ⟨n, hn⟩
    intro hz
    exact hn (by rw [← hq₀_coeff, hz, Polynomial.coeff_zero])
  rcases firstXIndex_spec hq₀_ne with ⟨r, hqr, hqr0⟩
  let Dq : ℕ := q₀.natDegree
  let Dp : ℕ := p₀.natDegree
  have hr_le : r ≤ Dq := Polynomial.le_natDegree_of_ne_zero hqr
  let J : ℕ := Dq + Dp + 3
  let N : ℕ := J ^ 2 + r
  have heq := congrArg (fun Z : Chart k => (PowerSeries.coeff N Z).coeff j₀) hfq
  rw [mul_one, coeff_polynomialInChart, ← hp₀_coeff] at heq
  have hrhs : p₀.coeff N = 0 :=
    Polynomial.coeff_eq_zero_of_natDegree_lt (by simp only [N, J]; nlinarith)
  rw [hrhs, PowerSeries.coeff_mul, Polynomial.finsetSum_coeff] at heq
  have hlhs :
      ∑ uv ∈ antidiag N,
        (PowerSeries.coeff uv.1 (lacunaryTSeries k) *
          PowerSeries.coeff uv.2 (polynomialInChart k q)).coeff j₀ = q₀.coeff r := by
    rw [Finset.sum_eq_single (J ^ 2, r)]
    · rw [lacunaryTSeries, PowerSeries.coeff_mk, coeff_polynomialInChart]
      have hex : ∃ j : ℕ, 1 ≤ j ∧ j ^ 2 = J ^ 2 := ⟨J, by dsimp only [J]; omega, rfl⟩
      rw [if_pos hex, one_mul, ← hq₀_coeff]
    · intro uv huv hne
      rw [mem_antidiag] at huv
      rw [lacunaryTSeries, PowerSeries.coeff_mk, coeff_polynomialInChart]
      by_cases hsq : ∃ j : ℕ, 1 ≤ j ∧ j ^ 2 = uv.1
      · rw [if_pos hsq, one_mul, ← hq₀_coeff]
        rcases hsq with ⟨j, _, hj2⟩
        by_cases hlt : uv.2 ≤ Dq
        · have hjJ : j = J := by
            by_contra hjne
            rcases lt_or_gt_of_ne hjne with h1 | h2
            · have : j ^ 2 ≤ (J - 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
              have : (J - 1) ^ 2 + Dq < J ^ 2 := by
                have hJ1 : 1 ≤ J := by dsimp only [J]; omega
                have hJeq : J = Dq + Dp + 3 := rfl
                zify [hJ1]; nlinarith
              omega
            · have : (J + 1) ^ 2 ≤ j ^ 2 := Nat.pow_le_pow_left (by omega) 2
              have hJeq : J = Dq + Dp + 3 := rfl
              have : J ^ 2 + r < (J + 1) ^ 2 := by nlinarith
              omega
          subst hjJ
          have : uv = (J ^ 2, r) := by ext <;> omega
          exact absurd this hne
        · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      · rw [if_neg hsq, zero_mul, Polynomial.coeff_zero]
    · intro hm; exact (hm (mem_antidiag.mpr rfl)).elim
  rw [hlhs] at heq
  exact hqr heq

/-- **Sharp dichotomy for nonpositive normal-bundle degrees (`d = 0` and `d = -m < 0`).**
1. For `d = 0` (`φ(x) = x^{-1}`, `φ(t) = t`, the trivial formal thickening `P^1_k × Spf k[[t]]`),
   the formal-rational functions are precisely the fractions of bounded `x`-degree in
   `Frac(k[[t]][x])`, which strictly contains `k(x, t)`.
2. For every `m ≥ 1` (`d = -m < 0`, `φ(x) = x^{-1}`, `φ(t) = t x^m`, normal bundle `O(-m)`), the
   global formal functions are precisely `{∑ f_n(x) t^n : ∀ n, deg f_n ≤ m n}`, containing
   elements outside `k(x, t)`. -/
theorem nonpositive_degree_dichotomy (k : Type*) [Field k] :
    (∃ φ : Overlap k ≃ₐ[k] Overlap k,
      φ (coordinateX k) = inverseX k ∧
      φ PowerSeries.X = PowerSeries.X ∧
      (∀ f g : Chart k, g ≠ 0 → (Compatible k φ f g ↔ IsXDegreeRational k f g)) ∧
      (∃ f : Chart k, IsGlobalRegular k φ f ∧ ¬ IsRational k f 1)) ∧
    (∀ m : ℕ, 1 ≤ m →
      ∃ φ : Overlap k ≃ₐ[k] Overlap k,
        φ (coordinateX k) = inverseX k ∧
        φ PowerSeries.X = PowerSeries.X * PowerSeries.C (LaurentPolynomial.T (m : ℤ)) ∧
        (∀ f : Chart k,
          IsGlobalRegular k φ f ↔ ∀ n : ℕ, (PowerSeries.coeff n f).natDegree ≤ m * n) ∧
        (∃ f : Chart k, IsGlobalRegular k φ f ∧ ¬ IsRational k f 1)) := by
  refine ⟨?_, ?_⟩
  · let φ := stdTransition k 0
    have hφt : φ PowerSeries.X = PowerSeries.X := by
      simp [φ, stdTransition_X, LaurentPolynomial.T_zero]
    have hφ_one : ∀ h : Chart k, IsOneSided k (φ (toOverlap k h)) := by
      intro h n e he
      rw [coeff_stdTransition, mul_zero, LaurentPolynomial.T_zero, mul_one, coeff_toOverlap,
        coeff_invert_toLaurent, if_neg (show ¬ e ≤ 0 by omega)]
    refine ⟨φ, stdTransition_coordinateX 0, hφt, ?_, ?_⟩
    · intro f g hg
      constructor
      · intro hcompat
        rcases (formal_gaga_polynomial_recurrence k φ hφ_one f g hg hcompat).1 with
          ⟨D, A₀, B₀, hB₀_ne, hA₀_deg, hB₀_deg, hrel⟩
        let P := revXChart D A₀
        let Q := revXChart D B₀
        have hP_ov : toOverlap k P =
            PowerSeries.C (LaurentPolynomial.T (D : ℤ)) * φ (toOverlap k A₀) := by
          rw [toOverlap_revXChart D A₀ hA₀_deg]
          congr 1; ext n
          simp [φ, coeff_stdTransition, coeff_toOverlap, coeff_negChartToOverlap]
        have hQ_ov : toOverlap k Q =
            PowerSeries.C (LaurentPolynomial.T (D : ℤ)) * φ (toOverlap k B₀) := by
          rw [toOverlap_revXChart D B₀ hB₀_deg]
          congr 1; ext n
          simp [φ, coeff_stdTransition, coeff_toOverlap, coeff_negChartToOverlap]
        have hQ_ne : Q ≠ 0 := by
          intro hz
          rw [hz, map_zero] at hQ_ov
          have hT_ne : (PowerSeries.C (LaurentPolynomial.T (D : ℤ)) : Overlap k) ≠ 0 := by
            intro h0
            have := congrArg PowerSeries.constantCoeff h0
            simp only [PowerSeries.constantCoeff_C, map_zero] at this
            exact (LaurentPolynomial.isUnit_T (D : ℤ)).ne_zero this
          have hB0 : φ (toOverlap k B₀) = 0 := (mul_eq_zero.mp hQ_ov.symm).resolve_left hT_ne
          exact hB₀_ne (toOverlap_injective (φ.injective (by simpa using hB0)))
        refine ⟨P, Q, hQ_ne, ⟨D, natDegree_revXChart_le D A₀⟩,
          ⟨D, natDegree_revXChart_le D B₀⟩, ?_⟩
        apply toOverlap_injective
        have hmap := congrArg φ hrel
        simp only [map_mul, φ, stdTransition_symm] at hmap
        rw [map_mul, map_mul, hP_ov, hQ_ov]
        calc toOverlap k f * (PowerSeries.C (LaurentPolynomial.T (D : ℤ)) *
              stdTransition k 0 (toOverlap k B₀))
            = PowerSeries.C (LaurentPolynomial.T (D : ℤ)) *
                (toOverlap k f * stdTransition k 0 (toOverlap k B₀)) := by ring
          _ = PowerSeries.C (LaurentPolynomial.T (D : ℤ)) *
                (toOverlap k g * stdTransition k 0 (toOverlap k A₀)) := by rw [hmap]
          _ = PowerSeries.C (LaurentPolynomial.T (D : ℤ)) *
                stdTransition k 0 (toOverlap k A₀) * toOverlap k g := by ring
      · rintro ⟨P, Q, hQ_ne, ⟨DP, hDP⟩, ⟨DQ, hDQ⟩, hfQ⟩
        let D := max DP DQ
        have hDP' : ∀ n, (PowerSeries.coeff n P).natDegree ≤ D :=
          fun n => le_trans (hDP n) (le_max_left _ _)
        have hDQ' : ∀ n, (PowerSeries.coeff n Q).natDegree ≤ D :=
          fun n => le_trans (hDQ n) (le_max_right _ _)
        let f' := revXChart D P
        let g' := revXChart D Q
        have hf'_ov : toOverlap k f' =
            PowerSeries.C (LaurentPolynomial.T (D : ℤ)) * φ (toOverlap k P) := by
          rw [toOverlap_revXChart D P hDP']
          congr 1; ext n
          simp [φ, coeff_stdTransition, coeff_toOverlap, coeff_negChartToOverlap]
        have hg'_ov : toOverlap k g' =
            PowerSeries.C (LaurentPolynomial.T (D : ℤ)) * φ (toOverlap k Q) := by
          rw [toOverlap_revXChart D Q hDQ']
          congr 1; ext n
          simp [φ, coeff_stdTransition, coeff_toOverlap, coeff_negChartToOverlap]
        have hg'_ne : g' ≠ 0 := by
          intro hz
          rw [hz, map_zero] at hg'_ov
          have hT_ne : (PowerSeries.C (LaurentPolynomial.T (D : ℤ)) : Overlap k) ≠ 0 := by
            intro h0
            have := congrArg PowerSeries.constantCoeff h0
            simp only [PowerSeries.constantCoeff_C, map_zero] at this
            exact (LaurentPolynomial.isUnit_T (D : ℤ)).ne_zero this
          have hQ0 : φ (toOverlap k Q) = 0 := (mul_eq_zero.mp hg'_ov.symm).resolve_left hT_ne
          exact hQ_ne (toOverlap_injective (φ.injective (by simpa using hQ0)))
        refine ⟨f', g', hg'_ne, ?_⟩
        rw [hf'_ov, hg'_ov]
        have hmap := congrArg (fun Z => φ (toOverlap k Z)) hfQ
        simp only [map_mul] at hmap
        calc φ (toOverlap k f) *
              (PowerSeries.C (LaurentPolynomial.T (D : ℤ)) * φ (toOverlap k Q))
            = PowerSeries.C (LaurentPolynomial.T (D : ℤ)) *
                (φ (toOverlap k f) * φ (toOverlap k Q)) := by ring
          _ = PowerSeries.C (LaurentPolynomial.T (D : ℤ)) *
                (φ (toOverlap k P) * φ (toOverlap k g)) := by rw [hmap]
          _ = PowerSeries.C (LaurentPolynomial.T (D : ℤ)) *
                φ (toOverlap k P) * φ (toOverlap k g) := by ring
    · refine ⟨lacunaryTSeries k, ⟨lacunaryTSeries k, ?_⟩, lacunaryTSeries_not_isRational⟩
      ext n
      simp only [φ, coeff_stdTransition, coeff_toOverlap, lacunaryTSeries, PowerSeries.coeff_mk]
      split_ifs <;> simp
  · intro m hm
    let φ := stdTransition k (m : ℤ)
    have hreg : ∀ f : Chart k,
        IsGlobalRegular k φ f ↔ ∀ n : ℕ, (PowerSeries.coeff n f).natDegree ≤ m * n := by
      intro f
      constructor
      · rintro ⟨f', hf'⟩ n
        rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
        intro j hj
        have hc := congrArg
          (fun S => (PowerSeries.coeff n S).coeff ((n : ℤ) * (m : ℤ) - (j : ℤ))) hf'
        simp only [φ, coeff_stdTransition, coeff_toOverlap, coeff_mul_T,
          coeff_invert_toLaurent, coeff_toLaurent_apply] at hc
        rw [show (n : ℤ) * (m : ℤ) - (j : ℤ) - (n : ℤ) * (m : ℤ) = -(j : ℤ) by ring,
          if_pos (by omega), show (- -(j : ℤ)).toNat = j by omega,
          if_neg (show ¬ (0 ≤ (n : ℤ) * (m : ℤ) - (j : ℤ)) by
            have : (m : ℤ) * (n : ℤ) < (j : ℤ) := by exact_mod_cast hj
            linarith)] at hc
        exact hc
      · intro hdeg
        refine ⟨PowerSeries.mk fun n =>
          ∑ j ∈ Finset.range (m * n + 1),
            Polynomial.monomial (m * n - j) ((PowerSeries.coeff n f).coeff j), ?_⟩
        ext n e
        simp only [φ, coeff_stdTransition, coeff_toOverlap, coeff_mul_T,
          coeff_invert_toLaurent, coeff_toLaurent_apply, PowerSeries.coeff_mk]
        have hsum : ∀ i : ℕ,
            (∑ j ∈ Finset.range (m * n + 1),
              Polynomial.monomial (m * n - j) ((PowerSeries.coeff n f).coeff j)).coeff i =
            if i ≤ m * n then (PowerSeries.coeff n f).coeff (m * n - i) else 0 := by
          intro i
          rw [Polynomial.finsetSum_coeff]
          by_cases hi : i ≤ m * n
          · rw [if_pos hi, Finset.sum_eq_single (m * n - i)]
            · simp [show m * n - (m * n - i) = i by omega]
            · intro j hj hne
              rw [Finset.mem_range] at hj
              rw [Polynomial.coeff_monomial, if_neg (by omega)]
            · intro hmem; exact absurd (Finset.mem_range.mpr (by omega)) hmem
          · rw [if_neg hi]
            apply Finset.sum_eq_zero
            intro j _
            rw [Polynomial.coeff_monomial, if_neg (by omega)]
        by_cases he : 0 ≤ e
        · rw [if_pos he, hsum]
          have hnm : (n : ℤ) * (m : ℤ) = ((m * n : ℕ) : ℤ) := by push_cast; ring
          rw [hnm]
          by_cases hle : e.toNat ≤ m * n
          · rw [if_pos hle, if_pos (by omega)]
            congr 1; omega
          · rw [if_neg hle, if_neg (by omega)]
        · rw [if_neg he]
          have hnm : (n : ℤ) * (m : ℤ) = ((m * n : ℕ) : ℤ) := by push_cast; ring
          rw [hnm]
          split_ifs with hle
          · exact Polynomial.coeff_eq_zero_of_natDegree_lt
              (lt_of_le_of_lt (hdeg n) (by omega))
          · rfl
    refine ⟨φ, stdTransition_coordinateX (m : ℤ), stdTransition_X (m : ℤ), hreg, ?_⟩
    refine ⟨lacunaryTSeries k, (hreg _).mpr ?_, lacunaryTSeries_not_isRational⟩
    intro n
    simp only [lacunaryTSeries, PowerSeries.coeff_mk]
    split_ifs <;> simp

end FormalGAGA

/-! ## Section 4: Multi-parameter wild thickenings (`1 ≤ m`, `2 ≤ a < b`) in every characteristic -/

section WildConstant

variable {k : Type*} [Field k]

private lemma coeff_tailSparseSeries (m d n : ℕ) :
    PowerSeries.coeff n (tailSparseSeries k m d) =
      ∑ j ∈ (Finset.range (n + 1)).filter (fun j => m ≤ j ∧ j ^ d = n),
        LaurentPolynomial.T (-(j : ℤ)) :=
  PowerSeries.coeff_mk n _

private lemma coeff_tailSparseSeries_eq_single {m d j : ℕ} (hd : 1 ≤ d) (hm : m ≤ j) (_hj : 1 ≤ j) :
    PowerSeries.coeff (j ^ d) (tailSparseSeries k m d) = LaurentPolynomial.T (-(j : ℤ)) := by
  rw [coeff_tailSparseSeries m d (j ^ d), Finset.sum_eq_single j]
  · intro i hi hne
    simp only [Finset.mem_filter] at hi
    exfalso
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : i ^ d < j ^ d := Nat.pow_lt_pow_left hlt (by omega)
      omega
    · have : j ^ d < i ^ d := Nat.pow_lt_pow_left hgt (by omega)
      omega
  · intro hmem
    exfalso; apply hmem
    simp only [Finset.mem_filter, Finset.mem_range]
    have hle : j ≤ j ^ d := Nat.le_self_pow (by omega) j
    exact ⟨by omega, hm, trivial⟩

private lemma coeff_tailSparseSeries_of_pos_m {m d n : ℕ}
    (h : ¬ ∃ j : ℕ, m ≤ j ∧ j ^ d = n) :
    PowerSeries.coeff n (tailSparseSeries k m d) = 0 := by
  rw [coeff_tailSparseSeries m d n]
  apply Finset.sum_eq_zero
  intro j hj
  simp only [Finset.mem_filter] at hj
  exact absurd ⟨j, hj.2.1, hj.2.2⟩ h

private lemma tailSparseSeries_one_eq_sparseSeries (d : ℕ) :
    tailSparseSeries k 1 d = sparseSeries k d := by
  apply PowerSeries.ext; intro n
  simp only [tailSparseSeries, sparseSeries, PowerSeries.coeff_mk]
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext j; simp only [Finset.mem_filter]
  exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, by omega, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨h1, by omega, h3⟩⟩

private lemma wildT_one_eq_sparseSeries (b : ℕ) (_hb : 1 ≤ b) :
    wildT k 1 b = sparseSeries k b := by
  apply PowerSeries.ext; intro n
  simp only [wildT, show max 1 2 = 2 from rfl, sparseSeries, tailSparseSeries, map_add,
    PowerSeries.coeff_mk, inverseX, mul_comm PowerSeries.X, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_X]
  by_cases hn1 : n = 1
  · subst hn1
    rw [if_pos rfl, mul_one]
    have h2 : ((Finset.range 2).filter (fun j => 2 ≤ j ∧ j ^ b = 1)) = ∅ := by
      ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false]; omega
    have h1 : ((Finset.range 2).filter (fun j => 0 < j ∧ j ^ b = 1)) = {1} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
      constructor
      · intro ⟨hj, hpos, _⟩; omega
      · rintro rfl; exact ⟨by omega, by omega, one_pow b⟩
    rw [h1, h2, Finset.sum_empty, add_zero, Finset.sum_singleton]; simp
  · rw [if_neg hn1, mul_zero, zero_add]
    congr 1; ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · intro ⟨hj, h2, hjb⟩; exact ⟨hj, by omega, hjb⟩
    · intro ⟨hj, hpos, hjb⟩
      refine ⟨hj, ?_, hjb⟩
      by_contra hlt
      have hj1 : j = 1 := by omega
      rw [hj1, one_pow] at hjb
      exact hn1 hjb.symm

private lemma wildX_constantCoeff (m a : ℕ) (hm : 1 ≤ m) (_ha : 1 ≤ a) :
    PowerSeries.constantCoeff (wildX k m a) = LaurentPolynomial.T (-1) := by
  rw [wildX, map_add, inverseX, PowerSeries.constantCoeff_C,
    ← PowerSeries.coeff_zero_eq_constantCoeff,
    coeff_tailSparseSeries_of_pos_m]
  · rw [add_zero]
  · rintro ⟨j, hmj, hj0⟩
    have : 1 ≤ j ^ a := Nat.one_le_pow a j (by omega)
    omega

private lemma wildT_constantCoeff (m b : ℕ) (_hb : 1 ≤ b) :
    PowerSeries.constantCoeff (wildT k m b) = 0 := by
  rw [wildT, map_add, map_mul, PowerSeries.constantCoeff_X, zero_mul, zero_add,
    ← PowerSeries.coeff_zero_eq_constantCoeff,
    coeff_tailSparseSeries_of_pos_m]
  rintro ⟨j, hmj, hj0⟩
  have : 1 ≤ j ^ b := Nat.one_le_pow b j (by omega)
  omega

private lemma wildT_coeff_one (m b : ℕ) (hb : 1 ≤ b) :
    PowerSeries.coeff 1 (wildT k m b) = LaurentPolynomial.T (-1) := by
  rw [wildT, map_add, inverseX, mul_comm PowerSeries.X, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_X, if_pos rfl, mul_one,
    coeff_tailSparseSeries_of_pos_m]
  · rw [add_zero]
  · rintro ⟨j, hmj, hj1⟩
    have hj2 : 2 ≤ j := le_trans (le_max_right m 2) hmj
    have : 2 ≤ j ^ b := le_trans hj2 (Nat.le_self_pow (by omega) j)
    omega

private noncomputable def wildTransition (k : Type*) [Field k] (m a b : ℕ)
    (_hm : 1 ≤ m) (_ha : 1 ≤ a) (_hb : 1 ≤ b) : Overlap k ≃ₐ[k] Overlap k :=
  Classical.epsilon (fun φ : Overlap k ≃ₐ[k] Overlap k =>
    φ (coordinateX k) = wildX k m a ∧ φ PowerSeries.X = wildT k m b ∧
    IsTAdicContinuous k φ.toAlgHom ∧
    ∀ ψ : Overlap k →ₐ[k] Overlap k,
      IsTAdicContinuous k ψ → ψ (coordinateX k) = wildX k m a →
        ψ PowerSeries.X = wildT k m b → ψ = φ.toAlgHom)

private lemma wildTransition_spec (m a b : ℕ) (hm : 1 ≤ m) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    let φ := wildTransition k m a b hm ha hb
    φ (coordinateX k) = wildX k m a ∧
    φ PowerSeries.X = wildT k m b ∧
    IsTAdicContinuous k φ.toAlgHom ∧
    GluesLine k φ := by
  have h := Classical.epsilon_spec (overlap_subst_aut k (wildX k m a) (wildT k m b) (-1)
    (wildX_constantCoeff m a hm ha) (wildT_constantCoeff m b hb) (wildT_coeff_one m b hb))
  refine ⟨h.1, h.2.1, h.2.2.1, ?_⟩
  exact ⟨(congrArg PowerSeries.constantCoeff h.1).trans (wildX_constantCoeff m a hm ha),
    (congrArg PowerSeries.constantCoeff h.2.1).trans (wildT_constantCoeff m b hb),
    (congrArg (PowerSeries.coeff 1) h.2.1).trans (wildT_coeff_one m b hb)⟩

/-! ### The `y = x^{-1}` polynomial-coefficient representation `Ψ : Chart k →+* k[t][[y]]` -/

private noncomputable def wildUPoly (k : Type*) [Field k] (m a r : ℕ) : Polynomial k :=
  if r = 0 then 0
  else if r = 1 then
    if m = 1 then 1 + Polynomial.X else 1
  else if m ≤ r then Polynomial.X ^ (r ^ a)
  else 0

private noncomputable def wildWPoly (k : Type*) [Field k] (m b s : ℕ) : Polynomial k :=
  if s = 0 then 0
  else if s = 1 then Polynomial.X
  else if m ≤ s then Polynomial.X ^ (s ^ b)
  else 0

private noncomputable def wildUSeries (k : Type*) [Field k] (m a : ℕ) :
    PowerSeries (Polynomial k) :=
  PowerSeries.mk (wildUPoly k m a)

private noncomputable def wildWSeries (k : Type*) [Field k] (m b : ℕ) :
    PowerSeries (Polynomial k) :=
  PowerSeries.mk (wildWPoly k m b)

private lemma wildUSeries_constantCoeff (m a : ℕ) :
    PowerSeries.constantCoeff (wildUSeries k m a) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, wildUSeries, PowerSeries.coeff_mk]
  simp [wildUPoly]

private lemma wildWSeries_constantCoeff (m b : ℕ) :
    PowerSeries.constantCoeff (wildWSeries k m b) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, wildWSeries, PowerSeries.coeff_mk]
  simp [wildWPoly]

/-- The formal `y = x^{-1}` expansion `Ψ_{m, a, b} : k[x][[t]] →+* k[t][[y]]`, whose `y^j`
coefficient is a polynomial in `t` encoding `negCoeffSeries (φ_{m, a, b}(h)) j`. -/
private noncomputable def wildPsi (k : Type*) [Field k] (m a b : ℕ) (h : Chart k) :
    PowerSeries (Polynomial k) :=
  PowerSeries.mk fun j =>
    ∑ nr ∈ (Finset.range (j + 1)) ×ˢ (Finset.range (j + 1)),
      Polynomial.C ((PowerSeries.coeff nr.1 h).coeff nr.2) *
        PowerSeries.coeff j (wildUSeries k m a ^ nr.2 * wildWSeries k m b ^ nr.1)

private lemma coeff_wildUW_zero_of_lt (m a b n r j : ℕ) (hgt : j < n + r) :
    PowerSeries.coeff j (wildUSeries k m a ^ r * wildWSeries k m b ^ n) = 0 := by
  rw [PowerSeries.coeff_mul]
  apply Finset.sum_eq_zero
  intro p hp
  rw [mem_antidiag] at hp
  by_cases h1 : p.1 < r
  · rw [coeff_pow_eq_zero_of_lt _ (wildUSeries_constantCoeff m a) h1, zero_mul]
  · rw [coeff_pow_eq_zero_of_lt _ (wildWSeries_constantCoeff m b) (by omega), mul_zero]

private lemma coeff_wildPsi_eq_sum (m a b : ℕ) (h : Chart k) (j M₁ M₂ : ℕ)
    (hM₁ : j ≤ M₁) (hM₂ : j ≤ M₂) :
    PowerSeries.coeff j (wildPsi k m a b h) =
      ∑ nr ∈ (Finset.range (M₁ + 1)) ×ˢ (Finset.range (M₂ + 1)),
        Polynomial.C ((PowerSeries.coeff nr.1 h).coeff nr.2) *
          PowerSeries.coeff j (wildUSeries k m a ^ nr.2 * wildWSeries k m b ^ nr.1) := by
  rw [wildPsi, PowerSeries.coeff_mk]
  apply Finset.sum_subset
  · intro nr hnr
    simp only [Finset.mem_product, Finset.mem_range] at hnr ⊢
    omega
  · intro nr _ hnr
    simp only [Finset.mem_product, Finset.mem_range] at hnr
    rw [coeff_wildUW_zero_of_lt m a b nr.1 nr.2 j (by omega), mul_zero]

private lemma wildPsi_add (m a b : ℕ) (h₁ h₂ : Chart k) :
    wildPsi k m a b (h₁ + h₂) = wildPsi k m a b h₁ + wildPsi k m a b h₂ := by
  apply PowerSeries.ext; intro j
  simp [wildPsi, map_add, add_mul, Finset.sum_add_distrib]

private lemma wildPsi_mul (m a b : ℕ) (h₁ h₂ : Chart k) :
    wildPsi k m a b (h₁ * h₂) = wildPsi k m a b h₁ * wildPsi k m a b h₂ := by
  apply PowerSeries.ext; intro j
  rw [PowerSeries.coeff_mul]
  have hR : ∀ uv ∈ antidiag j,
      PowerSeries.coeff uv.1 (wildPsi k m a b h₁) *
        PowerSeries.coeff uv.2 (wildPsi k m a b h₂) =
      PowerSeries.coeff uv.1
        (∑ nr ∈ (Finset.range (j + 1)) ×ˢ (Finset.range (j + 1)),
          PowerSeries.C (Polynomial.C ((PowerSeries.coeff nr.1 h₁).coeff nr.2)) *
            (wildUSeries k m a ^ nr.2 * wildWSeries k m b ^ nr.1)) *
      PowerSeries.coeff uv.2
        (∑ nr ∈ (Finset.range (j + 1)) ×ˢ (Finset.range (j + 1)),
          PowerSeries.C (Polynomial.C ((PowerSeries.coeff nr.1 h₂).coeff nr.2)) *
            (wildUSeries k m a ^ nr.2 * wildWSeries k m b ^ nr.1)) := by
    intro uv huv
    rw [mem_antidiag] at huv
    rw [coeff_wildPsi_eq_sum m a b h₁ uv.1 j j (by omega) (by omega),
      coeff_wildPsi_eq_sum m a b h₂ uv.2 j j (by omega) (by omega)]
    simp [map_sum, PowerSeries.coeff_C_mul]
  rw [Finset.sum_congr rfl hR, ← PowerSeries.coeff_mul,
    coeff_wildPsi_eq_sum m a b (h₁ * h₂) j (2 * j) (2 * j) (by omega) (by omega)]
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [map_sum]
  simp_rw [map_sum]
  -- Expand LHS coefficient of (h₁ * h₂) and match term-by-term.
  have hexp : ∀ nr ∈ (Finset.range (2 * j + 1)) ×ˢ (Finset.range (2 * j + 1)),
      Polynomial.C ((PowerSeries.coeff nr.1 (h₁ * h₂)).coeff nr.2) *
        PowerSeries.coeff j (wildUSeries k m a ^ nr.2 * wildWSeries k m b ^ nr.1) =
      ∑ p ∈ antidiag nr.1, ∑ q ∈ antidiag nr.2,
        PowerSeries.coeff j
          (PowerSeries.C (Polynomial.C ((PowerSeries.coeff p.1 h₁).coeff q.1)) *
            (wildUSeries k m a ^ q.1 * wildWSeries k m b ^ p.1) *
            (PowerSeries.C (Polynomial.C ((PowerSeries.coeff p.2 h₂).coeff q.2)) *
              (wildUSeries k m a ^ q.2 * wildWSeries k m b ^ p.2))) := by
    intro nr _
    rw [PowerSeries.coeff_mul, Polynomial.finsetSum_coeff, map_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro p hp
    rw [mem_antidiag] at hp
    rw [Polynomial.coeff_mul, map_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro q hq
    rw [mem_antidiag] at hq
    rw [map_mul, ← hp, ← hq, pow_add, pow_add]
    have hcomm :
        PowerSeries.C (Polynomial.C ((PowerSeries.coeff p.1 h₁).coeff q.1)) *
          (wildUSeries k m a ^ q.1 * wildWSeries k m b ^ p.1) *
          (PowerSeries.C (Polynomial.C ((PowerSeries.coeff p.2 h₂).coeff q.2)) *
            (wildUSeries k m a ^ q.2 * wildWSeries k m b ^ p.2)) =
        PowerSeries.C
          (Polynomial.C ((PowerSeries.coeff p.1 h₁).coeff q.1) *
            Polynomial.C ((PowerSeries.coeff p.2 h₂).coeff q.2)) *
          (wildUSeries k m a ^ q.1 * wildUSeries k m a ^ q.2 *
            (wildWSeries k m b ^ p.1 * wildWSeries k m b ^ p.2)) := by
      rw [map_mul]; ring
    rw [hcomm, PowerSeries.coeff_C_mul]
  rw [Finset.sum_congr rfl hexp]
  let S_idx := (Finset.range (j + 1)) ×ˢ (Finset.range (j + 1))
  let F_term : (ℕ × ℕ) × (ℕ × ℕ) → Polynomial k := fun ab =>
    PowerSeries.coeff j
      (PowerSeries.C (Polynomial.C ((PowerSeries.coeff ab.1.1 h₁).coeff ab.1.2)) *
        (wildUSeries k m a ^ ab.1.2 * wildWSeries k m b ^ ab.1.1) *
        (PowerSeries.C (Polynomial.C ((PowerSeries.coeff ab.2.1 h₂).coeff ab.2.2)) *
          (wildUSeries k m a ^ ab.2.2 * wildWSeries k m b ^ ab.2.1)))
  have hF_vanish : ∀ ab : (ℕ × ℕ) × (ℕ × ℕ),
      j < ab.1.1 + ab.2.1 + (ab.1.2 + ab.2.2) → F_term ab = 0 := by
    intro ab hgt
    dsimp only [F_term]
    have hrew :
        PowerSeries.C (Polynomial.C ((PowerSeries.coeff ab.1.1 h₁).coeff ab.1.2)) *
          (wildUSeries k m a ^ ab.1.2 * wildWSeries k m b ^ ab.1.1) *
          (PowerSeries.C (Polynomial.C ((PowerSeries.coeff ab.2.1 h₂).coeff ab.2.2)) *
            (wildUSeries k m a ^ ab.2.2 * wildWSeries k m b ^ ab.2.1)) =
        PowerSeries.C
          (Polynomial.C ((PowerSeries.coeff ab.1.1 h₁).coeff ab.1.2) *
            Polynomial.C ((PowerSeries.coeff ab.2.1 h₂).coeff ab.2.2)) *
          (wildUSeries k m a ^ (ab.1.2 + ab.2.2) *
            wildWSeries k m b ^ (ab.1.1 + ab.2.1)) := by
      rw [map_mul, pow_add, pow_add]; ring
    rw [hrew, PowerSeries.coeff_C_mul, coeff_wildUW_zero_of_lt _ _ _ _ _ _ hgt, mul_zero]
  change (∑ nr ∈ (Finset.range (2 * j + 1)) ×ˢ (Finset.range (2 * j + 1)),
      ∑ p ∈ antidiag nr.1, ∑ q ∈ antidiag nr.2,
        F_term ((p.1, q.1), (p.2, q.2))) =
    ∑ x ∈ S_idx, ∑ y ∈ S_idx, F_term (x, y)
  rw [← Finset.sum_product']
  let T_big := ((Finset.range (2 * j + 1)) ×ˢ (Finset.range (2 * j + 1))).sigma
    (fun nr => (antidiag nr.1) ×ˢ (antidiag nr.2))
  trans (∑ z ∈ T_big, F_term ((z.2.1.1, z.2.2.1), (z.2.1.2, z.2.2.2)))
  · simp_rw [← Finset.sum_product']
    rw [Finset.sum_sigma']
  · let active := (S_idx ×ˢ S_idx).filter
      (fun ab => ab.1.1 + ab.2.1 + (ab.1.2 + ab.2.2) ≤ j)
    have hR_sub : ∑ ab ∈ S_idx ×ˢ S_idx, F_term ab = ∑ ab ∈ active, F_term ab := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro ab hab hna
      have hna' : ¬ (ab.1.1 + ab.2.1 + (ab.1.2 + ab.2.2) ≤ j) :=
        fun h => hna (Finset.mem_filter.mpr ⟨hab, h⟩)
      exact hF_vanish ab (by omega)
    let T_act := T_big.filter
      (fun z => z.2.1.1 + z.2.1.2 + (z.2.2.1 + z.2.2.2) ≤ j)
    have hL_sub : (∑ z ∈ T_big, F_term ((z.2.1.1, z.2.2.1), (z.2.1.2, z.2.2.2))) =
        ∑ z ∈ T_act, F_term ((z.2.1.1, z.2.2.1), (z.2.1.2, z.2.2.2)) := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro z hz hnz
      have hnz' : ¬ (z.2.1.1 + z.2.1.2 + (z.2.2.1 + z.2.2.2) ≤ j) :=
        fun h => hnz (Finset.mem_filter.mpr ⟨hz, h⟩)
      exact hF_vanish ((z.2.1.1, z.2.2.1), (z.2.1.2, z.2.2.2)) (by dsimp only; omega)
    rw [hL_sub, hR_sub]
    apply Finset.sum_nbij'
      (fun z => ((z.2.1.1, z.2.2.1), (z.2.1.2, z.2.2.2)))
      (fun ab => ⟨(ab.1.1 + ab.2.1, ab.1.2 + ab.2.2), ((ab.1.1, ab.2.1), (ab.1.2, ab.2.2))⟩)
    · intro z hz
      simp only [T_act, T_big, active, S_idx, Finset.mem_filter, Finset.mem_sigma,
        Finset.mem_product, Finset.mem_range, mem_antidiag] at hz ⊢
      rcases hz with ⟨⟨_, hp, hq⟩, hle⟩
      omega
    · intro ab hab
      simp only [T_act, T_big, active, S_idx, Finset.mem_filter, Finset.mem_sigma,
        Finset.mem_product, Finset.mem_range, mem_antidiag] at hab ⊢
      rcases hab with ⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, hle⟩
      exact ⟨⟨⟨by omega, by omega⟩, trivial, trivial⟩, hle⟩
    · intro z hz
      simp only [T_act, T_big, Finset.mem_filter, Finset.mem_sigma, Finset.mem_product,
        mem_antidiag] at hz
      rcases z with ⟨⟨n1, n2⟩, ⟨⟨p1, p2⟩, ⟨q1, q2⟩⟩⟩
      simp only at hz
      rcases hz with ⟨⟨_, hp, hq⟩, _⟩
      subst hp; subst hq; rfl
    · intro ab _; rcases ab with ⟨⟨_, _⟩, ⟨_, _⟩⟩; rfl
    · intro _ _; rfl

private lemma wildX_oneSided_and_negCoeff (m a : ℕ) (hm : 1 ≤ m) (ha : 2 ≤ a) :
    IsOneSided k (wildX k m a) ∧
    ∀ j : ℕ, negCoeffSeries k (wildX k m a) j =
      Polynomial.toPowerSeries (PowerSeries.coeff j (wildUSeries k m a)) := by
  have hcoeff_wildX : ∀ n : ℕ, ∀ e : ℤ,
      (PowerSeries.coeff n (wildX k m a)).coeff e =
        if 0 < e then 0
        else (wildUPoly k m a (-e).toNat).coeff n := by
    intro n e
    simp only [wildX, inverseX, tailSparseSeries, map_add, PowerSeries.coeff_C,
      PowerSeries.coeff_mk, laurent_coeff_add]
    have hT : ∀ r : ℤ, (LaurentPolynomial.T r : LaurentPolynomial k).coeff e =
        if r = e then 1 else 0 := by
      intro r
      change (Finsupp.single r (1 : k)) e = _
      simp [Finsupp.single_apply]
    have hsum : (∑ j ∈ (Finset.range (n + 1)).filter (fun j => m ≤ j ∧ j ^ a = n),
        (LaurentPolynomial.T (-(j : ℤ)) : LaurentPolynomial k)).coeff e =
        ∑ j ∈ (Finset.range (n + 1)).filter (fun j => m ≤ j ∧ j ^ a = n),
          if (-(j : ℤ)) = e then (1 : k) else 0 := by
      rw [laurent_coeff_sum]
      apply Finset.sum_congr rfl
      intro j _; exact hT _
    rw [hsum]
    by_cases he_pos : 0 < e
    · rw [if_pos he_pos]
      have h1 : (if n = 0 then (LaurentPolynomial.T (-1) : LaurentPolynomial k) else 0).coeff e =
          0 := by
        split_ifs
        · rw [hT, if_neg (by omega)]
        · simp
      rw [h1, zero_add]
      apply Finset.sum_eq_zero
      intro j _; rw [if_neg (by omega)]
    · rw [if_neg he_pos]
      set j₀ : ℕ := (-e).toNat
      have he_eq : e = -(j₀ : ℤ) := by omega
      rw [he_eq]
      simp only [wildUPoly]
      by_cases hj0 : j₀ = 0
      · rw [hj0]
        simp only [↓reduceIte, Polynomial.coeff_zero]
        have h1 : (if n = 0 then (LaurentPolynomial.T (-1) : LaurentPolynomial k) else 0).coeff 0 =
            0 := by
          split_ifs
          · change (Finsupp.single (-1 : ℤ) (1 : k)) 0 = 0; simp
          · simp
        simp only [Nat.cast_zero, neg_zero, h1, zero_add]
        apply Finset.sum_eq_zero
        intro j hj
        rw [Finset.mem_filter] at hj
        rw [if_neg (by omega)]
      · rw [if_neg hj0]
        by_cases hj1 : j₀ = 1
        · rw [hj1]
          rw [if_pos rfl]
          have h1 : (if n = 0 then (LaurentPolynomial.T (-1) : LaurentPolynomial k)
              else 0).coeff (-(1 : ℕ)) = if n = 0 then 1 else 0 := by
            split_ifs
            · change (Finsupp.single (-1 : ℤ) (1 : k)) (-1) = 1; simp
            · simp
          rw [h1]
          have htail : (∑ j ∈ (Finset.range (n + 1)).filter (fun j => m ≤ j ∧ j ^ a = n),
              if -(j : ℤ) = -((1 : ℕ) : ℤ) then (1 : k) else 0) =
              if m = 1 ∧ n = 1 then 1 else 0 := by
            by_cases hmn : m = 1 ∧ n = 1
            · rcases hmn with ⟨rfl, rfl⟩
              rw [if_pos ⟨rfl, rfl⟩, Finset.sum_eq_single 1]
              · simp
              · intro j _ hne; rw [if_neg (by omega)]
              · intro hmem; exfalso; apply hmem
                simp [Finset.mem_filter, Finset.mem_range]
            · rw [if_neg hmn]
              apply Finset.sum_eq_zero
              intro j hj
              rw [Finset.mem_filter] at hj
              rw [if_neg]
              intro heq
              have hj1' : j = 1 := by omega
              subst hj1'
              rw [one_pow] at hj
              exact hmn ⟨by omega, hj.2.2.symm⟩
          rw [htail]
          by_cases hm1 : m = 1
          · rw [if_pos hm1, Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_X]
            by_cases hn0 : n = 0
            · simp [hn0, hm1]
            · by_cases hn1 : n = 1
              · simp [hn1, hm1]
              · simp [hn0, hn1, show ¬ (1 = n) by omega]
          · rw [if_neg hm1, Polynomial.coeff_one]
            simp [hm1]
        · rw [if_neg hj1]
          have h1 : (if n = 0 then (LaurentPolynomial.T (-1) : LaurentPolynomial k)
              else 0).coeff (-(j₀ : ℤ)) = 0 := by
            split_ifs
            · change (Finsupp.single (-1 : ℤ) (1 : k)) (-(j₀ : ℤ)) = 0
              rw [Finsupp.single_apply, if_neg (by omega)]
            · simp
          rw [h1, zero_add]
          by_cases hmj : m ≤ j₀
          · rw [if_pos hmj, Polynomial.coeff_X_pow]
            by_cases hna : n = j₀ ^ a
            · rw [if_pos hna, Finset.sum_eq_single j₀]
              · simp
              · intro j _ hne; rw [if_neg (by omega)]
              · intro hmem; exfalso; apply hmem
                simp only [Finset.mem_filter, Finset.mem_range]
                have : j₀ ≤ j₀ ^ a := Nat.le_self_pow (by omega) j₀
                exact ⟨by omega, hmj, hna.symm⟩
            · rw [if_neg hna]
              apply Finset.sum_eq_zero
              intro j hj
              rw [Finset.mem_filter] at hj
              have hne' : -(j : ℤ) ≠ -(j₀ : ℤ) := by
                intro h; apply hna; have : j = j₀ := by omega
                rw [← this]; exact hj.2.2.symm
              rw [if_neg hne']
          · rw [if_neg hmj, Polynomial.coeff_zero]
            apply Finset.sum_eq_zero
            intro j hj
            rw [Finset.mem_filter] at hj
            rw [if_neg (by omega)]
  refine ⟨?_, ?_⟩
  · intro n e he; rw [hcoeff_wildX, if_pos he]
  · intro j
    ext n
    rw [negCoeffSeries, PowerSeries.coeff_mk, hcoeff_wildX, if_neg (by omega),
      show (- -(j : ℤ)).toNat = j by omega, wildUSeries, PowerSeries.coeff_mk,
      Polynomial.coeff_coe]

private lemma wildT_oneSided_and_negCoeff (m b : ℕ) (hb : 2 ≤ b) :
    IsOneSided k (wildT k m b) ∧
    ∀ j : ℕ, negCoeffSeries k (wildT k m b) j =
      Polynomial.toPowerSeries (PowerSeries.coeff j (wildWSeries k m b)) := by
  have hcoeff_wildT : ∀ n : ℕ, ∀ e : ℤ,
      (PowerSeries.coeff n (wildT k m b)).coeff e =
        if 0 < e then 0
        else (wildWPoly k m b (-e).toNat).coeff n := by
    intro n e
    simp only [wildT, inverseX, tailSparseSeries, map_add, mul_comm PowerSeries.X,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_X, PowerSeries.coeff_mk, laurent_coeff_add]
    have hT : ∀ r : ℤ, (LaurentPolynomial.T r : LaurentPolynomial k).coeff e =
        if r = e then 1 else 0 := by
      intro r
      change (Finsupp.single r (1 : k)) e = _
      simp [Finsupp.single_apply]
    rw [laurent_coeff_sum, Finset.sum_congr rfl (fun j _ => hT _)]
    by_cases he_pos : 0 < e
    · rw [if_pos he_pos]
      have h1 : (LaurentPolynomial.T (-1) * if n = 1 then (1 : LaurentPolynomial k)
          else 0).coeff e = 0 := by
        split_ifs
        · rw [mul_one, hT, if_neg (by omega)]
        · simp
      rw [h1, zero_add]
      apply Finset.sum_eq_zero; intro j _; rw [if_neg (by omega)]
    · rw [if_neg he_pos]
      set j₀ : ℕ := (-e).toNat
      have he_eq : e = -(j₀ : ℤ) := by omega
      rw [he_eq]
      simp only [wildWPoly]
      by_cases hj0 : j₀ = 0
      · rw [hj0]
        simp only [↓reduceIte, Polynomial.coeff_zero, Nat.cast_zero, neg_zero]
        have h1 : (LaurentPolynomial.T (-1) * if n = 1 then (1 : LaurentPolynomial k)
            else 0).coeff 0 = 0 := by
          split_ifs
          · rw [mul_one]; change (Finsupp.single (-1 : ℤ) (1 : k)) 0 = 0; simp
          · simp
        rw [h1, zero_add]
        apply Finset.sum_eq_zero
        intro j hj; rw [Finset.mem_filter] at hj; rw [if_neg (by omega)]
      · rw [if_neg hj0]
        by_cases hj1 : j₀ = 1
        · rw [hj1]
          rw [if_pos rfl, Polynomial.coeff_X]
          have h1 : (LaurentPolynomial.T (-1) * if n = 1 then (1 : LaurentPolynomial k)
              else 0).coeff (-(1 : ℕ)) = if 1 = n then 1 else 0 := by
            by_cases hn1 : n = 1
            · rw [if_pos hn1, if_pos hn1.symm, mul_one]
              change (Finsupp.single (-1 : ℤ) (1 : k)) (-1) = 1; simp
            · rw [if_neg hn1, if_neg (Ne.symm hn1), mul_zero]; simp
          rw [h1]
          have h2 : (∑ j ∈ (Finset.range (n + 1)).filter (fun j => max m 2 ≤ j ∧ j ^ b = n),
              if -(j : ℤ) = -((1 : ℕ) : ℤ) then (1 : k) else 0) = 0 := by
            apply Finset.sum_eq_zero
            intro j hj; rw [Finset.mem_filter] at hj; rw [if_neg (by omega)]
          rw [h2, add_zero]
        · rw [if_neg hj1]
          have h1 : (LaurentPolynomial.T (-1) * if n = 1 then (1 : LaurentPolynomial k)
              else 0).coeff (-(j₀ : ℤ)) = 0 := by
            split_ifs
            · rw [mul_one]
              change (Finsupp.single (-1 : ℤ) (1 : k)) (-(j₀ : ℤ)) = 0
              rw [Finsupp.single_apply, if_neg (by omega)]
            · simp
          rw [h1, zero_add]
          have hmax_iff : max m 2 ≤ j₀ ↔ m ≤ j₀ := by omega
          by_cases hmj : m ≤ j₀
          · rw [if_pos hmj, Polynomial.coeff_X_pow]
            by_cases hnb : n = j₀ ^ b
            · rw [if_pos hnb, Finset.sum_eq_single j₀]
              · simp
              · intro j _ hne; rw [if_neg (by omega)]
              · intro hmem; exfalso; apply hmem
                simp only [Finset.mem_filter, Finset.mem_range]
                have : j₀ ≤ j₀ ^ b := Nat.le_self_pow (by omega) j₀
                exact ⟨by omega, hmax_iff.mpr hmj, hnb.symm⟩
            · rw [if_neg hnb]
              apply Finset.sum_eq_zero
              intro j hj; rw [Finset.mem_filter] at hj
              have hne' : -(j : ℤ) ≠ -(j₀ : ℤ) := by
                intro h; apply hnb; have : j = j₀ := by omega
                rw [← this]; exact hj.2.2.symm
              rw [if_neg hne']
          · rw [if_neg hmj, Polynomial.coeff_zero]
            apply Finset.sum_eq_zero
            intro j hj; rw [Finset.mem_filter] at hj; rw [if_neg (by omega)]
  refine ⟨?_, ?_⟩
  · intro n e he; rw [hcoeff_wildT, if_pos he]
  · intro j
    ext n
    rw [negCoeffSeries, PowerSeries.coeff_mk, hcoeff_wildT, if_neg (by omega),
      show (- -(j : ℤ)).toNat = j by omega, wildWSeries, PowerSeries.coeff_mk,
      Polynomial.coeff_coe]

private lemma negCoeffSeries_mul_of_oneSided {S₁ S₂ : Overlap k}
    (h₁ : IsOneSided k S₁) (h₂ : IsOneSided k S₂) (j : ℕ) :
    negCoeffSeries k (S₁ * S₂) j =
      ∑ uv ∈ antidiag j,
        negCoeffSeries k S₁ uv.1 * negCoeffSeries k S₂ uv.2 := by
  ext n
  simp only [negCoeffSeries, PowerSeries.coeff_mk, PowerSeries.coeff_mul, map_sum]
  rw [laurent_coeff_sum, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro pq _
  let L₁ := PowerSeries.coeff pq.1 S₁
  let L₂ := PowerSeries.coeff pq.2 S₂
  change (L₁ * L₂).coeff (-(j : ℤ)) =
    ∑ uv ∈ antidiag j, L₁.coeff (-(uv.1 : ℤ)) * L₂.coeff (-(uv.2 : ℤ))
  rw [laurent_coeff_mul]
  let actL := (laurentSupport L₁).filter (fun a => -(j : ℤ) ≤ a ∧ a ≤ 0)
  have hsub : ∑ a ∈ laurentSupport L₁, L₁.coeff a * L₂.coeff (-(j : ℤ) - a) =
      ∑ a ∈ actL, L₁.coeff a * L₂.coeff (-(j : ℤ) - a) := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro a ha hna
    have hna' : ¬ (-(j : ℤ) ≤ a ∧ a ≤ 0) := fun hc => hna (Finset.mem_filter.mpr ⟨ha, hc⟩)
    by_cases ha0 : 0 < a
    · rw [show L₁.coeff a = 0 from h₁ pq.1 a ha0, zero_mul]
    · have hb0 : 0 < -(j : ℤ) - a := by omega
      rw [show L₂.coeff (-(j : ℤ) - a) = 0 from h₂ pq.2 _ hb0, mul_zero]
  rw [hsub]
  let actR := (antidiag j).filter (fun uv => (-(uv.1 : ℤ)) ∈ laurentSupport L₁)
  have hsubR : ∑ uv ∈ antidiag j, L₁.coeff (-(uv.1 : ℤ)) * L₂.coeff (-(uv.2 : ℤ)) =
      ∑ uv ∈ actR, L₁.coeff (-(uv.1 : ℤ)) * L₂.coeff (-(uv.2 : ℤ)) := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro uv huv hnuv
    simp only [Finset.mem_filter] at hnuv
    have hz : L₁.coeff (-(uv.1 : ℤ)) = 0 :=
      not_not.mp (mt mem_laurentSupport_iff.mpr (fun hm => hnuv ⟨huv, hm⟩))
    rw [hz, zero_mul]
  rw [hsubR]
  refine Finset.sum_nbij'
    (fun a : ℤ => ((-a).toNat, j - (-a).toNat))
    (fun uv : ℕ × ℕ => -(uv.1 : ℤ)) ?_ ?_ ?_ ?_ ?_
  · intro a ha
    simp only [actL, actR, Finset.mem_filter, mem_antidiag] at ha ⊢
    refine ⟨by omega, ?_⟩
    convert ha.1 using 1; omega
  · intro uv huv
    simp only [actL, actR, Finset.mem_filter, mem_antidiag] at huv ⊢
    exact ⟨huv.2, by omega, by omega⟩
  · intro a ha
    simp only [actL, Finset.mem_filter] at ha; omega
  · intro uv huv
    simp only [actR, Finset.mem_filter, mem_antidiag] at huv
    ext <;> omega
  · intro a ha
    simp only [actL, Finset.mem_filter] at ha
    congr 2 <;> omega

private lemma wildTransition_oneSided_and_psi (m a b : ℕ)
    (hm : 1 ≤ m) (ha : 2 ≤ a) (hb : 2 ≤ b) (h : Chart k) :
    let φ := wildTransition k m a b hm (by omega) (by omega)
    IsOneSided k (φ (toOverlap k h)) ∧
    ∀ j : ℕ, negCoeffSeries k (φ (toOverlap k h)) j =
      Polynomial.toPowerSeries (PowerSeries.coeff j (wildPsi k m a b h)) := by
  rcases wildTransition_spec (k := k) m a b hm (by omega) (by omega) with
    ⟨hφx, hφt, hφcont, _⟩
  set φ := wildTransition k m a b hm (by omega) (by omega)
  have hX := wildX_oneSided_and_negCoeff (k := k) m a hm ha
  have hT := wildT_oneSided_and_negCoeff (k := k) m b hb
  have hpowX : ∀ r : ℕ, IsOneSided k ((wildX k m a) ^ r) ∧
      ∀ j : ℕ, negCoeffSeries k ((wildX k m a) ^ r) j =
        Polynomial.toPowerSeries (PowerSeries.coeff j (wildUSeries k m a ^ r)) := by
    intro r
    induction r with
    | zero =>
      refine ⟨?_, ?_⟩
      · intro n e he
        rw [pow_zero, PowerSeries.coeff_one]
        split_ifs
        · change (Finsupp.single (0 : ℤ) (1 : k)) e = 0
          rw [Finsupp.single_apply, if_neg (by omega)]
        · simp
      · intro j; ext n
        rw [pow_zero, pow_zero, negCoeffSeries, PowerSeries.coeff_mk, PowerSeries.coeff_one,
          PowerSeries.coeff_one, Polynomial.coeff_coe]
        by_cases hj : j = 0
        · subst hj
          by_cases hn : n = 0
          · subst hn
            simp only [if_true]
            change (Finsupp.single (0 : ℤ) (1 : k)) 0 = (1 : Polynomial k).coeff 0
            simp
          · simp [hn, Polynomial.coeff_one]
        · rw [if_neg hj, Polynomial.coeff_zero]
          by_cases hn : n = 0
          · subst hn; rw [if_pos rfl]
            change (Finsupp.single (0 : ℤ) (1 : k)) (-(j : ℤ)) = 0
            rw [Finsupp.single_apply, if_neg (by omega)]
          · simp [hn]
    | succ r ih =>
      refine ⟨by rw [pow_succ]; exact isOneSided_mul ih.1 hX.1, ?_⟩
      intro j
      rw [pow_succ, pow_succ, negCoeffSeries_mul_of_oneSided ih.1 hX.1,
        PowerSeries.coeff_mul]
      rw [show (Polynomial.toPowerSeries : Polynomial k → PowerSeries k) =
        ⇑(Polynomial.coeToPowerSeries.ringHom (R := k)) from rfl, map_sum]
      apply Finset.sum_congr rfl
      intro uv _
      rw [ih.2, hX.2]; exact (Polynomial.coeToPowerSeries.ringHom.map_mul _ _).symm
  have hpowT : ∀ r : ℕ, IsOneSided k ((wildT k m b) ^ r) ∧
      ∀ j : ℕ, negCoeffSeries k ((wildT k m b) ^ r) j =
        Polynomial.toPowerSeries (PowerSeries.coeff j (wildWSeries k m b ^ r)) := by
    intro r
    induction r with
    | zero =>
      refine ⟨?_, ?_⟩
      · intro n e he
        rw [pow_zero, PowerSeries.coeff_one]
        split_ifs
        · change (Finsupp.single (0 : ℤ) (1 : k)) e = 0
          rw [Finsupp.single_apply, if_neg (by omega)]
        · simp
      · intro j; ext n
        rw [pow_zero, pow_zero, negCoeffSeries, PowerSeries.coeff_mk, PowerSeries.coeff_one,
          PowerSeries.coeff_one, Polynomial.coeff_coe]
        by_cases hj : j = 0
        · subst hj
          by_cases hn : n = 0
          · subst hn
            simp only [if_true]
            change (Finsupp.single (0 : ℤ) (1 : k)) 0 = (1 : Polynomial k).coeff 0
            simp
          · simp [hn, Polynomial.coeff_one]
        · rw [if_neg hj, Polynomial.coeff_zero]
          by_cases hn : n = 0
          · subst hn; rw [if_pos rfl]
            change (Finsupp.single (0 : ℤ) (1 : k)) (-(j : ℤ)) = 0
            rw [Finsupp.single_apply, if_neg (by omega)]
          · simp [hn]
    | succ r ih =>
      refine ⟨by rw [pow_succ]; exact isOneSided_mul ih.1 hT.1, ?_⟩
      intro j
      rw [pow_succ, pow_succ, negCoeffSeries_mul_of_oneSided ih.1 hT.1,
        PowerSeries.coeff_mul]
      rw [show (Polynomial.toPowerSeries : Polynomial k → PowerSeries k) =
        ⇑(Polynomial.coeToPowerSeries.ringHom (R := k)) from rfl, map_sum]
      apply Finset.sum_congr rfl
      intro uv _
      rw [ih.2, hT.2]; exact (Polynomial.coeToPowerSeries.ringHom.map_mul _ _).symm
  have hpoly : ∀ (p : Polynomial k) (s : ℕ),
      IsOneSided k (φ (toOverlap k (PowerSeries.C p * PowerSeries.X ^ s))) ∧
      ∀ j : ℕ, negCoeffSeries k (φ (toOverlap k (PowerSeries.C p * PowerSeries.X ^ s))) j =
        ∑ r ∈ Finset.range (p.natDegree + 1),
          (Polynomial.C (p.coeff r) *
            PowerSeries.coeff j (wildUSeries k m a ^ r * wildWSeries k m b ^ s) :
            PowerSeries k) := by
    intro p s
    have hp_eq : p = ∑ r ∈ Finset.range (p.natDegree + 1),
        Polynomial.C (p.coeff r) * Polynomial.X ^ r := by
      simpa using Polynomial.as_sum_range_C_mul_X_pow p
    have hexp : φ (toOverlap k (PowerSeries.C p * PowerSeries.X ^ s)) =
        ∑ r ∈ Finset.range (p.natDegree + 1),
          algebraMap k (Overlap k) (p.coeff r) * (wildX k m a ^ r * wildT k m b ^ s) := by
      conv_lhs => rw [hp_eq]
      simp only [map_mul, map_sum, map_pow, Finset.sum_mul, toOverlap_X, toOverlap_C_X,
        ← algebraMap_chart_apply, toOverlap_algebraMap, AlgEquiv.commutes, hφx, hφt, mul_assoc]
    rw [hexp]
    refine ⟨?_, ?_⟩
    · intro n e he
      rw [map_sum, laurent_coeff_sum]
      apply Finset.sum_eq_zero
      intro r _
      rw [algebraMap_overlap_apply, PowerSeries.coeff_C_mul,
        ← LaurentPolynomial.smul_eq_C_mul, laurent_coeff_smul,
        isOneSided_mul (hpowX r).1 (hpowT s).1 n e he, mul_zero]
    · intro j
      ext n
      simp only [negCoeffSeries, PowerSeries.coeff_mk, map_sum, laurent_coeff_sum,
        algebraMap_overlap_apply, PowerSeries.coeff_C_mul, ← LaurentPolynomial.smul_eq_C_mul,
        laurent_coeff_smul]
      apply Finset.sum_congr rfl
      intro r _
      have hmul := congrArg (PowerSeries.coeff n)
        (negCoeffSeries_mul_of_oneSided (hpowX r).1 (hpowT s).1 j)
      rw [negCoeffSeries, PowerSeries.coeff_mk] at hmul
      have hcs : Polynomial.toPowerSeries
          (PowerSeries.coeff j (wildUSeries k m a ^ r * wildWSeries k m b ^ s)) =
          ∑ uv ∈ antidiag j,
            negCoeffSeries k (wildX k m a ^ r) uv.1 *
              negCoeffSeries k (wildT k m b ^ s) uv.2 := by
        rw [PowerSeries.coeff_mul]
        rw [show (Polynomial.toPowerSeries : Polynomial k → PowerSeries k) =
          ⇑(Polynomial.coeToPowerSeries.ringHom (R := k)) from rfl, map_sum]
        apply Finset.sum_congr rfl
        intro uv _
        rw [(hpowX r).2, (hpowT s).2]
        exact Polynomial.coeToPowerSeries.ringHom.map_mul _ _
      rw [hmul, ← hcs]
      have hpr : PowerSeries.coeff n
          (Polynomial.toPowerSeries
            (Polynomial.C (p.coeff r) *
              PowerSeries.coeff j (wildUSeries k m a ^ r * wildWSeries k m b ^ s))) =
          p.coeff r * PowerSeries.coeff n
            (Polynomial.toPowerSeries
              (PowerSeries.coeff j (wildUSeries k m a ^ r * wildWSeries k m b ^ s))) := by
        rw [Polynomial.coeff_coe, Polynomial.coeff_C_mul, Polynomial.coeff_coe]
      have hpm : Polynomial.toPowerSeries
          (Polynomial.C (p.coeff r) *
            PowerSeries.coeff j (wildUSeries k m a ^ r * wildWSeries k m b ^ s)) =
          Polynomial.toPowerSeries (Polynomial.C (p.coeff r)) *
            Polynomial.toPowerSeries
              (PowerSeries.coeff j (wildUSeries k m a ^ r * wildWSeries k m b ^ s)) :=
        Polynomial.coeToPowerSeries.ringHom.map_mul _ _
      rw [← hpr, hpm]
  have htrunc_eq : ∀ n : ℕ,
      PowerSeries.coeff n (φ (toOverlap k h)) =
        ∑ s ∈ Finset.range (n + 1),
          PowerSeries.coeff n
            (φ (toOverlap k (PowerSeries.C (PowerSeries.coeff s h) * PowerSeries.X ^ s))) := by
    intro n
    let htr : Chart k :=
      ∑ s ∈ Finset.range (n + 1), PowerSeries.C (PowerSeries.coeff s h) * PowerSeries.X ^ s
    have hmod : ∀ r < n + 1,
        PowerSeries.coeff r (toOverlap k h) = PowerSeries.coeff r (toOverlap k htr) := by
      intro r hr
      rw [coeff_toOverlap, coeff_toOverlap]
      congr 1
      simp only [htr, map_sum, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
      rw [Finset.sum_eq_single r]
      · simp
      · intro s _ hne; simp [Ne.symm hne]
      · intro hmem; exact absurd (Finset.mem_range.mpr hr) hmem
    change PowerSeries.coeff n (φ.toAlgHom (toOverlap k h)) = _
    rw [hφcont (n + 1) _ _ hmod n (Nat.lt_succ_self n)]
    simp [htr, map_sum]
  refine ⟨?_, ?_⟩
  · intro n e he
    rw [htrunc_eq n, laurent_coeff_sum]
    apply Finset.sum_eq_zero
    intro s _
    exact (hpoly (PowerSeries.coeff s h) s).1 n e he
  · intro j
    ext n
    rw [negCoeffSeries, PowerSeries.coeff_mk, htrunc_eq n, laurent_coeff_sum]
    let M₁ := max j n
    let M₂ := max j ((Finset.range (M₁ + 1)).sup
      (fun s => (PowerSeries.coeff s h).natDegree))
    rw [coeff_wildPsi_eq_sum m a b h j M₁ M₂ (le_max_left _ _) (le_max_left _ _),
      Polynomial.coeff_coe, Polynomial.finsetSum_coeff, Finset.sum_product]
    symm
    trans (∑ s ∈ Finset.range (n + 1), ∑ r ∈ Finset.range (M₂ + 1),
        (Polynomial.C ((PowerSeries.coeff s h).coeff r) *
          PowerSeries.coeff j (wildUSeries k m a ^ r * wildWSeries k m b ^ s)).coeff n)
    · symm
      refine Finset.sum_subset (Finset.range_mono (by dsimp only [M₁]; omega)) fun s _ hs => ?_
      rw [Finset.mem_range] at hs
      apply Finset.sum_eq_zero
      intro r _
      rw [Polynomial.coeff_C_mul]
      have hzero : (PowerSeries.coeff j
          (wildUSeries k m a ^ r * wildWSeries k m b ^ s)).coeff n = 0 := by
        have hw0 : PowerSeries.coeff n (wildT k m b ^ s) = 0 :=
          coeff_pow_eq_zero_of_lt _ (wildT_constantCoeff m b (by omega)) (by omega)
        have h1 := congrArg (PowerSeries.coeff n)
          (negCoeffSeries_mul_of_oneSided (hpowX r).1 (hpowT s).1 j)
        have h2 : PowerSeries.coeff n (negCoeffSeries k (wildX k m a ^ r * wildT k m b ^ s) j) =
            0 := by
          simp only [negCoeffSeries, PowerSeries.coeff_mk, PowerSeries.coeff_mul]
          rw [laurent_coeff_sum]
          apply Finset.sum_eq_zero
          intro uv huv
          rw [mem_antidiag] at huv
          rw [coeff_pow_eq_zero_of_lt _ (wildT_constantCoeff m b (by omega))
            (show uv.2 < s by omega), mul_zero]; simp
        rw [h2] at h1
        have h3 : Polynomial.toPowerSeries (PowerSeries.coeff j
            (wildUSeries k m a ^ r * wildWSeries k m b ^ s)) =
            ∑ uv ∈ antidiag j,
              negCoeffSeries k (wildX k m a ^ r) uv.1 *
                negCoeffSeries k (wildT k m b ^ s) uv.2 := by
          rw [PowerSeries.coeff_mul]
          rw [show (Polynomial.toPowerSeries : Polynomial k → PowerSeries k) =
            ⇑(Polynomial.coeToPowerSeries.ringHom (R := k)) from rfl, map_sum]
          apply Finset.sum_congr rfl
          intro uv _; rw [(hpowX r).2, (hpowT s).2]
          exact Polynomial.coeToPowerSeries.ringHom.map_mul _ _
        rw [← Polynomial.coeff_coe, h3, ← h1]
      rw [hzero, mul_zero]
    · apply Finset.sum_congr rfl
      intro s hs
      have hp := congrArg (PowerSeries.coeff n) ((hpoly (PowerSeries.coeff s h) s).2 j)
      simp only [negCoeffSeries, PowerSeries.coeff_mk, map_sum] at hp
      rw [hp]
      trans (∑ r ∈ Finset.range ((PowerSeries.coeff s h).natDegree + 1),
          (Polynomial.C ((PowerSeries.coeff s h).coeff r) *
            PowerSeries.coeff j (wildUSeries k m a ^ r * wildWSeries k m b ^ s)).coeff n)
      · symm
        apply Finset.sum_subset
        · apply Finset.range_mono
          have hsM : s ∈ Finset.range (M₁ + 1) :=
            Finset.mem_range.mpr (by rw [Finset.mem_range] at hs; simp [M₁]; omega)
          have hle : (PowerSeries.coeff s h).natDegree ≤ M₂ :=
            le_trans (Finset.le_sup (f := fun t => (PowerSeries.coeff t h).natDegree) hsM)
              (le_max_right _ _)
          omega
        · intro r _ hr
          rw [Finset.mem_range] at hr
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_of_succ_le (Nat.not_lt.mp hr)),
            map_zero, zero_mul, Polynomial.coeff_zero]
      · apply Finset.sum_congr rfl
        intro r _
        have hpm : Polynomial.toPowerSeries
            (Polynomial.C ((PowerSeries.coeff s h).coeff r) *
              PowerSeries.coeff j (wildUSeries k m a ^ r * wildWSeries k m b ^ s)) =
            Polynomial.toPowerSeries (Polynomial.C ((PowerSeries.coeff s h).coeff r)) *
              Polynomial.toPowerSeries
                (PowerSeries.coeff j (wildUSeries k m a ^ r * wildWSeries k m b ^ s)) :=
          Polynomial.coeToPowerSeries.ringHom.map_mul _ _
        rw [← Polynomial.coeff_coe, hpm]

private lemma wildPsi_injective (m a b : ℕ) (h₁ h₂ : Chart k)
    (heq : wildPsi k m a b h₁ = wildPsi k m a b h₂) : h₁ = h₂ := by
  suffices h0 : ∀ h : Chart k, wildPsi k m a b h = 0 → h = 0 by
    have hsub : wildPsi k m a b (h₁ - h₂) = 0 := by
      have : wildPsi k m a b (h₁ - h₂) + wildPsi k m a b h₂ =
          0 + wildPsi k m a b h₂ := by
        rw [← wildPsi_add, sub_add_cancel, heq, zero_add]
      exact add_right_cancel this
    exact sub_eq_zero.mp (h0 _ hsub)
  intro h hpsi
  classical
  by_contra hne
  have hex : ∃ d : ℕ, ∃ n ≤ d, (PowerSeries.coeff n h).coeff (d - n) ≠ 0 := by
    rcases firstTIndex_spec hne with ⟨n, hn, _⟩
    rcases firstXIndex_spec hn with ⟨r, hr, _⟩
    exact ⟨n + r, n, by omega, by simpa using hr⟩
  let d₀ := Nat.find hex
  have hd₀_spec : ∃ n ≤ d₀, (PowerSeries.coeff n h).coeff (d₀ - n) ≠ 0 := Nat.find_spec hex
  have hd₀_min : ∀ n r : ℕ, n + r < d₀ → (PowerSeries.coeff n h).coeff r = 0 := by
    intro n r hlt
    by_contra hnr
    exact Nat.find_min hex hlt ⟨n, by omega, by simpa using hnr⟩
  have hcd := congrArg (PowerSeries.coeff d₀) hpsi
  rw [map_zero, wildPsi, PowerSeries.coeff_mk] at hcd
  have hdiag : ∀ n r : ℕ, n + r = d₀ →
      PowerSeries.coeff d₀ (wildUSeries k m a ^ r * wildWSeries k m b ^ n) =
        (wildUPoly k m a 1) ^ r * Polynomial.X ^ n := by
    intro n r hnr
    rw [PowerSeries.coeff_mul, Finset.sum_eq_single (r, n)]
    · rw [coeff_diag_pow _ (wildUSeries_constantCoeff m a) r,
        coeff_diag_pow _ (wildWSeries_constantCoeff m b) n]
      simp [wildUSeries, wildWSeries, wildWPoly]
    · intro p hp hne'
      rw [mem_antidiag] at hp
      by_cases h1 : p.1 < r
      · rw [coeff_pow_eq_zero_of_lt _ (wildUSeries_constantCoeff m a) h1, zero_mul]
      · have hne1 : p.1 ≠ r := fun h => hne' (Prod.ext h (by omega))
        rw [coeff_pow_eq_zero_of_lt _ (wildWSeries_constantCoeff m b) (by omega), mul_zero]
    · intro hm; exact (hm (mem_antidiag.mpr (by omega))).elim
  have hsum_eq :
      ∑ nr ∈ (Finset.range (d₀ + 1)) ×ˢ (Finset.range (d₀ + 1)),
        Polynomial.C ((PowerSeries.coeff nr.1 h).coeff nr.2) *
          PowerSeries.coeff d₀ (wildUSeries k m a ^ nr.2 * wildWSeries k m b ^ nr.1) =
      ∑ n ∈ Finset.range (d₀ + 1),
        Polynomial.C ((PowerSeries.coeff n h).coeff (d₀ - n)) *
          ((wildUPoly k m a 1) ^ (d₀ - n) * Polynomial.X ^ n) := by
    let diag := ((Finset.range (d₀ + 1)) ×ˢ (Finset.range (d₀ + 1))).filter
      (fun nr => nr.1 + nr.2 = d₀)
    trans (∑ nr ∈ diag,
        Polynomial.C ((PowerSeries.coeff nr.1 h).coeff nr.2) *
          PowerSeries.coeff d₀ (wildUSeries k m a ^ nr.2 * wildWSeries k m b ^ nr.1))
    · symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro nr _ hnd
      simp only [Finset.mem_filter] at hnd
      by_cases hlt : nr.1 + nr.2 < d₀
      · rw [hd₀_min nr.1 nr.2 hlt, map_zero, zero_mul]
      · have hgt : d₀ < nr.1 + nr.2 := by
          by_contra hle
          exact hnd ⟨‹_›, by omega⟩
        rw [coeff_wildUW_zero_of_lt m a b nr.1 nr.2 d₀ hgt, mul_zero]
    · apply Finset.sum_nbij' (fun nr => nr.1) (fun n => (n, d₀ - n))
      · intro nr hnr
        simp only [diag, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hnr ⊢
        exact hnr.1.1
      · intro n hn
        simp only [diag, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hn ⊢
        omega
      · intro nr hnr
        simp only [diag, Finset.mem_filter] at hnr
        ext; · rfl
        · dsimp; omega
      · intro _ _; rfl
      · intro nr hnr
        simp only [diag, Finset.mem_filter] at hnr
        rw [hdiag nr.1 nr.2 hnr.2, show d₀ - nr.1 = nr.2 by omega]
  rw [hsum_eq] at hcd
  -- Linear independence of {u₁(t)^{d₀ - n} t^n : 0 ≤ n ≤ d₀} since u₁(0) = 1.
  have hu₁0 : (wildUPoly k m a 1).coeff 0 = 1 := by
    simp only [wildUPoly, if_neg one_ne_zero, ↓reduceIte]
    split_ifs <;> simp
  have hlin : ∀ (N : ℕ) (c : ℕ → k) (E : ℕ), N ≤ E →
      ∑ n ∈ Finset.range (N + 1),
        Polynomial.C (c n) * ((wildUPoly k m a 1) ^ (E - n) * Polynomial.X ^ n) = 0 →
      ∀ n ≤ N, c n = 0 := by
    intro N
    induction N with
    | zero =>
      intro c E _ hs n hn
      have hn0 : n = 0 := by omega
      subst hn0
      rw [Finset.range_one, Finset.sum_singleton, Nat.sub_zero, pow_zero, mul_one] at hs
      have hc0 := congrArg (fun P : Polynomial k => P.coeff 0) hs
      have hpow0 : ∀ t : ℕ, ((wildUPoly k m a 1) ^ t).coeff 0 = 1 := by
        intro t
        induction t with
        | zero => simp
        | succ t iht =>
          rw [pow_succ, Polynomial.mul_coeff_zero, iht, hu₁0, mul_one]
      rw [Polynomial.coeff_C_mul, hpow0, mul_one, Polynomial.coeff_zero] at hc0
      exact hc0
    | succ N ih =>
      intro c E hE hs
      have hc0 : c 0 = 0 := by
        have h0 := congrArg (fun P : Polynomial k => P.coeff 0) hs
        rw [Polynomial.finsetSum_coeff, Polynomial.coeff_zero, Finset.sum_eq_single 0] at h0
        · have hpow0 : ∀ t : ℕ, ((wildUPoly k m a 1) ^ t).coeff 0 = 1 := by
            intro t
            induction t with
            | zero => simp
            | succ t iht => rw [pow_succ, Polynomial.mul_coeff_zero, iht, hu₁0, mul_one]
          simpa [hpow0] using h0
        · intro n _ hne
          obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
          rw [pow_succ, ← mul_assoc, ← mul_assoc, Polynomial.coeff_mul_X_zero]
        · simp
      rw [Finset.sum_range_succ', hc0, map_zero, zero_mul, add_zero] at hs
      have hfactor :
          (∑ n ∈ Finset.range (N + 1),
            Polynomial.C (c (n + 1)) *
              ((wildUPoly k m a 1) ^ (E - 1 - n) * Polynomial.X ^ n)) * Polynomial.X = 0 := by
        rw [Finset.sum_mul]
        rw [← hs]
        apply Finset.sum_congr rfl
        intro n _
        rw [show E - 1 - n = E - (n + 1) by omega, mul_assoc, mul_assoc, ← pow_succ]
      have htail := (mul_eq_zero.mp hfactor).resolve_right Polynomial.X_ne_zero
      have hrec := ih (fun n => c (n + 1)) (E - 1) (by omega) htail
      intro n hn
      cases n with
      | zero => exact hc0
      | succ n => exact hrec n (by omega)
  have hall := hlin d₀ (fun n => (PowerSeries.coeff n h).coeff (d₀ - n)) d₀ le_rfl hcd
  rcases hd₀_spec with ⟨n, hn, hne'⟩
  exact hne' (hall n hn)

/-! ### Piecewise-convex degree envelope and single-giant-jump Hasse window isolation -/

private def degEnvelope (d K S : ℕ) : ℕ :=
  (S / K) * K ^ d + (S % K) ^ d

private lemma pow_add_superadd (d x y : ℕ) (hd : 1 ≤ d) :
    x ^ d + y ^ d ≤ (x + y) ^ d := by
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
  induction d' with
  | zero => simp
  | succ d' ih =>
    calc x ^ (d' + 2) + y ^ (d' + 2)
        = x * x ^ (d' + 1) + y * y ^ (d' + 1) := by ring
      _ ≤ (x + y) * x ^ (d' + 1) + (x + y) * y ^ (d' + 1) :=
          Nat.add_le_add (Nat.mul_le_mul_right _ (by omega)) (Nat.mul_le_mul_right _ (by omega))
      _ = (x + y) * (x ^ (d' + 1) + y ^ (d' + 1)) := by ring
      _ ≤ (x + y) * (x + y) ^ (d' + 1) := Nat.mul_le_mul_left _ (ih (by omega))
      _ = (x + y) ^ (d' + 2) := by ring

private lemma pow_succ_sub_mono {d u v : ℕ} (huv : u ≤ v) :
    (u + 1) ^ d - u ^ d ≤ (v + 1) ^ d - v ^ d := by
  have hexp : ∀ x : ℕ, (x + 1) ^ d - x ^ d = ∑ i ∈ Finset.range d, x ^ i * d.choose i := by
    intro x
    rw [add_pow]
    simp_rw [one_pow, mul_one]
    rw [Finset.sum_range_succ, Nat.choose_self]
    change ∑ i ∈ Finset.range d, x ^ i * d.choose i + x ^ d * 1 - x ^ d = _
    rw [mul_one, add_tsub_cancel_right]
  rw [hexp, hexp]
  apply Finset.sum_le_sum
  intro i _
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left huv i)

private lemma pow_sub_telescope (d x m : ℕ) :
    (x + m) ^ d - x ^ d = ∑ t ∈ Finset.range m, ((x + t + 1) ^ d - (x + t) ^ d) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ← ih]
    have h1 : x ^ d ≤ (x + m) ^ d := Nat.pow_le_pow_left (by omega) d
    have h2 : (x + m) ^ d ≤ (x + m + 1) ^ d := Nat.pow_le_pow_left (by omega) d
    rw [show x + (m + 1) = x + m + 1 by omega]
    omega

private lemma pow_succ_sub_ge (d u : ℕ) (hd : 1 ≤ d) :
    d * u ^ (d - 1) ≤ (u + 1) ^ d - u ^ d := by
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
  rw [add_pow]
  simp_rw [one_pow, mul_one]
  rw [Finset.sum_range_succ, Nat.choose_self]
  change _ ≤ ∑ i ∈ Finset.range (d' + 1), u ^ i * (d' + 1).choose i + u ^ (d' + 1) * 1 -
    u ^ (d' + 1)
  have hcan : ∑ i ∈ Finset.range (d' + 1), u ^ i * (d' + 1).choose i + u ^ (d' + 1) * 1 -
      u ^ (d' + 1) = ∑ i ∈ Finset.range (d' + 1), u ^ i * (d' + 1).choose i := by
    rw [mul_one]; exact Nat.add_sub_cancel _ _
  rw [hcan, Finset.sum_range_succ]
  have hge : u ^ d' * (d' + 1).choose d' ≤
      ∑ i ∈ Finset.range d', u ^ i * (d' + 1).choose i + u ^ d' * (d' + 1).choose d' :=
    Nat.le_add_left _ _
  refine le_trans ?_ hge
  rw [Nat.add_sub_cancel, Nat.choose_succ_self_right, mul_comm]

private lemma pow_sub_ge_mul (d x m : ℕ) (hd : 1 ≤ d) :
    m * (d * x ^ (d - 1)) ≤ (x + m) ^ d - x ^ d := by
  rw [pow_sub_telescope]
  calc m * (d * x ^ (d - 1))
      = ∑ _t ∈ Finset.range m, d * x ^ (d - 1) := by simp
    _ ≤ ∑ t ∈ Finset.range m, ((x + t + 1) ^ d - (x + t) ^ d) := by
        apply Finset.sum_le_sum
        intro t _
        exact le_trans (pow_succ_sub_ge d x hd) (pow_succ_sub_mono (by omega))

private lemma degEnvelope_superadd (d K S₁ S₂ : ℕ) (hd : 1 ≤ d) (hK : 1 ≤ K) :
    degEnvelope d K S₁ + degEnvelope d K S₂ ≤ degEnvelope d K (S₁ + S₂) := by
  let q₁ := S₁ / K; let r₁ := S₁ % K
  let q₂ := S₂ / K; let r₂ := S₂ % K
  have h1 : S₁ = q₁ * K + r₁ := by simp [q₁, r₁, mul_comm, Nat.div_add_mod]
  have h2 : S₂ = q₂ * K + r₂ := by simp [q₂, r₂, mul_comm, Nat.div_add_mod]
  have hr₁ : r₁ < K := Nat.mod_lt S₁ hK
  have hr₂ : r₂ < K := Nat.mod_lt S₂ hK
  by_cases hsum : r₁ + r₂ < K
  · have hq : (S₁ + S₂) / K = q₁ + q₂ := by
      rw [show S₁ + S₂ = (r₁ + r₂) + (q₁ + q₂) * K by linarith,
        Nat.add_mul_div_right _ _ hK, Nat.div_eq_of_lt hsum, zero_add]
    have hr : (S₁ + S₂) % K = r₁ + r₂ := by
      rw [show S₁ + S₂ = (r₁ + r₂) + (q₁ + q₂) * K by linarith,
        Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hsum]
    simp only [degEnvelope, hq, hr]
    change q₁ * K ^ d + r₁ ^ d + (q₂ * K ^ d + r₂ ^ d) ≤ (q₁ + q₂) * K ^ d + (r₁ + r₂) ^ d
    have := pow_add_superadd d r₁ r₂ hd
    linarith
  · have hsum' : r₁ + r₂ - K < K := by omega
    have hq : (S₁ + S₂) / K = q₁ + q₂ + 1 := by
      rw [show S₁ + S₂ = (r₁ + r₂ - K) + (q₁ + q₂ + 1) * K by
          have : K ≤ r₁ + r₂ := by omega
          zify [this]; linarith,
        Nat.add_mul_div_right _ _ hK, Nat.div_eq_of_lt hsum', zero_add]
    have hr : (S₁ + S₂) % K = r₁ + r₂ - K := by
      rw [show S₁ + S₂ = (r₁ + r₂ - K) + (q₁ + q₂ + 1) * K by
          have : K ≤ r₁ + r₂ := by omega
          zify [this]; linarith,
        Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hsum']
    simp only [degEnvelope, hq, hr]
    change q₁ * K ^ d + r₁ ^ d + (q₂ * K ^ d + r₂ ^ d) ≤
      (q₁ + q₂ + 1) * K ^ d + (r₁ + r₂ - K) ^ d
    have hconv : r₂ ^ d - (r₁ + r₂ - K) ^ d ≤ K ^ d - r₁ ^ d := by
      let m := K - r₁
      have hK_eq : K = r₁ + m := by omega
      have hr₂_eq : r₂ = (r₁ + r₂ - K) + m := by omega
      have hL1 : r₂ ^ d - (r₁ + r₂ - K) ^ d =
          ∑ t ∈ Finset.range m, ((r₁ + r₂ - K + t + 1) ^ d - (r₁ + r₂ - K + t) ^ d) := by
        have := pow_sub_telescope d (r₁ + r₂ - K) m
        rwa [← hr₂_eq] at this
      have hR1 : K ^ d - r₁ ^ d =
          ∑ t ∈ Finset.range m, ((r₁ + t + 1) ^ d - (r₁ + t) ^ d) := by
        have := pow_sub_telescope d r₁ m
        rwa [← hK_eq] at this
      rw [hL1, hR1]
      apply Finset.sum_le_sum
      intro t _
      exact pow_succ_sub_mono (by omega)
    have hle1 : (r₁ + r₂ - K) ^ d ≤ r₂ ^ d := Nat.pow_le_pow_left (by omega) d
    have hle2 : r₁ ^ d ≤ K ^ d := Nat.pow_le_pow_left (by omega) d
    have hcr : r₁ ^ d + r₂ ^ d ≤ K ^ d + (r₁ + r₂ - K) ^ d := by omega
    linarith

private lemma degEnvelope_of_le (d K s : ℕ) (hK : 1 ≤ K) (hs : s ≤ K) :
    s ^ d ≤ degEnvelope d K s := by
  by_cases heq : s = K
  · subst heq
    simp [degEnvelope, Nat.div_self hK]
  · have hlt : s < K := by omega
    simp [degEnvelope, Nat.div_eq_of_lt hlt, Nat.mod_eq_of_lt hlt]

private lemma t_window_small_bound {a b q M' MP L R S : ℕ}
    (ha : 2 ≤ a) (hab : a < b) (hq : 1 ≤ q)
    (hL : 4 * ((q + M' + 1) ^ b + MP + 4) ≤ L)
    (hsum : R + q * S ≤ q * L + M') :
    q * degEnvelope b (L - 1) S + R ^ a + MP < q * L ^ b := by
  have hb : 3 ≤ b := by omega
  have hK : 1 ≤ L - 1 := by
    have : 1 ≤ (q + M' + 1) ^ b := Nat.one_le_pow b _ (by omega)
    omega
  by_cases hS : L - 1 ≤ S
  · let Δ : ℕ := S - (L - 1)
    have hqΔ : q * Δ ≤ q + M' := by
      have : q * (L - 1) + q * Δ = q * S := by rw [← mul_add]; congr 1; omega
      have : q * (L - 1) + q = q * L := by
        rw [← Nat.mul_succ]; congr 1; omega
      linarith
    have hΔ_le : Δ ≤ M' + 1 := by
      have : 1 * Δ ≤ q * Δ := Nat.mul_le_mul_right Δ hq
      have : q * Δ ≤ q * (M' + 1) := by nlinarith
      exact Nat.le_of_mul_le_mul_left this hq
    have hΔ_lt : Δ < L - 1 := by
      have h1 : M' + 1 ≤ (q + M' + 1) ^ b :=
        le_trans (by omega) (Nat.le_self_pow (by omega) (q + M' + 1))
      omega
    have hR_le : R ≤ q + M' := by
      have : q * (L - 1) ≤ q * S := Nat.mul_le_mul_left q hS
      have : q * (L - 1) + q = q * L := by rw [← Nat.mul_succ]; congr 1; omega
      omega
    have henv : degEnvelope b (L - 1) S = (L - 1) ^ b + Δ ^ b := by
      have hSeq : S = Δ + (L - 1) := by omega
      have hdiv : S / (L - 1) = 1 := by
        rw [hSeq, Nat.add_div_right _ hK, Nat.div_eq_of_lt hΔ_lt]
      have hmod : S % (L - 1) = Δ := by
        rw [hSeq, Nat.add_mod_right, Nat.mod_eq_of_lt hΔ_lt]
      rw [degEnvelope, hdiv, hmod, one_mul]
    rw [henv, mul_add]
    have hgap : q * (b * (L - 1) ^ (b - 1)) ≤ q * L ^ b - q * (L - 1) ^ b := by
      rw [← Nat.mul_sub_left_distrib]
      apply Nat.mul_le_mul_left
      have := pow_succ_sub_ge b (L - 1) (by omega)
      rwa [show L - 1 + 1 = L by omega] at this
    have hlin_gap : q * (L - 1) ≤ q * (b * (L - 1) ^ (b - 1)) := by
      apply Nat.mul_le_mul_left
      calc L - 1 = 1 * (L - 1) ^ 1 := by simp
        _ ≤ b * (L - 1) ^ (b - 1) :=
            Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right hK (by omega))
    have hΔb : Δ ^ b ≤ (q + M' + 1) ^ b := Nat.pow_le_pow_left (by omega) b
    have hRa : R ^ a ≤ (q + M' + 1) ^ b :=
      le_trans (Nat.pow_le_pow_left (by omega) a)
        (Nat.pow_le_pow_right (by omega) (by omega))
    have hrest : q * Δ ^ b + R ^ a + MP < q * (L - 1) := by
      calc q * Δ ^ b + R ^ a + MP
          ≤ q * (q + M' + 1) ^ b + q * (q + M' + 1) ^ b + q * MP := by
            have : 1 * R ^ a ≤ q * (q + M' + 1) ^ b := Nat.mul_le_mul hq hRa
            have : 1 * MP ≤ q * MP := Nat.mul_le_mul_right MP hq
            have : q * Δ ^ b ≤ q * (q + M' + 1) ^ b := Nat.mul_le_mul_left q hΔb
            linarith
        _ = q * (2 * (q + M' + 1) ^ b + MP) := by ring
        _ < q * (L - 1) := by
            apply Nat.mul_lt_mul_of_pos_left _ hq
            omega
    have hle_pow : q * (L - 1) ^ b ≤ q * L ^ b :=
      Nat.mul_le_mul_left q (Nat.pow_le_pow_left (by omega) b)
    omega
  · have hSlt : S < L - 1 := by omega
    have henv : degEnvelope b (L - 1) S = S ^ b := by
      simp [degEnvelope, Nat.div_eq_of_lt hSlt, Nat.mod_eq_of_lt hSlt]
    rw [henv]
    let dS : ℕ := L - S
    have hdS_pos : 2 ≤ dS := by omega
    have hLS : S = L - dS := by omega
    have hR_le : R ≤ (q + M' + 1) * dS := by
      have : R ≤ q * dS + M' := by
        have : q * S + q * dS = q * L := by rw [← mul_add]; congr 1; omega
        omega
      nlinarith
    have hRa : R ^ a ≤ (q + M' + 1) ^ a * dS ^ a := by
      rw [← mul_pow]; exact Nat.pow_le_pow_left hR_le a
    have hCa : (q + M' + 1) ^ a ≤ (q + M' + 1) ^ b :=
      Nat.pow_le_pow_right (by omega) (by omega)
    let C := (q + M' + 1) ^ b
    have hRa' : R ^ a ≤ C * dS ^ a :=
      le_trans hRa (Nat.mul_le_mul_right _ hCa)
    have hle_pow : q * S ^ b ≤ q * L ^ b :=
      Nat.mul_le_mul_left q (Nat.pow_le_pow_left (by omega) b)
    by_cases hhalf : 2 * dS ≤ L
    · have hS_ge : C + MP + 2 ≤ S := by omega
      have hdS_le_S : dS ≤ S := by omega
      have hgap : dS * S ^ a ≤ L ^ b - S ^ b := by
        have h1 := pow_sub_ge_mul b S dS (by omega)
        rw [show S + dS = L by omega] at h1
        have h2 : S ^ a ≤ b * S ^ (b - 1) := by
          calc S ^ a = 1 * S ^ a := (one_mul _).symm
            _ ≤ b * S ^ (b - 1) :=
                Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by omega) (by omega))
        exact le_trans (Nat.mul_le_mul_left dS h2) h1
      have hSa : dS * S ^ a = (dS * S) * S ^ (a - 1) := by
        cases a with
        | zero => omega
        | succ a' => simp [pow_succ']; ring
      have hdSa : C * dS ^ a ≤ (dS * C) * S ^ (a - 1) := by
        cases a with
        | zero => omega
        | succ a' =>
          simp only [Nat.add_sub_cancel, pow_succ']
          calc C * (dS * dS ^ a') = (dS * C) * dS ^ a' := by ring
            _ ≤ (dS * C) * S ^ a' :=
                Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hdS_le_S a')
      have h1Sa : 1 ≤ S ^ (a - 1) := Nat.one_le_pow _ _ (by omega)
      have hMP : MP < (dS * (MP + 2)) * S ^ (a - 1) := by
        calc MP < dS * (MP + 2) * 1 := by nlinarith
          _ ≤ (dS * (MP + 2)) * S ^ (a - 1) := Nat.mul_le_mul_left _ h1Sa
      have hstrict : R ^ a + MP < q * (L ^ b - S ^ b) := by
        calc R ^ a + MP
            ≤ C * dS ^ a + MP := Nat.add_le_add_right hRa' MP
          _ < (dS * C) * S ^ (a - 1) + (dS * (MP + 2)) * S ^ (a - 1) := by linarith
          _ = (dS * (C + MP + 2)) * S ^ (a - 1) := by ring
          _ ≤ (dS * S) * S ^ (a - 1) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left dS hS_ge)
          _ = 1 * (dS * S ^ a) := by rw [← hSa, one_mul]
          _ ≤ q * (L ^ b - S ^ b) := Nat.mul_le_mul hq hgap
      rw [Nat.mul_sub_left_distrib] at hstrict
      omega
    · have hdS_ge : C + MP + 2 ≤ dS := by omega
      have hgap : dS ^ b ≤ L ^ b - S ^ b := by
        have := pow_add_superadd b S dS (by omega)
        rw [show S + dS = L by omega] at this
        omega
      have hdSb : dS * dS ^ a ≤ dS ^ b := by
        calc dS * dS ^ a = dS ^ (a + 1) := (pow_succ' dS a).symm
          _ ≤ dS ^ b := Nat.pow_le_pow_right (by omega) (by omega)
      have h1da : 1 ≤ dS ^ a := Nat.one_le_pow _ _ (by omega)
      have hstrict : R ^ a + MP < q * (L ^ b - S ^ b) := by
        calc R ^ a + MP
            ≤ C * dS ^ a + MP * 1 := by linarith
          _ ≤ C * dS ^ a + MP * dS ^ a := Nat.add_le_add_left (Nat.mul_le_mul_left MP h1da) _
          _ < (C + MP + 2) * dS ^ a := by
              have : (C + MP) * dS ^ a + 2 * dS ^ a = (C + MP + 2) * dS ^ a := by ring
              nlinarith
          _ ≤ dS * dS ^ a := Nat.mul_le_mul_right _ hdS_ge
          _ ≤ 1 * (L ^ b - S ^ b) := by rw [one_mul]; exact le_trans hdSb hgap
          _ ≤ q * (L ^ b - S ^ b) := Nat.mul_le_mul_right _ hq
      rw [Nat.mul_sub_left_distrib] at hstrict
      omega

private lemma x_window_small_bound {a q M' MP L R : ℕ}
    (ha : 2 ≤ a) (hq : 1 ≤ q)
    (hL : (M' + 1) ^ a + MP + 4 ≤ L)
    (hsum : q * R ≤ q * L + M') :
    q * degEnvelope a (L - 1) R + MP < q * L ^ a := by
  have hK : 1 ≤ L - 1 := by omega
  have henv_le : degEnvelope a (L - 1) R ≤ (L - 1) ^ a + (M' + 1) ^ a := by
    by_cases hR : L - 1 ≤ R
    · let Δ := R - (L - 1)
      have hΔ_le : Δ ≤ M' + 1 := by
        have : q * (L - 1) + q * Δ = q * R := by rw [← mul_add]; congr 1; omega
        have : q * (L - 1) + q = q * L := by rw [← Nat.mul_succ]; congr 1; omega
        have : q * Δ ≤ q * (M' + 1) := by nlinarith
        exact Nat.le_of_mul_le_mul_left this hq
      have hΔ_lt : Δ < L - 1 := by
        have : M' + 1 ≤ (M' + 1) ^ a := Nat.le_self_pow (by omega) (M' + 1)
        omega
      have hReq : R = Δ + (L - 1) := by omega
      have hdiv : R / (L - 1) = 1 := by
        rw [hReq, Nat.add_div_right _ hK, Nat.div_eq_of_lt hΔ_lt]
      have hmod : R % (L - 1) = Δ := by
        rw [hReq, Nat.add_mod_right, Nat.mod_eq_of_lt hΔ_lt]
      rw [degEnvelope, hdiv, hmod, one_mul]
      exact Nat.add_le_add_left (Nat.pow_le_pow_left hΔ_le a) ((L - 1) ^ a)
    · have hRlt : R < L - 1 := by omega
      simp only [degEnvelope, Nat.div_eq_of_lt hRlt, zero_mul, zero_add, Nat.mod_eq_of_lt hRlt]
      exact le_trans (Nat.pow_le_pow_left (by omega) a) (Nat.le_add_right _ _)
  have hgap : q * (L - 1) ≤ q * L ^ a - q * (L - 1) ^ a := by
    rw [← Nat.mul_sub_left_distrib]
    apply Nat.mul_le_mul_left
    have h1 := pow_succ_sub_ge a (L - 1) (by omega)
    rw [show L - 1 + 1 = L by omega] at h1
    have h2 : L - 1 ≤ a * (L - 1) ^ (a - 1) := by
      calc L - 1 = 1 * (L - 1) ^ 1 := by simp
        _ ≤ a * (L - 1) ^ (a - 1) :=
            Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right hK (by omega))
    exact le_trans h2 h1
  have hrest : q * (M' + 1) ^ a + MP < q * (L - 1) := by
    have : 1 * MP ≤ q * MP := Nat.mul_le_mul_right MP hq
    have : q * ((M' + 1) ^ a + MP) < q * (L - 1) :=
      Nat.mul_lt_mul_of_pos_left (by omega) hq
    linarith
  have h1 : q * degEnvelope a (L - 1) R ≤ q * (L - 1) ^ a + q * (M' + 1) ^ a := by
    rw [← mul_add]; exact Nat.mul_le_mul_left q henv_le
  have hle_pow : q * (L - 1) ^ a ≤ q * L ^ a :=
    Nat.mul_le_mul_left q (Nat.pow_le_pow_left (by omega) a)
  omega

/-- A prime-power (or `1`) Frobenius exponent for the field `k`: `1 ≤ q` and `(x + y)^q = x^q + y^q`
in every commutative `k`-algebra. -/
private def IsFrobExp (k : Type*) [Field k] (q : ℕ) : Prop :=
  1 ≤ q ∧ (q = 1 ∨ ∃ p e : ℕ, Nat.Prime p ∧ CharP k p ∧ q = p ^ e)

private lemma frobExp_add_pow {q : ℕ} (hq : IsFrobExp k q)
    {A : Type*} [CommSemiring A] [Algebra k A] (x y : A) :
    (x + y) ^ q = x ^ q + y ^ q := by
  rcases hq.2 with rfl | ⟨p, e, hp, hchar, rfl⟩
  · simp
  · have hstep : ∀ u v : A, (u + v) ^ p = u ^ p + v ^ p := by
      intro u v
      have hp1 : 1 ≤ p := hp.one_lt.le
      rw [add_pow, Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, mul_one,
        Nat.sub_self, pow_zero, mul_one]
      cases p with
      | zero => exact (Nat.not_prime_zero hp).elim
      | succ p' =>
        rw [Finset.sum_range_succ', Nat.choose_zero_right, Nat.cast_one, mul_one, pow_zero,
          one_mul, Nat.sub_zero]
        have hmid : ∑ m ∈ Finset.range p',
            u ^ (m + 1) * v ^ (p' + 1 - (m + 1)) * ↑((p' + 1).choose (m + 1)) = 0 := by
          apply Finset.sum_eq_zero
          intro m hm
          rw [Finset.mem_range] at hm
          have hdvd : p' + 1 ∣ (p' + 1).choose (m + 1) := by
            have hfac : (p' + 1).choose (m + 1) * (m + 1).factorial *
                (p' + 1 - (m + 1)).factorial = (p' + 1).factorial :=
              Nat.choose_mul_factorial_mul_factorial (by omega)
            have hpd : p' + 1 ∣ (p' + 1).choose (m + 1) * (m + 1).factorial *
                (p' + 1 - (m + 1)).factorial :=
              hfac ▸ dvd_mul_right (p' + 1) p'.factorial
            have hndvd_fac : ∀ t < p' + 1, ¬ p' + 1 ∣ t.factorial := by
              intro t
              induction t with
              | zero =>
                intro _ hd; exact absurd (Nat.le_of_dvd Nat.one_pos hd) (by omega)
              | succ t iht =>
                intro ht hd
                rw [Nat.factorial_succ] at hd
                exact (hp.dvd_mul.mp hd).elim
                  (fun h => absurd (Nat.le_of_dvd (Nat.succ_pos t) h) (by omega))
                  (iht (by omega))
            have hn2 : ¬ p' + 1 ∣ (p' + 1 - (m + 1)).factorial := hndvd_fac _ (by omega)
            have hn1 : ¬ p' + 1 ∣ (m + 1).factorial := hndvd_fac _ (by omega)
            exact ((hp.dvd_mul.mp hpd).resolve_right hn2 |> hp.dvd_mul.mp).resolve_right hn1
          have hkz : (((p' + 1).choose (m + 1) : ℕ) : k) = 0 :=
            (CharP.cast_eq_zero_iff k (p' + 1) _).mpr hdvd
          have haz : (((p' + 1).choose (m + 1) : ℕ) : A) = 0 := by
            rw [← map_natCast (algebraMap k A), hkz, map_zero]
          rw [haz, mul_zero]
        rw [hmid, zero_add, add_comm]
    clear hq
    induction e with
    | zero => simp
    | succ e ih =>
      calc (x + y) ^ p ^ (e + 1)
          = ((x + y) ^ p ^ e) ^ p := by rw [pow_succ, pow_mul]
        _ = (x ^ p ^ e + y ^ p ^ e) ^ p := by rw [ih]
        _ = (x ^ p ^ e) ^ p + (y ^ p ^ e) ^ p := hstep _ _
        _ = x ^ p ^ (e + 1) + y ^ p ^ (e + 1) := by rw [pow_succ, pow_mul, pow_mul]

private lemma frobExp_sum_pow {q : ℕ} (hq : IsFrobExp k q)
    {A : Type*} [CommSemiring A] [Algebra k A] {ι : Type*} (s : Finset ι) (f : ι → A) :
    (∑ i ∈ s, f i) ^ q = ∑ i ∈ s, f i ^ q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [zero_pow (show q ≠ 0 by have := hq.1; omega)]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, frobExp_add_pow hq, ih]

private lemma coeff_series_frob_pow {q : ℕ} (hq : IsFrobExp k q)
    (F : PowerSeries (Polynomial k)) (j : ℕ) :
    PowerSeries.coeff j (F ^ q) =
      if q ∣ j then (PowerSeries.coeff (j / q) F) ^ q else 0 := by
  let Ftr : PowerSeries (Polynomial k) :=
    ∑ r ∈ Finset.range (j + 1), PowerSeries.C (PowerSeries.coeff r F) * PowerSeries.X ^ r
  have hmod : ∀ n < j + 1, PowerSeries.coeff n F = PowerSeries.coeff n Ftr := by
    intro n hn
    simp only [Ftr, map_sum, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
    rw [Finset.sum_eq_single n]
    · simp
    · intro r _ hne; simp [Ne.symm hne]
    · intro hm; exact absurd (Finset.mem_range.mpr hn) hm
  have hpow_mod : ∀ m : ℕ, ∀ n < j + 1,
      PowerSeries.coeff n (F ^ m) = PowerSeries.coeff n (Ftr ^ m) := by
    intro m
    induction m with
    | zero => intro _ _; simp
    | succ m ih =>
      intro n hn
      rw [pow_succ, pow_succ, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
      apply Finset.sum_congr rfl
      intro uv huv
      rw [mem_antidiag] at huv
      rw [ih uv.1 (by omega), hmod uv.2 (by omega)]
  rw [hpow_mod q j (Nat.lt_succ_self j)]
  simp only [Ftr, frobExp_sum_pow hq, mul_pow, ← map_pow, ← pow_mul, map_sum,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
  have hq_pos : 1 ≤ q := hq.1
  by_cases hdvd : q ∣ j
  · rw [if_pos hdvd, Finset.sum_eq_single (j / q)]
    · rw [if_pos (Nat.div_mul_cancel hdvd).symm, mul_one]
    · intro r _ hne
      rw [if_neg]
      · rw [mul_zero]
      · intro heq; apply hne
        have h1 : j / q = r * q / q := congrArg (· / q) heq
        rw [Nat.mul_div_cancel r hq_pos] at h1
        exact h1.symm
    · intro hm; exfalso; apply hm
      rw [Finset.mem_range]
      exact Nat.lt_succ_of_le (Nat.div_le_self j q)
  · rw [if_neg hdvd]
    apply Finset.sum_eq_zero
    intro r _
    rw [if_neg (fun heq => hdvd ⟨r, by linarith⟩), mul_zero]

private lemma wildUPoly_deg_le (m a r : ℕ) :
    (wildUPoly k m a r).natDegree ≤ r ^ a := by
  simp only [wildUPoly]
  split_ifs with h0 h1 hm1 hmr
  · simp
  · subst h1
    rw [one_pow]
    exact le_trans (Polynomial.natDegree_add_le 1 Polynomial.X) (by simp)
  · simp
  · simp
  · simp

private lemma wildWPoly_deg_le (m b s : ℕ) :
    (wildWPoly k m b s).natDegree ≤ s ^ b := by
  simp only [wildWPoly]
  split_ifs with h0 h1 hms
  · simp
  · subst h1; simp
  · simp
  · simp

private lemma coeff_wildU_pow_deg_le (m a r R : ℕ) (ha : 1 ≤ a) :
    (PowerSeries.coeff R (wildUSeries k m a ^ r)).natDegree ≤ R ^ a := by
  induction r generalizing R with
  | zero =>
    rw [pow_zero, PowerSeries.coeff_one]
    split_ifs <;> simp
  | succ r ih =>
    rw [pow_succ, PowerSeries.coeff_mul]
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro uv huv
    rw [mem_antidiag] at huv
    by_cases hz : PowerSeries.coeff uv.1 (wildUSeries k m a ^ r) *
        PowerSeries.coeff uv.2 (wildUSeries k m a) = 0
    · simp [hz]
    · refine le_trans Polynomial.natDegree_mul_le ?_
      rw [wildUSeries, PowerSeries.coeff_mk, ← huv]
      exact le_trans (Nat.add_le_add (ih uv.1) (wildUPoly_deg_le m a uv.2))
        (pow_add_superadd a uv.1 uv.2 ha)

private lemma coeff_wildW_frob_pow_deg_le (m b q n j : ℕ) (hq : IsFrobExp k q) (hb : 1 ≤ b) :
    (PowerSeries.coeff j ((wildWSeries k m b ^ q) ^ n)).natDegree ≤ j ^ b := by
  induction n generalizing j with
  | zero =>
    rw [pow_zero, PowerSeries.coeff_one]
    split_ifs <;> simp
  | succ n ih =>
    rw [pow_succ, PowerSeries.coeff_mul]
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro uv huv
    rw [mem_antidiag] at huv
    refine le_trans Polynomial.natDegree_mul_le ?_
    have h2 : (PowerSeries.coeff uv.2 (wildWSeries k m b ^ q)).natDegree ≤ uv.2 ^ b := by
      rw [coeff_series_frob_pow hq]
      split_ifs with hdvd
      · rw [wildWSeries, PowerSeries.coeff_mk]
        refine le_trans (Polynomial.natDegree_pow_le) ?_
        refine le_trans (Nat.mul_le_mul_left q (wildWPoly_deg_le m b (uv.2 / q))) ?_
        rcases hdvd with ⟨s, hs⟩
        rw [hs, Nat.mul_div_cancel_left s hq.1, mul_pow]
        exact Nat.mul_le_mul_right (s ^ b) (Nat.le_self_pow (by omega) q)
      · simp
    rw [← huv]
    exact le_trans (Nat.add_le_add (ih uv.1) h2) (pow_add_superadd b uv.1 uv.2 hb)

private lemma coeff_wildU_frob_pow_deg_le (m a q n j : ℕ) (hq : IsFrobExp k q) (ha : 1 ≤ a) :
    (PowerSeries.coeff j ((wildUSeries k m a ^ q) ^ n)).natDegree ≤ j ^ a := by
  induction n generalizing j with
  | zero =>
    rw [pow_zero, PowerSeries.coeff_one]
    split_ifs <;> simp
  | succ n ih =>
    rw [pow_succ, PowerSeries.coeff_mul]
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro uv huv
    rw [mem_antidiag] at huv
    refine le_trans Polynomial.natDegree_mul_le ?_
    have h2 : (PowerSeries.coeff uv.2 (wildUSeries k m a ^ q)).natDegree ≤ uv.2 ^ a := by
      rw [coeff_series_frob_pow hq]
      split_ifs with hdvd
      · rw [wildUSeries, PowerSeries.coeff_mk]
        refine le_trans Polynomial.natDegree_pow_le ?_
        refine le_trans (Nat.mul_le_mul_left q (wildUPoly_deg_le m a (uv.2 / q))) ?_
        rcases hdvd with ⟨r, hr⟩
        rw [hr, Nat.mul_div_cancel_left r hq.1, mul_pow]
        exact Nat.mul_le_mul_right (r ^ a) (Nat.le_self_pow (by omega) q)
      · simp
    rw [← huv]
    exact le_trans (Nat.add_le_add (ih uv.1) h2) (pow_add_superadd a uv.1 uv.2 ha)

private lemma trunc_frob_series_envelope (F : ℕ → Polynomial k)
    (F_lt : PowerSeries (Polynomial k)) (d q L : ℕ)
    (hd : 1 ≤ d) (hL : 2 ≤ L) (hq : 1 ≤ q)
    (hFdeg : ∀ s : ℕ, s < L → (F s).natDegree ≤ s ^ d)
    (hF_lt : ∀ j : ℕ, PowerSeries.coeff j F_lt =
      if q ∣ j ∧ j / q < L then (F (j / q)) ^ q else 0) :
    ∀ n j : ℕ, PowerSeries.coeff j (F_lt ^ n) ≠ 0 →
      q ∣ j ∧ (PowerSeries.coeff j (F_lt ^ n)).natDegree ≤ q * degEnvelope d (L - 1) (j / q) := by
  intro n
  have hK : 1 ≤ L - 1 := by omega
  induction n with
  | zero =>
    intro j hne
    rw [pow_zero, PowerSeries.coeff_one] at hne ⊢
    by_cases hj : j = 0
    · subst hj; simp [degEnvelope]
    · simp [hj] at hne
  | succ n ih =>
    intro j hne
    rw [pow_succ, PowerSeries.coeff_mul] at hne ⊢
    obtain ⟨uv, huv, hterm_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    rw [mem_antidiag] at huv
    have h1ne : PowerSeries.coeff uv.1 (F_lt ^ n) ≠ 0 := left_ne_zero_of_mul hterm_ne
    have h2ne : PowerSeries.coeff uv.2 F_lt ≠ 0 := right_ne_zero_of_mul hterm_ne
    have h2dvd : q ∣ uv.2 := by
      rw [hF_lt uv.2] at h2ne
      by_cases hc : q ∣ uv.2 ∧ uv.2 / q < L
      · exact hc.1
      · exact (h2ne (if_neg hc)).elim
    have hjdvd : q ∣ j := by rw [← huv]; exact dvd_add (ih uv.1 h1ne).1 h2dvd
    refine ⟨hjdvd, ?_⟩
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro pq hpq
    rw [mem_antidiag] at hpq
    by_cases hpqz : PowerSeries.coeff pq.1 (F_lt ^ n) * PowerSeries.coeff pq.2 F_lt = 0
    · simp [hpqz]
    · have hp1 := ih pq.1 (left_ne_zero_of_mul hpqz)
      have hp2ne := right_ne_zero_of_mul hpqz
      rw [hF_lt pq.2] at hp2ne
      have hc : q ∣ pq.2 ∧ pq.2 / q < L := by
        by_contra hnc; exact hp2ne (if_neg hnc)
      rcases hp1.1 with ⟨S₁, hS₁⟩
      rcases hc.1 with ⟨S₂, hS₂⟩
      have hS₂_lt : S₂ < L := by
        have := hc.2; rwa [hS₂, Nat.mul_div_cancel_left _ hq] at this
      have h2deg : (PowerSeries.coeff pq.2 F_lt).natDegree ≤ q * degEnvelope d (L - 1) S₂ := by
        rw [hF_lt pq.2, if_pos hc, hS₂, Nat.mul_div_cancel_left _ hq]
        refine le_trans Polynomial.natDegree_pow_le ?_
        refine le_trans (Nat.mul_le_mul_left q (hFdeg S₂ hS₂_lt)) ?_
        exact Nat.mul_le_mul_left q (degEnvelope_of_le d (L - 1) S₂ hK (by omega))
      have h1deg : (PowerSeries.coeff pq.1 (F_lt ^ n)).natDegree ≤
          q * degEnvelope d (L - 1) S₁ := by
        have h1 := hp1.2
        have hdiv1 : pq.1 / q = S₁ := by rw [hS₁, Nat.mul_div_cancel_left _ hq]
        rwa [hdiv1] at h1
      have hjq : j / q = S₁ + S₂ := by
        rw [← hpq, hS₁, hS₂, ← mul_add, Nat.mul_div_cancel_left _ hq]
      rw [hjq]
      refine le_trans Polynomial.natDegree_mul_le ?_
      refine le_trans (Nat.add_le_add h1deg h2deg) ?_
      rw [← mul_add]
      exact Nat.mul_le_mul_left q (degEnvelope_superadd d (L - 1) S₁ S₂ hd hK)

private lemma split_series_single_jump (F : ℕ → Polynomial k) (d q m L : ℕ)
    (_hd : 2 ≤ d) (hq : IsFrobExp k q) (hL_m : max m 2 ≤ L)
    (_hF0 : F 0 = 0)
    (hF_eq : ∀ s : ℕ, max m 2 ≤ s → F s = Polynomial.X ^ (s ^ d)) :
    let ℱ : PowerSeries (Polynomial k) := (PowerSeries.mk F) ^ q
    let F_lt : PowerSeries (Polynomial k) :=
      PowerSeries.mk fun j => if q ∣ j ∧ j / q < L then (F (j / q)) ^ q else 0
    let F_eq : PowerSeries (Polynomial k) :=
      PowerSeries.C (Polynomial.X ^ (q * L ^ d)) * PowerSeries.X ^ (q * L)
    let F_gt : PowerSeries (Polynomial k) :=
      PowerSeries.mk fun j => if q ∣ j ∧ L < j / q then (F (j / q)) ^ q else 0
    ℱ = F_lt + F_eq + F_gt ∧
    (∀ j : ℕ, Polynomial.X ^ (q * (L + 1) ^ d) ∣ PowerSeries.coeff j F_gt) ∧
    (∀ j < q * L, PowerSeries.coeff j F_lt = PowerSeries.coeff j ℱ) := by
  intro ℱ F_lt F_eq F_gt
  have hq_pos : 1 ≤ q := hq.1
  refine ⟨?_, ?_, ?_⟩
  · apply PowerSeries.ext; intro j
    simp only [ℱ, F_lt, F_eq, F_gt, coeff_series_frob_pow hq, PowerSeries.coeff_mk, map_add,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
    by_cases hdvd : q ∣ j
    · rcases hdvd with ⟨s, rfl⟩
      have hd' : q ∣ q * s := dvd_mul_right q s
      simp only [if_pos hd', Nat.mul_div_cancel_left s hq_pos]
      rcases lt_trichotomy s L with hlt | hsL | hgt
      · have hne : q * s ≠ q * L := fun h => (ne_of_lt hlt) (Nat.eq_of_mul_eq_mul_left hq_pos h)
        simp [hlt, hne, show ¬ L < s by omega]
      · rw [hsL]; simp [hF_eq L hL_m, ← pow_mul, mul_comm (L ^ d) q]
      · have hne : q * s ≠ q * L := fun h => (ne_of_gt hgt) (Nat.eq_of_mul_eq_mul_left hq_pos h)
        simp [hgt, hne, show ¬ s < L by omega]
    · have hne : j ≠ q * L := fun h => hdvd ⟨L, h⟩
      simp [hdvd, hne]
  · intro j
    simp only [F_gt, PowerSeries.coeff_mk]
    split_ifs with hc
    · have hs : L + 1 ≤ j / q := hc.2
      rw [hF_eq (j / q) (by omega), ← pow_mul, mul_comm _ q]
      exact pow_dvd_pow Polynomial.X
        (Nat.mul_le_mul_left q (Nat.pow_le_pow_left hs d))
    · exact dvd_zero _
  · intro j hj
    simp only [F_lt, ℱ, PowerSeries.coeff_mk, coeff_series_frob_pow hq]
    by_cases hdvd : q ∣ j
    · rcases hdvd with ⟨s, rfl⟩
      have hs : s < L := Nat.lt_of_mul_lt_mul_left hj
      simp [dvd_mul_right q s, Nat.mul_div_cancel_left s hq_pos, hs]
    · simp [hdvd]

private lemma binomial_linear_approx {R : Type*} [CommRing R] (x y z : R) (n : ℕ) :
    ∃ r₁ r₂ : R,
      (x + y + z) ^ n = x ^ n + (n : R) * (y * x ^ (n - 1)) + y ^ 2 * r₂ + z * r₁ := by
  have h1 : ∃ r₁ : R, (x + y + z) ^ n = (x + y) ^ n + z * r₁ := by
    induction n with
    | zero => exact ⟨0, by simp⟩
    | succ n ih =>
      rcases ih with ⟨r₁, hr₁⟩
      refine ⟨r₁ * (x + y + z) + (x + y) ^ n, ?_⟩
      rw [pow_succ, hr₁, pow_succ]; ring
  have h2 : ∃ r₂ : R, (x + y) ^ n = x ^ n + (n : R) * (y * x ^ (n - 1)) + y ^ 2 * r₂ := by
    clear h1
    induction n with
    | zero => exact ⟨0, by simp⟩
    | succ n ih =>
      rcases ih with ⟨r₂, hr₂⟩
      cases n with
      | zero => exact ⟨0, by simp⟩
      | succ n' =>
        refine ⟨r₂ * (x + y) + ((n' + 1 : ℕ) : R) * x ^ n', ?_⟩
        simp only [Nat.add_sub_cancel] at hr₂ ⊢
        rw [pow_succ (x + y), hr₂, pow_succ x (n' + 1), pow_succ x n']
        push_cast; ring
  rcases h1 with ⟨r₁, hr₁⟩
  rcases h2 with ⟨r₂, hr₂⟩
  exact ⟨r₁, r₂, by rw [hr₁, hr₂]⟩

/-- The `q`-step `t`-derivation on `h ∈ k[x][[t^q]]`: shifts `t^{q n}` to `n · t^{q (n - 1)}`. -/
private noncomputable def frobTDeriv (q : ℕ) (h : Chart k) : Chart k :=
  PowerSeries.mk fun m =>
    if q ∣ m then ((m / q + 1 : ℕ) : k) • PowerSeries.coeff (m + q) h else 0

/-- The `q`-step `x`-derivation on `p ∈ k[x^q]`: shifts `x^{q n}` to `n · x^{q (n - 1)}`. -/
private noncomputable def frobXDeriv (q : ℕ) (p : Polynomial k) : Polynomial k :=
  ∑ n ∈ Finset.range (p.natDegree + 1),
    Polynomial.monomial (q * n) (((n + 1 : ℕ) : k) * p.coeff (q * (n + 1)))

private def IsTPowSupported (q : ℕ) (h : Chart k) : Prop :=
  ∀ m : ℕ, ¬ q ∣ m → PowerSeries.coeff m h = 0

private def IsXPowSupported (q : ℕ) (p : Polynomial k) : Prop :=
  ∀ r : ℕ, ¬ q ∣ r → p.coeff r = 0

private lemma t_window_isolation_single (m a b q : ℕ)
    (hm : 1 ≤ m) (ha : 2 ≤ a) (hab : a < b) (hq : IsFrobExp k q)
    (h : Chart k) (hh : IsTPowSupported q h)
    (c : Polynomial k) (MP M' i L d : ℕ)
    (hc : c.natDegree ≤ MP)
    (hL : max (max m 2) (4 * ((q + M' + 1) ^ b + MP + 4)) ≤ L)
    (hd : d ≤ M' ^ b + MP) :
    (c * PowerSeries.coeff (q * L + M' - i) (wildPsi k m a b h)).coeff (q * L ^ b + d) =
      if i ≤ M' then
        (c * PowerSeries.coeff (M' - i) (wildPsi k m a b (frobTDeriv q h))).coeff d
      else 0 := by
  have hq_pos : 1 ≤ q := hq.1
  have hb : 3 ≤ b := by omega
  have hL_m : max m 2 ≤ L := le_trans (le_max_left _ _) hL
  have hL_big : 4 * ((q + M' + 1) ^ b + MP + 4) ≤ L := le_trans (le_max_right _ _) hL
  have h1pow : 1 ≤ (q + M' + 1) ^ b := Nat.one_le_pow b _ (by omega)
  have hM'_lt_L : M' < L := by
    have : M' + 1 ≤ (q + M' + 1) ^ b :=
      le_trans (by omega) (Nat.le_self_pow (by omega) (q + M' + 1))
    omega
  have hF0 : wildWPoly k m b 0 = 0 := by simp [wildWPoly]
  have hF_eq : ∀ s : ℕ, max m 2 ≤ s → wildWPoly k m b s = Polynomial.X ^ (s ^ b) := by
    intro s hs
    simp [wildWPoly, show s ≠ 0 by omega, show s ≠ 1 by omega, show m ≤ s by omega]
  have hF_deg : ∀ s : ℕ, s < L → (wildWPoly k m b s).natDegree ≤ s ^ b :=
    fun s _ => wildWPoly_deg_le m b s
  rcases split_series_single_jump (k := k) (wildWPoly k m b) b q m L (by omega) hq hL_m hF0 hF_eq
    with ⟨hsplit, hgt_dvd, hlt_agree⟩
  set Wq : PowerSeries (Polynomial k) := wildWSeries k m b ^ q
  set W_lt : PowerSeries (Polynomial k) :=
    PowerSeries.mk fun j => if q ∣ j ∧ j / q < L then (wildWPoly k m b (j / q)) ^ q else 0
  set W_eq : PowerSeries (Polynomial k) :=
    PowerSeries.C (Polynomial.X ^ (q * L ^ b)) * PowerSeries.X ^ (q * L)
  set W_gt : PowerSeries (Polynomial k) :=
    PowerSeries.mk fun j => if q ∣ j ∧ L < j / q then (wildWPoly k m b (j / q)) ^ q else 0
  have henv := trunc_frob_series_envelope (k := k) (wildWPoly k m b) W_lt b q L (by omega)
    (by omega) hq_pos hF_deg (fun j => PowerSeries.coeff_mk j _)
  set j := q * L + M' - i
  -- Termwise window identity for each (q * n, r):
  have hterm : ∀ n r : ℕ,
      (c * (Polynomial.C ((PowerSeries.coeff (q * n) h).coeff r) *
        PowerSeries.coeff j (wildUSeries k m a ^ r * Wq ^ n))).coeff (q * L ^ b + d) =
      if i ≤ M' ∧ 1 ≤ n then
        (c * (Polynomial.C (((n : k) * (PowerSeries.coeff (q * n) h).coeff r)) *
          PowerSeries.coeff (M' - i) (wildUSeries k m a ^ r * Wq ^ (n - 1)))).coeff d
      else 0 := by
    intro n r
    rcases binomial_linear_approx W_lt W_eq W_gt n with ⟨R₁, R₂, hbin⟩
    have hWq_eq : Wq = W_lt + W_eq + W_gt := hsplit
    rw [hWq_eq, hbin]
    simp only [mul_add, map_add, Polynomial.coeff_add]
    -- Piece 1: W_lt^n vanishes in window (degree < q * L^b - MP).
    have hp1 : (c * (Polynomial.C ((PowerSeries.coeff (q * n) h).coeff r) *
        PowerSeries.coeff j (wildUSeries k m a ^ r * W_lt ^ n))).coeff (q * L ^ b + d) = 0 := by
      by_cases hcz : c = 0
      · simp [hcz]
      · apply Polynomial.coeff_eq_zero_of_natDegree_lt
        refine lt_of_le_of_lt Polynomial.natDegree_mul_le ?_
        refine lt_of_le_of_lt (Nat.add_le_add_left (Polynomial.natDegree_C_mul_le _ _) _) ?_
        rw [PowerSeries.coeff_mul]
        have hsum_deg :
            (∑ uv ∈ antidiag j,
              PowerSeries.coeff uv.1 (wildUSeries k m a ^ r) *
                PowerSeries.coeff uv.2 (W_lt ^ n)).natDegree + MP < q * L ^ b := by
          suffices hall : ∀ uv ∈ antidiag j,
              (PowerSeries.coeff uv.1 (wildUSeries k m a ^ r) *
                PowerSeries.coeff uv.2 (W_lt ^ n)).natDegree < q * L ^ b - MP by
            have hpos : MP < q * L ^ b := by
              have := t_window_small_bound (a := a) (b := b) (q := q) (M' := M') (MP := MP)
                (L := L) (R := 0) (S := 0) ha hab hq_pos hL_big (by omega)
              simp [degEnvelope, zero_pow (show a ≠ 0 by omega)] at this; omega
            have hle : (∑ uv ∈ antidiag j,
                PowerSeries.coeff uv.1 (wildUSeries k m a ^ r) *
                  PowerSeries.coeff uv.2 (W_lt ^ n)).natDegree ≤ q * L ^ b - MP - 1 := by
              apply Polynomial.natDegree_sum_le_of_forall_le
              intro uv huv
              have := hall uv huv; omega
            omega
          intro uv huv
          rw [mem_antidiag] at huv
          by_cases h2z : PowerSeries.coeff uv.2 (W_lt ^ n) = 0
          · rw [h2z, mul_zero, Polynomial.natDegree_zero]
            have := t_window_small_bound (a := a) (b := b) (q := q) (M' := M') (MP := MP)
              (L := L) (R := 0) (S := 0) ha hab hq_pos hL_big (by omega)
            simp [degEnvelope, zero_pow (show a ≠ 0 by omega)] at this; omega
          · rcases henv n uv.2 h2z with ⟨⟨S, hS⟩, h2deg⟩
            have hdivS : uv.2 / q = S := by rw [hS, Nat.mul_div_cancel_left S hq_pos]
            rw [hdivS] at h2deg
            have h1deg := coeff_wildU_pow_deg_le (k := k) m a r uv.1 (by omega)
            have hbound := t_window_small_bound (a := a) (b := b) (q := q) (M' := M')
              (MP := MP) (L := L) (R := uv.1) (S := S) ha hab hq_pos hL_big
              (by dsimp only [j] at huv; rw [← hS, huv]; omega)
            have hmul_le : (PowerSeries.coeff uv.1 (wildUSeries k m a ^ r) *
                PowerSeries.coeff uv.2 (W_lt ^ n)).natDegree ≤
                uv.1 ^ a + q * degEnvelope b (L - 1) S :=
              le_trans Polynomial.natDegree_mul_le (Nat.add_le_add h1deg h2deg)
            omega
        have hcad := Nat.add_le_add_right hc
          (∑ uv ∈ antidiag j,
            PowerSeries.coeff uv.1 (wildUSeries k m a ^ r) *
              PowerSeries.coeff uv.2 (W_lt ^ n)).natDegree
        dsimp only [antidiag] at *
        omega
    -- Piece 3: W_eq^2 * R₂ has y-order ≥ 2 q L > j, so coeff j = 0.
    have hp3 : PowerSeries.coeff j (wildUSeries k m a ^ r * (W_eq ^ 2 * R₂)) = 0 := by
      have hrew : wildUSeries k m a ^ r * (W_eq ^ 2 * R₂) =
          PowerSeries.X ^ (2 * (q * L)) *
            (wildUSeries k m a ^ r * PowerSeries.C (Polynomial.X ^ (q * L ^ b)) ^ 2 * R₂) := by
        simp only [W_eq]; ring
      rw [hrew, PowerSeries.coeff_X_pow_mul', if_neg]
      have : q * M' < q * L := Nat.mul_lt_mul_of_pos_left hM'_lt_L hq_pos
      have : M' ≤ q * M' := by simpa using Nat.mul_le_mul_right M' hq_pos
      simp only [j]; omega
    -- Piece 4: W_gt * R₁ is divisible by X^{q (L + 1)^b}, and q L^b + d < q (L + 1)^b.
    have hp4 : (c * (Polynomial.C ((PowerSeries.coeff (q * n) h).coeff r) *
        PowerSeries.coeff j (wildUSeries k m a ^ r * (W_gt * R₁)))).coeff (q * L ^ b + d) = 0 := by
      have hdvd : Polynomial.X ^ (q * (L + 1) ^ b) ∣
          c * (Polynomial.C ((PowerSeries.coeff (q * n) h).coeff r) *
            PowerSeries.coeff j (wildUSeries k m a ^ r * (W_gt * R₁))) := by
        refine dvd_mul_of_dvd_right (dvd_mul_of_dvd_right ?_ _) _
        rw [show wildUSeries k m a ^ r * (W_gt * R₁) =
          W_gt * (wildUSeries k m a ^ r * R₁) by ring, PowerSeries.coeff_mul]
        apply Finset.dvd_sum
        intro uv _
        exact dvd_mul_of_dvd_left (hgt_dvd uv.1) _
      rcases hdvd with ⟨Q, hQ⟩
      rw [hQ, Polynomial.coeff_X_pow_mul', if_neg]
      have hgap : q * (b * L ^ (b - 1)) ≤ q * (L + 1) ^ b - q * L ^ b := by
        rw [← Nat.mul_sub_left_distrib]
        exact Nat.mul_le_mul_left q (pow_succ_sub_ge b L (by omega))
      have hB_lt : d < q * (b * L ^ (b - 1)) := by
        have hM'b : M' ^ b ≤ (q + M' + 1) ^ b := Nat.pow_le_pow_left (by omega) b
        have hd_lt : d < L := by omega
        have hL_le : L ≤ q * (b * L ^ (b - 1)) := by
          calc L = 1 * (1 * L ^ 1) := by simp
            _ ≤ q * (b * L ^ (b - 1)) :=
                Nat.mul_le_mul hq_pos
                  (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by omega) (by omega)))
        exact lt_of_lt_of_le hd_lt hL_le
      omega
    rw [hp1, zero_add, hp3, mul_zero, mul_zero, Polynomial.coeff_zero, add_zero, hp4, add_zero]
    -- Piece 2: single giant jump (n : k) * W_eq * W_lt^{n - 1}.
    have hn_cast : (n : PowerSeries (Polynomial k)) =
        PowerSeries.C (Polynomial.C (n : k)) := by
      simp [map_natCast]
    have hrew2 : wildUSeries k m a ^ r * ((n : PowerSeries (Polynomial k)) *
        (W_eq * W_lt ^ (n - 1))) =
        PowerSeries.X ^ (q * L) *
          (PowerSeries.C (Polynomial.C (n : k) * Polynomial.X ^ (q * L ^ b)) *
            (wildUSeries k m a ^ r * W_lt ^ (n - 1))) := by
      rw [hn_cast]; simp only [W_eq, map_mul]; ring
    rw [hrew2, PowerSeries.coeff_X_pow_mul']
    by_cases hn0 : n = 0
    · subst hn0
      simp
    · have hn1 : 1 ≤ n := by omega
      by_cases hi : i ≤ M'
      · have hle : q * L ≤ j := by have : j = q * L + M' - i := rfl; omega
        have hsub : j - q * L = M' - i := by have : j = q * L + M' - i := rfl; omega
        rw [if_pos hle, if_pos ⟨hi, hn1⟩, hsub, PowerSeries.coeff_C_mul]
        have hagree : PowerSeries.coeff (M' - i) (wildUSeries k m a ^ r * W_lt ^ (n - 1)) =
            PowerSeries.coeff (M' - i) (wildUSeries k m a ^ r * Wq ^ (n - 1)) := by
          have hpow_ag : ∀ t : ℕ, ∀ s < q * L,
              PowerSeries.coeff s (W_lt ^ t) = PowerSeries.coeff s (Wq ^ t) := by
            intro t
            induction t with
            | zero => intro _ _; rfl
            | succ t iht =>
              intro s hs
              rw [pow_succ, pow_succ, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
              apply Finset.sum_congr rfl
              intro uv huv
              rw [mem_antidiag] at huv
              exact congrArg₂ (· * ·) (iht uv.1 (by omega)) (hlt_agree uv.2 (by omega))
          rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
          apply Finset.sum_congr rfl
          intro uv huv
          rw [mem_antidiag] at huv
          have hlt' : uv.2 < q * L := by
            have : M' < q * L := lt_of_lt_of_le hM'_lt_L
              (by simpa using Nat.mul_le_mul_right L hq_pos)
            omega
          rw [hpow_ag (n - 1) uv.2 hlt']
        rw [hagree]
        have hshift :
            c * (Polynomial.C ((PowerSeries.coeff (q * n) h).coeff r) *
              (Polynomial.C (n : k) * Polynomial.X ^ (q * L ^ b) *
                PowerSeries.coeff (M' - i) (wildUSeries k m a ^ r * Wq ^ (n - 1)))) =
            Polynomial.X ^ (q * L ^ b) *
              (c * (Polynomial.C ((n : k) * (PowerSeries.coeff (q * n) h).coeff r) *
                PowerSeries.coeff (M' - i) (wildUSeries k m a ^ r * Wq ^ (n - 1)))) := by
          rw [Polynomial.C_mul]; ring
        rw [hshift, add_comm (q * L ^ b) d, Polynomial.coeff_X_pow_mul, ← hWq_eq]
      · have hnot : ¬ q * L ≤ j := by
          have hj_eq : j = q * L + M' - i := rfl
          have : 1 ≤ q * L := Nat.mul_pos hq_pos (by omega)
          omega
        rw [if_neg hnot, if_neg (fun h => hi h.1), mul_zero, mul_zero, Polynomial.coeff_zero]
  -- Sum hterm over all (m_idx, r) using IsTPowSupported q h.
  rw [wildPsi, PowerSeries.coeff_mk, Finset.mul_sum, Polynomial.finsetSum_coeff]
  let Nmax := j / q + 1
  have hsum_q :
      ∑ nr ∈ (Finset.range (j + 1)) ×ˢ (Finset.range (j + 1)),
        (c * (Polynomial.C ((PowerSeries.coeff nr.1 h).coeff nr.2) *
          PowerSeries.coeff j
            (wildUSeries k m a ^ nr.2 * wildWSeries k m b ^ nr.1))).coeff (q * L ^ b + d) =
      ∑ nr ∈ (Finset.range (Nmax + 1)) ×ˢ (Finset.range (j + 1)),
        (c * (Polynomial.C ((PowerSeries.coeff (q * nr.1) h).coeff nr.2) *
          PowerSeries.coeff j (wildUSeries k m a ^ nr.2 * Wq ^ nr.1))).coeff (q * L ^ b + d) := by
    let filt := ((Finset.range (j + 1)) ×ˢ (Finset.range (j + 1))).filter
      (fun nr => q ∣ nr.1)
    trans (∑ nr ∈ filt,
        (c * (Polynomial.C ((PowerSeries.coeff nr.1 h).coeff nr.2) *
          PowerSeries.coeff j
            (wildUSeries k m a ^ nr.2 * wildWSeries k m b ^ nr.1))).coeff (q * L ^ b + d))
    · symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro nr hnr hnf
      simp only [Finset.mem_filter] at hnf
      rw [hh nr.1 (fun hd' => hnf ⟨hnr, hd'⟩)]; simp
    · let emb : ℕ × ℕ ↪ ℕ × ℕ :=
        ⟨fun nr => (q * nr.1, nr.2),
          fun x y hxy => Prod.ext (Nat.eq_of_mul_eq_mul_left hq_pos (Prod.mk.inj hxy).1)
            (Prod.mk.inj hxy).2⟩
      have hsub : filt ⊆ ((Finset.range (Nmax + 1)) ×ˢ (Finset.range (j + 1))).map emb := by
        intro nr hnr
        simp only [filt, emb, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
          Finset.mem_map] at hnr ⊢
        rcases hnr.2 with ⟨n, hn⟩
        refine ⟨(n, nr.2), ⟨?_, hnr.1.2⟩, Prod.ext hn.symm rfl⟩
        have : n ≤ j / q := (Nat.le_div_iff_mul_le hq_pos).mpr (by rw [mul_comm]; omega)
        simp only [Nmax]; omega
      trans (∑ nr ∈ ((Finset.range (Nmax + 1)) ×ˢ (Finset.range (j + 1))).map emb,
          (c * (Polynomial.C ((PowerSeries.coeff nr.1 h).coeff nr.2) *
            PowerSeries.coeff j
              (wildUSeries k m a ^ nr.2 * wildWSeries k m b ^ nr.1))).coeff (q * L ^ b + d))
      · apply Finset.sum_subset hsub
        intro nr hnr hnf
        simp only [filt, emb, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
          Finset.mem_map] at hnr hnf
        rcases hnr with ⟨⟨n, r⟩, ⟨_, hr⟩, hpair⟩
        have hn1 : q * n = nr.1 := (Prod.mk.inj hpair).1
        have hn2 : r = nr.2 := (Prod.mk.inj hpair).2
        rw [← hn1, ← hn2]
        have hgt : j < q * n := by
          by_contra hle
          have hltj : nr.1 < j + 1 := by omega
          exact hnf ⟨⟨hltj, hn2 ▸ hr⟩, ⟨n, hn1.symm⟩⟩
        rw [coeff_wildUW_zero_of_lt m a b (q * n) r j (by omega), mul_zero, mul_zero,
          Polynomial.coeff_zero]
      · rw [Finset.sum_map]
        apply Finset.sum_congr rfl
        intro nr _
        change (c * (Polynomial.C ((PowerSeries.coeff (q * nr.1) h).coeff nr.2) *
          PowerSeries.coeff j (wildUSeries k m a ^ nr.2 *
            wildWSeries k m b ^ (q * nr.1)))).coeff _ = _
        rw [pow_mul]
  rw [hsum_q, Finset.sum_congr rfl (fun nr _ => hterm nr.1 nr.2)]
  by_cases hi : i ≤ M'
  · rw [if_pos hi]
    have hM'_le_j : M' - i ≤ j := by simp only [j]; omega
    have hM'_le_qN : M' - i ≤ q * (Nmax - 1) := by
      simp only [Nmax, Nat.add_sub_cancel]
      have hmod := Nat.mod_lt j hq_pos
      have hdiv := Nat.div_add_mod j q
      have : q ≤ j - (M' - i) := by
        have : 1 ≤ L := by omega
        have : q * 1 ≤ q * L := Nat.mul_le_mul_left q this
        simp only [j]; omega
      omega
    rw [coeff_wildPsi_eq_sum m a b (frobTDeriv q h) (M' - i) (q * (Nmax - 1)) j
      hM'_le_qN hM'_le_j, Finset.mul_sum, Polynomial.finsetSum_coeff,
      Finset.sum_product, Finset.sum_product]
    rw [Finset.sum_range_succ']
    have hz0 : (∑ r ∈ Finset.range (j + 1),
        if i ≤ M' ∧ 1 ≤ 0 then
          (c * (Polynomial.C (((0 : ℕ) : k) * (PowerSeries.coeff (q * 0) h).coeff r) *
            PowerSeries.coeff (M' - i) (wildUSeries k m a ^ r * Wq ^ (0 - 1)))).coeff d
        else 0) = 0 := by simp
    rw [hz0, add_zero]
    symm
    let qSet := (Finset.range (q * (Nmax - 1) + 1)).filter (fun s => q ∣ s)
    trans (∑ s ∈ qSet, ∑ r ∈ Finset.range (j + 1),
        (c * (Polynomial.C ((PowerSeries.coeff s (frobTDeriv q h)).coeff r) *
          PowerSeries.coeff (M' - i)
            (wildUSeries k m a ^ r * wildWSeries k m b ^ s))).coeff d)
    · symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro s hs hns
      simp only [Finset.mem_filter] at hns
      apply Finset.sum_eq_zero
      intro r _
      simp [frobTDeriv, show ¬ q ∣ s from fun hd' => hns ⟨hs, hd'⟩]
    · apply Finset.sum_nbij' (fun s => s / q) (fun n => q * n)
      · intro s hs
        simp only [qSet, Finset.mem_filter, Finset.mem_range] at hs ⊢
        rcases hs.2 with ⟨n, rfl⟩
        rw [Nat.mul_div_cancel_left n hq_pos]
        have : n ≤ Nmax - 1 := by
          by_contra hgt
          have : q * (Nmax - 1 + 1) ≤ q * n := Nat.mul_le_mul_left q (by omega)
          have : q * (Nmax - 1) + q ≤ q * n := by rwa [mul_add, mul_one] at this
          omega
        have hNm1 : Nmax - 1 = j / q := Nat.add_sub_cancel _ 1
        have hNm2 : Nmax = j / q + 1 := rfl
        omega
      · intro n hn
        simp only [qSet, Finset.mem_filter, Finset.mem_range] at hn ⊢
        dsimp only [Nmax] at hn ⊢
        refine ⟨?_, dvd_mul_right q n⟩
        have : q * n ≤ q * (j / q) := Nat.mul_le_mul_left q (by omega)
        simpa only [Nat.add_sub_cancel] using Nat.lt_succ_of_le this
      · intro s hs
        simp only [qSet, Finset.mem_filter] at hs
        exact Nat.mul_div_cancel' hs.2
      · intro n _; exact Nat.mul_div_cancel_left n hq_pos
      · intro s hs
        simp only [qSet, Finset.mem_filter] at hs
        rcases hs.2 with ⟨n, rfl⟩
        rw [Nat.mul_div_cancel_left n hq_pos]
        apply Finset.sum_congr rfl
        intro r _
        rw [if_pos ⟨hi, by omega⟩]
        simp only [frobTDeriv, PowerSeries.coeff_mk, if_pos (dvd_mul_right q n),
          Nat.mul_div_cancel_left n hq_pos, Polynomial.coeff_smul, smul_eq_mul,
          Nat.add_sub_cancel, Wq, pow_mul, show q * n + q = q * (n + 1) by ring]
  · rw [if_neg hi]
    apply Finset.sum_eq_zero
    intro nr _; rw [if_neg (fun h => hi h.1)]

private lemma wild_full_poly_recurrence (m a b : ℕ)
    (hm : 1 ≤ m) (ha : 2 ≤ a) (hb : 2 ≤ b)
    (f g : Chart k) (hg : g ≠ 0)
    (hcompat : Compatible k (wildTransition k m a b hm (by omega) (by omega)) f g) :
    ∃ (AP BP : PowerSeries (Polynomial k)) (D : ℕ),
      BP ≠ 0 ∧
      (∀ i : ℕ, D < i → PowerSeries.coeff i AP = 0) ∧
      (∀ i : ℕ, D < i → PowerSeries.coeff i BP = 0) ∧
      BP * wildPsi k m a b f = AP * wildPsi k m a b g := by
  let φ := wildTransition k m a b hm (by omega) (by omega)
  have hφ_one : ∀ h : Chart k, IsOneSided k (φ (toOverlap k h)) :=
    fun h => (wildTransition_oneSided_and_psi m a b hm ha hb h).1
  have hφ_psi : ∀ h : Chart k, ∀ j : ℕ, negCoeffSeries k (φ (toOverlap k h)) j =
      Polynomial.toPowerSeries (PowerSeries.coeff j (wildPsi k m a b h)) :=
    fun h => (wildTransition_oneSided_and_psi m a b hm ha hb h).2
  -- Shift by X^D: replace (f, g) unchanged, look at coeff (D - J) for ALL J ≥ 0!
  rcases (formal_gaga_polynomial_recurrence k φ hφ_one f g hg hcompat).1 with
    ⟨D, A₀, B₀, hB₀_ne, hA₀_deg, hB₀_deg, hrel⟩
  -- For every J : ℕ, taking coeff (D - J) of hrel gives:
  --   ∑_{i ≤ min D J} bPS_i * p_{J - i} = ∑_{i ≤ min D J} aPS_i * q_{J - i}!
  let aPS : ℕ → PowerSeries k := fun i =>
    if i ≤ D then PowerSeries.mk (fun n => (PowerSeries.coeff n A₀).coeff (D - i)) else 0
  let bPS : ℕ → PowerSeries k := fun i =>
    if i ≤ D then PowerSeries.mk (fun n => (PowerSeries.coeff n B₀).coeff (D - i)) else 0
  have hbPS_ne : ∃ i ≤ D, bPS i ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hB₀_ne
    ext n j
    by_cases hj : j ≤ D
    · have hz := congrArg (PowerSeries.coeff n) (hall (D - j) (by omega))
      simp only [bPS, if_pos (show D - j ≤ D by omega), PowerSeries.coeff_mk,
        show D - (D - j) = j by omega, map_zero] at hz
      simpa using hz
    · simpa using Polynomial.coeff_eq_zero_of_natDegree_lt
        (lt_of_le_of_lt (hB₀_deg n) (by omega))
  have hPS_all : ∀ J : ℕ,
      ∑ i ∈ Finset.range (min D J + 1),
        bPS i * Polynomial.toPowerSeries (PowerSeries.coeff (J - i) (wildPsi k m a b f)) =
      ∑ i ∈ Finset.range (min D J + 1),
        aPS i * Polynomial.toPowerSeries (PowerSeries.coeff (J - i) (wildPsi k m a b g)) := by
    intro J
    ext n
    have hside : ∀ (S : Overlap k) (hS : IsOneSided k S) (C₀ : Chart k)
        (hC : ∀ s : ℕ, (PowerSeries.coeff s C₀).natDegree ≤ D),
        PowerSeries.coeff n
          (∑ i ∈ Finset.range (min D J + 1),
            (if i ≤ D then PowerSeries.mk (fun s => (PowerSeries.coeff s C₀).coeff (D - i))
              else 0) * negCoeffSeries k S (J - i)) =
        (PowerSeries.coeff n (S * toOverlap k C₀)).coeff ((D : ℤ) - (J : ℤ)) := by
      intro S hS C₀ hC
      rw [map_sum, PowerSeries.coeff_mul, laurent_coeff_sum]
      simp_rw [PowerSeries.coeff_mul]
      have hswap : ∀ pq ∈ antidiag n,
          (PowerSeries.coeff pq.1 S * PowerSeries.coeff pq.2 (toOverlap k C₀)).coeff
            ((D : ℤ) - (J : ℤ)) =
          ∑ i ∈ Finset.range (min D J + 1),
            (PowerSeries.coeff pq.2 C₀).coeff (D - i) *
              (PowerSeries.coeff pq.1 S).coeff (-((J - i : ℕ) : ℤ)) := by
        intro pq _
        rw [coeff_toOverlap]
        have hC_sum : (PowerSeries.coeff pq.2 C₀).toLaurent =
            ∑ i ∈ Finset.range (D + 1),
              LaurentPolynomial.C ((PowerSeries.coeff pq.2 C₀).coeff (D - i)) *
                LaurentPolynomial.T ((D - i : ℕ) : ℤ) := by
          ext e
          rw [coeff_toLaurent_apply, laurent_coeff_sum]
          by_cases he : 0 ≤ e ∧ e ≤ (D : ℤ)
          · rw [if_pos he.1, Finset.sum_eq_single (D - e.toNat)]
            · rw [← LaurentPolynomial.single_eq_C_mul_T,
                show ((D - (D - e.toNat) : ℕ) : ℤ) = e by omega]
              change _ = (Finsupp.single e _) e
              simp [show D - (D - e.toNat) = e.toNat by omega]
            · intro i hi hne
              rw [Finset.mem_range] at hi
              rw [← LaurentPolynomial.single_eq_C_mul_T]
              change (Finsupp.single _ _) e = 0
              rw [Finsupp.single_apply, if_neg (by omega)]
            · intro hmem; exact absurd (Finset.mem_range.mpr (by omega)) hmem
          · have hlhs : (if 0 ≤ e then (PowerSeries.coeff pq.2 C₀).coeff e.toNat else 0) = 0 := by
              split_ifs with h0
              · exact Polynomial.coeff_eq_zero_of_natDegree_lt
                  (lt_of_le_of_lt (hC pq.2) (by omega))
              · rfl
            rw [hlhs]; symm
            apply Finset.sum_eq_zero
            intro i hi; rw [Finset.mem_range] at hi
            rw [← LaurentPolynomial.single_eq_C_mul_T]
            change (Finsupp.single _ _) e = 0
            rw [Finsupp.single_apply, if_neg (by omega)]
        rw [hC_sum, Finset.mul_sum, laurent_coeff_sum]
        trans (∑ i ∈ Finset.range (D + 1),
            (PowerSeries.coeff pq.2 C₀).coeff (D - i) *
              (PowerSeries.coeff pq.1 S).coeff ((D : ℤ) - (J : ℤ) - ((D - i : ℕ) : ℤ)))
        · apply Finset.sum_congr rfl
          intro i _
          rw [← mul_assoc, mul_comm (PowerSeries.coeff pq.1 S),
            show LaurentPolynomial.C ((PowerSeries.coeff pq.2 C₀).coeff (D - i)) *
                PowerSeries.coeff pq.1 S * LaurentPolynomial.T ((D - i : ℕ) : ℤ) =
              ((PowerSeries.coeff pq.2 C₀).coeff (D - i)) •
                (PowerSeries.coeff pq.1 S * LaurentPolynomial.T ((D - i : ℕ) : ℤ)) by
              rw [LaurentPolynomial.smul_eq_C_mul, mul_assoc],
            laurent_coeff_smul, coeff_mul_T]
        · symm
          trans (∑ i ∈ Finset.range (min D J + 1),
              (PowerSeries.coeff pq.2 C₀).coeff (D - i) *
                (PowerSeries.coeff pq.1 S).coeff ((D : ℤ) - (J : ℤ) - ((D - i : ℕ) : ℤ)))
          · apply Finset.sum_congr rfl
            intro i hi; rw [Finset.mem_range] at hi
            congr 2; omega
          · apply Finset.sum_subset (Finset.range_mono (by omega))
            intro i hi hni
            rw [Finset.mem_range] at hi hni
            rw [hS pq.1 _ (by omega), mul_zero]
      symm
      rw [Finset.sum_congr rfl hswap, Finset.sum_comm]
      symm
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_range] at hi
      rw [if_pos (by omega), ← Finset.Nat.sum_antidiagonal_swap]
      apply Finset.sum_congr rfl
      intro pq _; simp [negCoeffSeries]
    have hL := hside (φ (toOverlap k f)) (hφ_one f) B₀ hB₀_deg
    have hR := hside (φ (toOverlap k g)) (hφ_one g) A₀ hA₀_deg
    simp_rw [hφ_psi] at hL hR
    change PowerSeries.coeff n (∑ i ∈ Finset.range (min D J + 1),
        bPS i * Polynomial.toPowerSeries (PowerSeries.coeff (J - i) (wildPsi k m a b f))) =
      PowerSeries.coeff n (∑ i ∈ Finset.range (min D J + 1),
        aPS i * Polynomial.toPowerSeries (PowerSeries.coeff (J - i) (wildPsi k m a b g)))
    rw [hL, hR, hrel]
  -- Apply the identical linear descent from PowerSeries k to Polynomial k for all J : ℕ.
  let F := FractionRing (Polynomial k)
  let K := FractionRing (PowerSeries k)
  let polyToPS : Polynomial k →+* PowerSeries k := Polynomial.coeToPowerSeries.ringHom
  let fToK : F →+* K :=
    IsLocalization.map K polyToPS
      (show nonZeroDivisors (Polynomial k) ≤
          (nonZeroDivisors (PowerSeries k)).comap polyToPS from
        fun y hy => mem_nonZeroDivisors_of_ne_zero
          (fun hz => mem_nonZeroDivisors_iff_ne_zero.mp hy
            (Polynomial.coe_injective k (show polyToPS y = 0 from hz))))
  let _ : Algebra F K := fToK.toAlgebra
  let bas := Module.Basis.ofVectorSpace F K
  let toK : PowerSeries k →+* K := algebraMap (PowerSeries k) K
  rcases hbPS_ne with ⟨i₀, hi₀D, hbi₀⟩
  have hbi₀K : toK (bPS i₀) ≠ 0 :=
    fun hz => hbi₀ (IsFractionRing.injective (PowerSeries k) K (hz.trans (map_zero toK).symm))
  have hex_idx : ∃ idx, bas.repr (toK (bPS i₀)) idx ≠ 0 := by
    by_contra hall; push Not at hall; apply hbi₀K
    apply bas.repr.injective; ext idx; simp [hall idx]
  rcases hex_idx with ⟨idx, hidx⟩
  let coord : K →ₗ[F] F := (Finsupp.lapply idx).comp bas.repr.toLinearMap
  let aF : ℕ → F := fun i => coord (toK (aPS i))
  let bF : ℕ → F := fun i => coord (toK (bPS i))
  have hsmul : ∀ (r : Polynomial k) (z : PowerSeries k),
      coord (toK (z * (r : PowerSeries k))) =
        algebraMap (Polynomial k) F r * coord (toK z) := by
    intro r z
    have : toK (z * (r : PowerSeries k)) = algebraMap (Polynomial k) F r • toK z := by
      rw [map_mul, mul_comm, Algebra.smul_def]
      change toK (polyToPS r) * toK z = fToK (algebraMap (Polynomial k) F r) * toK z
      rw [IsLocalization.map_eq]
    rw [this, LinearMap.map_smul, smul_eq_mul]
  have hden : ∀ x : F, ∃ d : Polynomial k, d ≠ 0 ∧
      ∃ n : Polynomial k, algebraMap (Polynomial k) F d * x = algebraMap (Polynomial k) F n := by
    intro x
    rcases IsFractionRing.div_surjective (A := Polynomial k) x with ⟨n, d, hd, hnd⟩
    have hd0 : d ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hd
    refine ⟨d, hd0, n, ?_⟩
    rw [← hnd, mul_div_cancel₀ _
      (fun hz => hd0 (IsFractionRing.injective (Polynomial k) F (by simpa using hz)))]
  let denOf : F → Polynomial k := fun x => Classical.epsilon (fun d => d ≠ 0 ∧
    ∃ n : Polynomial k, algebraMap (Polynomial k) F d * x = algebraMap (Polynomial k) F n)
  let M : Polynomial k := ∏ i ∈ Finset.range (D + 1), (denOf (aF i) * denOf (bF i))
  have hM_ne : M ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ =>
    mul_ne_zero (Classical.epsilon_spec (hden (aF i))).1 (Classical.epsilon_spec (hden (bF i))).1
  have hMa : ∀ i ∈ Finset.range (D + 1), ∃ n : Polynomial k,
      algebraMap (Polynomial k) F M * aF i = algebraMap (Polynomial k) F n := by
    intro i hi
    rcases (Classical.epsilon_spec (hden (aF i))).2 with ⟨n, hn⟩
    rcases dvd_trans (dvd_mul_right (denOf (aF i)) (denOf (bF i)))
      (Finset.dvd_prod_of_mem (fun j => denOf (aF j) * denOf (bF j)) hi) with ⟨c, hc⟩
    exact ⟨c * n, by
      have hMc : M = denOf (aF i) * c := hc
      calc algebraMap (Polynomial k) F M * aF i
          = algebraMap (Polynomial k) F c *
              (algebraMap (Polynomial k) F (denOf (aF i)) * aF i) := by
              rw [hMc, map_mul]; ring
        _ = algebraMap (Polynomial k) F (c * n) := by rw [hn, map_mul]⟩
  have hMb : ∀ i ∈ Finset.range (D + 1), ∃ n : Polynomial k,
      algebraMap (Polynomial k) F M * bF i = algebraMap (Polynomial k) F n := by
    intro i hi
    rcases (Classical.epsilon_spec (hden (bF i))).2 with ⟨n, hn⟩
    rcases dvd_trans (dvd_mul_left (denOf (bF i)) (denOf (aF i)))
      (Finset.dvd_prod_of_mem (fun j => denOf (aF j) * denOf (bF j)) hi) with ⟨c, hc⟩
    exact ⟨c * n, by
      have hMc : M = denOf (bF i) * c := hc
      calc algebraMap (Polynomial k) F M * bF i
          = algebraMap (Polynomial k) F c *
              (algebraMap (Polynomial k) F (denOf (bF i)) * bF i) := by
              rw [hMc, map_mul]; ring
        _ = algebraMap (Polynomial k) F (c * n) := by rw [hn, map_mul]⟩
  let aP : ℕ → Polynomial k := fun i =>
    if i ∈ Finset.range (D + 1) then
      Classical.epsilon (fun n =>
        algebraMap (Polynomial k) F M * aF i = algebraMap (Polynomial k) F n)
    else 0
  let bP : ℕ → Polynomial k := fun i =>
    if i ∈ Finset.range (D + 1) then
      Classical.epsilon (fun n =>
        algebraMap (Polynomial k) F M * bF i = algebraMap (Polynomial k) F n)
    else 0
  let AP : PowerSeries (Polynomial k) := PowerSeries.mk aP
  let BP : PowerSeries (Polynomial k) := PowerSeries.mk bP
  have hBP_ne : BP ≠ 0 := by
    intro hz
    have h0 := congrArg (PowerSeries.coeff i₀) hz
    simp only [BP, PowerSeries.coeff_mk, map_zero] at h0
    have hhi : i₀ ∈ Finset.range (D + 1) := Finset.mem_range.mpr (by omega)
    have hspec : algebraMap (Polynomial k) F M * bF i₀ = algebraMap (Polynomial k) F (bP i₀) := by
      simp only [bP, if_pos hhi]; exact Classical.epsilon_spec (hMb i₀ hhi)
    rw [h0, map_zero] at hspec
    have hMF : algebraMap (Polynomial k) F M ≠ 0 :=
      fun hm0 => hM_ne (IsFractionRing.injective (Polynomial k) F (by simpa using hm0))
    exact mul_ne_zero hMF hidx hspec
  refine ⟨AP, BP, D, hBP_ne, ?_, ?_, ?_⟩
  · intro i hi
    rw [PowerSeries.coeff_mk]; simp only [aP, Finset.mem_range, if_neg (show ¬ i < D + 1 by omega)]
  · intro i hi
    rw [PowerSeries.coeff_mk]; simp only [bP, Finset.mem_range, if_neg (show ¬ i < D + 1 by omega)]
  · apply PowerSeries.ext; intro J
    have hside : ∀ (CP : ℕ → Polynomial k) (hC : ∀ i, D < i → CP i = 0) (h : Chart k),
        PowerSeries.coeff J (PowerSeries.mk CP * wildPsi k m a b h) =
          ∑ i ∈ Finset.range (min D J + 1),
            CP i * PowerSeries.coeff (J - i) (wildPsi k m a b h) := by
      intro CP hC h
      rw [PowerSeries.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun i j => PowerSeries.coeff i (PowerSeries.mk CP) *
            PowerSeries.coeff j (wildPsi k m a b h))]
      simp only [PowerSeries.coeff_mk]
      symm
      apply Finset.sum_subset (Finset.range_mono (by omega))
      intro i hi hni
      rw [Finset.mem_range] at hi hni
      rw [hC i (by omega), zero_mul]
    rw [hside bP (fun i hi => if_neg (by rw [Finset.mem_range]; omega)) f,
      hside aP (fun i hi => if_neg (by rw [Finset.mem_range]; omega)) g]
    apply IsFractionRing.injective (Polynomial k) F
    have hK := congrArg (fun z => coord (toK z)) (hPS_all J)
    simp only [map_sum, hsmul] at hK
    simp only [map_sum, map_mul]
    calc ∑ i ∈ Finset.range (min D J + 1),
          algebraMap (Polynomial k) F (bP i) *
            algebraMap (Polynomial k) F (PowerSeries.coeff (J - i) (wildPsi k m a b f))
        = algebraMap (Polynomial k) F M *
            ∑ i ∈ Finset.range (min D J + 1),
              algebraMap (Polynomial k) F (PowerSeries.coeff (J - i) (wildPsi k m a b f)) *
                bF i := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro i hi
            have hiD : i ∈ Finset.range (D + 1) :=
              Finset.mem_range.mpr (by rw [Finset.mem_range] at hi; omega)
            have hspec : algebraMap (Polynomial k) F M * bF i =
                algebraMap (Polynomial k) F (bP i) := by
              simp only [bP, if_pos hiD]; exact Classical.epsilon_spec (hMb i hiD)
            rw [← hspec]; ring
      _ = algebraMap (Polynomial k) F M *
            ∑ i ∈ Finset.range (min D J + 1),
              algebraMap (Polynomial k) F (PowerSeries.coeff (J - i) (wildPsi k m a b g)) *
                aF i := by rw [hK]
      _ = ∑ i ∈ Finset.range (min D J + 1),
            algebraMap (Polynomial k) F (aP i) *
              algebraMap (Polynomial k) F (PowerSeries.coeff (J - i) (wildPsi k m a b g)) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro i hi
            have hiD : i ∈ Finset.range (D + 1) :=
              Finset.mem_range.mpr (by rw [Finset.mem_range] at hi; omega)
            have hspec : algebraMap (Polynomial k) F M * aF i =
                algebraMap (Polynomial k) F (aP i) := by
              simp only [aP, if_pos hiD]; exact Classical.epsilon_spec (hMa i hiD)
            rw [← hspec]; ring

private lemma t_deriv_prop_of_BP_eq (m a b D q : ℕ)
    (hm : 1 ≤ m) (ha : 2 ≤ a) (hab : a < b) (hq : IsFrobExp k q)
    (AP BP : PowerSeries (Polynomial k)) (hBP_ne : BP ≠ 0)
    (hAP_deg : ∀ i : ℕ, D < i → PowerSeries.coeff i AP = 0)
    (hBP_deg : ∀ i : ℕ, D < i → PowerSeries.coeff i BP = 0)
    (f g : Chart k) (hf : IsTPowSupported q f) (hg : IsTPowSupported q g)
    (heq : BP * wildPsi k m a b f = AP * wildPsi k m a b g) :
    frobTDeriv q f * g = f * frobTDeriv q g := by
  let aP : ℕ → Polynomial k := fun i => PowerSeries.coeff i AP
  let bP : ℕ → Polynomial k := fun i => PowerSeries.coeff i BP
  let MP : ℕ := (Finset.range (D + 1)).sup (fun i => max (aP i).natDegree (bP i).natDegree)
  have haP_deg : ∀ i ∈ Finset.range (D + 1), (aP i).natDegree ≤ MP :=
    fun i hi => le_trans (le_max_left _ _)
      (Finset.le_sup (f := fun j => max (aP j).natDegree (bP j).natDegree) hi)
  have hbP_deg : ∀ i ∈ Finset.range (D + 1), (bP i).natDegree ≤ MP :=
    fun i hi => le_trans (le_max_right _ _)
      (Finset.le_sup (f := fun j => max (aP j).natDegree (bP j).natDegree) hi)
  have hrec : ∀ J : ℕ, D ≤ J →
      ∑ i ∈ Finset.range (D + 1), bP i * PowerSeries.coeff (J - i) (wildPsi k m a b f) =
        ∑ i ∈ Finset.range (D + 1), aP i * PowerSeries.coeff (J - i) (wildPsi k m a b g) := by
    intro J hJ
    have hside : ∀ (CP : PowerSeries (Polynomial k))
        (hC : ∀ i, D < i → PowerSeries.coeff i CP = 0) (h : Chart k),
        PowerSeries.coeff J (CP * wildPsi k m a b h) =
          ∑ i ∈ Finset.range (D + 1),
            PowerSeries.coeff i CP * PowerSeries.coeff (J - i) (wildPsi k m a b h) := by
      intro CP hC h
      rw [PowerSeries.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun i j => PowerSeries.coeff i CP * PowerSeries.coeff j (wildPsi k m a b h))]
      symm
      apply Finset.sum_subset (Finset.range_mono (by omega))
      intro i _ hi; rw [Finset.mem_range] at hi; rw [hC i (by omega), zero_mul]
    have hJ' := congrArg (PowerSeries.coeff J) heq
    rwa [hside BP hBP_deg f, hside AP hAP_deg g] at hJ'
  have hderiv_eq : BP * wildPsi k m a b (frobTDeriv q f) =
      AP * wildPsi k m a b (frobTDeriv q g) := by
    ext M' d
    have hprod : ∀ (CP : PowerSeries (Polynomial k))
        (hC : ∀ i, D < i → PowerSeries.coeff i CP = 0) (h : Chart k),
        (PowerSeries.coeff M' (CP * wildPsi k m a b h)).coeff d =
          ∑ i ∈ Finset.range (D + 1),
            if i ≤ M' then
              (PowerSeries.coeff i CP *
                PowerSeries.coeff (M' - i) (wildPsi k m a b h)).coeff d
            else 0 := by
      intro CP hC h
      rw [PowerSeries.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun i j => PowerSeries.coeff i CP * PowerSeries.coeff j (wildPsi k m a b h)),
        Polynomial.finsetSum_coeff]
      by_cases hDM : D ≤ M'
      · symm
        trans (∑ i ∈ Finset.range (D + 1),
            (PowerSeries.coeff i CP *
              PowerSeries.coeff (M' - i) (wildPsi k m a b h)).coeff d)
        · apply Finset.sum_congr rfl
          intro i hi; rw [Finset.mem_range] at hi; rw [if_pos (by omega)]
        · apply Finset.sum_subset (Finset.range_mono (by omega))
          intro i _ hi; rw [Finset.mem_range] at hi
          rw [hC i (by omega), zero_mul, Polynomial.coeff_zero]
      · trans (∑ i ∈ Finset.range (M' + 1),
            if i ≤ M' then
              (PowerSeries.coeff i CP *
                PowerSeries.coeff (M' - i) (wildPsi k m a b h)).coeff d
            else 0)
        · apply Finset.sum_congr rfl
          intro i hi; rw [Finset.mem_range] at hi; rw [if_pos (by omega)]
        · apply Finset.sum_subset (Finset.range_mono (by omega))
          intro i _ hi; rw [Finset.mem_range] at hi; rw [if_neg (by omega)]
    have hdeg_b : ∀ (CP : PowerSeries (Polynomial k))
        (hCP : ∀ i ∈ Finset.range (D + 1), (PowerSeries.coeff i CP).natDegree ≤ MP)
        (h : Chart k) (hh : IsTPowSupported q h),
        ∀ i ∈ Finset.range (D + 1), i ≤ M' →
          (PowerSeries.coeff i CP *
            PowerSeries.coeff (M' - i) (wildPsi k m a b h)).natDegree ≤ M' ^ b + MP := by
      intro CP hCP h hh i hi hiM
      refine le_trans Polynomial.natDegree_mul_le ?_
      rw [add_comm]
      refine Nat.add_le_add ?_ (hCP i hi)
      rw [wildPsi, PowerSeries.coeff_mk]
      apply Polynomial.natDegree_sum_le_of_forall_le
      intro nr _
      by_cases hcz : (PowerSeries.coeff nr.1 h).coeff nr.2 = 0
      · simp [hcz]
      · have hdvd : q ∣ nr.1 := by
          by_contra hnd; exact hcz (by rw [hh nr.1 hnd, Polynomial.coeff_zero])
        rcases hdvd with ⟨n, hn⟩
        refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
        rw [hn, pow_mul, PowerSeries.coeff_mul]
        apply Polynomial.natDegree_sum_le_of_forall_le
        intro uv huv
        rw [mem_antidiag] at huv
        refine le_trans Polynomial.natDegree_mul_le ?_
        have h1 := coeff_wildU_pow_deg_le (k := k) m a nr.2 uv.1 (by omega)
        have h1' : uv.1 ^ a ≤ uv.1 ^ b := by
          by_cases hu0 : uv.1 = 0
          · rw [hu0, zero_pow (show a ≠ 0 by omega), zero_pow (show b ≠ 0 by omega)]
          · exact Nat.pow_le_pow_right (by omega) (by omega)
        have h2 := coeff_wildW_frob_pow_deg_le (k := k) m b q n uv.2 hq (by omega)
        exact le_trans (Nat.add_le_add (le_trans h1 h1') h2)
          (le_trans (pow_add_superadd b uv.1 uv.2 (by omega))
            (by rw [huv]; exact Nat.pow_le_pow_left (by omega) b))
    rw [hprod BP hBP_deg (frobTDeriv q f), hprod AP hAP_deg (frobTDeriv q g)]
    by_cases hd : d ≤ M' ^ b + MP
    · let L : ℕ := max D (max (max m 2) (4 * ((q + M' + 1) ^ b + MP + 4)))
      have hL2 : max (max m 2) (4 * ((q + M' + 1) ^ b + MP + 4)) ≤ L := le_max_right _ _
      have hJD : D ≤ q * L + M' := by
        have : L ≤ q * L := by simpa using Nat.mul_le_mul_right L hq.1
        have : D ≤ L := le_max_left _ _
        omega
      have hspec := congrArg (fun P : Polynomial k => P.coeff (q * L ^ b + d))
        (hrec (q * L + M') hJD)
      simp only [Polynomial.finsetSum_coeff] at hspec
      rw [← Finset.sum_congr rfl (fun i hi =>
          t_window_isolation_single m a b q hm ha hab hq f hf (bP i) MP M' i L d
            (hbP_deg i hi) hL2 hd),
        ← Finset.sum_congr rfl (fun i hi =>
          t_window_isolation_single m a b q hm ha hab hq g hg (aP i) MP M' i L d
            (haP_deg i hi) hL2 hd),
        hspec]
    · have hfs : IsTPowSupported q (frobTDeriv q f) := fun s hs => by simp [frobTDeriv, hs]
      have hgs : IsTPowSupported q (frobTDeriv q g) := fun s hs => by simp [frobTDeriv, hs]
      rw [Finset.sum_eq_zero (fun i hi => by
          split_ifs with hiM
          · exact Polynomial.coeff_eq_zero_of_natDegree_lt
              (lt_of_le_of_lt (hdeg_b BP hbP_deg _ hfs i hi hiM) (by omega))
          · rfl),
        Finset.sum_eq_zero (fun i hi => by
          split_ifs with hiM
          · exact Polynomial.coeff_eq_zero_of_natDegree_lt
              (lt_of_le_of_lt (hdeg_b AP haP_deg _ hgs i hi hiM) (by omega))
          · rfl)]
  have hcross : BP * wildPsi k m a b (frobTDeriv q f * g) =
      BP * wildPsi k m a b (f * frobTDeriv q g) := by
    rw [wildPsi_mul, wildPsi_mul, ← mul_assoc, hderiv_eq, mul_assoc,
      mul_comm (wildPsi k m a b (frobTDeriv q g)) (wildPsi k m a b g),
      ← mul_assoc, ← heq, mul_assoc]
  exact wildPsi_injective m a b _ _ (mul_left_cancel₀ hBP_ne hcross)

/-! ### Parallel `x`-window isolation on `p₀, q₀ ∈ k[x^q]` -/

private lemma coeff_wildPsi_C (m a b : ℕ) (p : Polynomial k) (j M : ℕ) (hM : p.natDegree ≤ M) :
    PowerSeries.coeff j (wildPsi k m a b (PowerSeries.C p)) =
      ∑ r ∈ Finset.range (M + 1),
        Polynomial.C (p.coeff r) * PowerSeries.coeff j (wildUSeries k m a ^ r) := by
  rw [coeff_wildPsi_eq_sum m a b (PowerSeries.C p) j j (max j M) le_rfl (le_max_left _ _),
    Finset.sum_product, Finset.sum_eq_single 0]
  · simp only [PowerSeries.coeff_C, ↓reduceIte, pow_zero, mul_one]
    symm
    apply Finset.sum_subset (Finset.range_mono (Nat.add_le_add_right (le_max_right j M) 1))
    intro r _ hr; rw [Finset.mem_range] at hr
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), map_zero, zero_mul]
  · intro n _ hn; simp [PowerSeries.coeff_C, hn]
  · simp

private lemma x_window_isolation_single (m a b q : ℕ)
    (hm : 1 ≤ m) (ha : 2 ≤ a) (hq : IsFrobExp k q)
    (p : Polynomial k) (hp : IsXPowSupported q p)
    (c : Polynomial k) (MP M' i L d : ℕ)
    (hc : c.natDegree ≤ MP)
    (hL : max (max m 2) ((M' + 1) ^ a + MP + 4) ≤ L)
    (hd : d ≤ M' ^ a + MP) :
    (c * PowerSeries.coeff (q * L + M' - i) (wildPsi k m a b (PowerSeries.C p))).coeff
        (q * L ^ a + d) =
      if i ≤ M' then
        (c * PowerSeries.coeff (M' - i)
          (wildPsi k m a b (PowerSeries.C (frobXDeriv q p)))).coeff d
      else 0 := by
  have hq_pos : 1 ≤ q := hq.1
  have hL_m : max m 2 ≤ L := le_trans (le_max_left _ _) hL
  have hL_big : (M' + 1) ^ a + MP + 4 ≤ L := le_trans (le_max_right _ _) hL
  have hM'_lt_L : M' < L := by
    have : M' + 1 ≤ (M' + 1) ^ a := Nat.le_self_pow (by omega) (M' + 1)
    omega
  have hF0 : wildUPoly k m a 0 = 0 := by simp [wildUPoly]
  have hF_eq : ∀ r : ℕ, max m 2 ≤ r → wildUPoly k m a r = Polynomial.X ^ (r ^ a) := by
    intro r hr
    simp [wildUPoly, show r ≠ 0 by omega, show r ≠ 1 by omega, show m ≤ r by omega]
  have hF_deg : ∀ r : ℕ, r < L → (wildUPoly k m a r).natDegree ≤ r ^ a :=
    fun r _ => wildUPoly_deg_le m a r
  rcases split_series_single_jump (k := k) (wildUPoly k m a) a q m L ha hq hL_m hF0 hF_eq
    with ⟨hsplit, hgt_dvd, hlt_agree⟩
  set Uq : PowerSeries (Polynomial k) := wildUSeries k m a ^ q
  set U_lt : PowerSeries (Polynomial k) :=
    PowerSeries.mk fun j => if q ∣ j ∧ j / q < L then (wildUPoly k m a (j / q)) ^ q else 0
  set U_eq : PowerSeries (Polynomial k) :=
    PowerSeries.C (Polynomial.X ^ (q * L ^ a)) * PowerSeries.X ^ (q * L)
  set U_gt : PowerSeries (Polynomial k) :=
    PowerSeries.mk fun j => if q ∣ j ∧ L < j / q then (wildUPoly k m a (j / q)) ^ q else 0
  have henv := trunc_frob_series_envelope (k := k) (wildUPoly k m a) U_lt a q L (by omega)
    (by omega) hq_pos hF_deg (fun j => PowerSeries.coeff_mk j _)
  set j := q * L + M' - i
  have hterm : ∀ n : ℕ,
      (c * (Polynomial.C (p.coeff (q * n)) *
        PowerSeries.coeff j (Uq ^ n))).coeff (q * L ^ a + d) =
      if i ≤ M' ∧ 1 ≤ n then
        (c * (Polynomial.C ((n : k) * p.coeff (q * n)) *
          PowerSeries.coeff (M' - i) (Uq ^ (n - 1)))).coeff d
      else 0 := by
    intro n
    rcases binomial_linear_approx U_lt U_eq U_gt n with ⟨R₁, R₂, hbin⟩
    have hUq_eq : Uq = U_lt + U_eq + U_gt := hsplit
    rw [hUq_eq, hbin]
    simp only [map_add, mul_add, Polynomial.coeff_add]
    have hp1 : (c * (Polynomial.C (p.coeff (q * n)) *
        PowerSeries.coeff j (U_lt ^ n))).coeff (q * L ^ a + d) = 0 := by
      by_cases hz : PowerSeries.coeff j (U_lt ^ n) = 0
      · simp [hz]
      · rcases henv n j hz with ⟨⟨R, hR⟩, hdeg⟩
        rw [hR, Nat.mul_div_cancel_left R hq_pos] at hdeg
        have hbound := x_window_small_bound (a := a) (q := q) (M' := M') (MP := MP)
          (L := L) (R := R) ha hq_pos hL_big (by rw [← hR]; simp only [j]; omega)
        apply Polynomial.coeff_eq_zero_of_natDegree_lt
        have h1 : (c * (Polynomial.C (p.coeff (q * n)) *
            PowerSeries.coeff j (U_lt ^ n))).natDegree ≤
            MP + q * degEnvelope a (L - 1) R := by
          rw [hR]
          exact le_trans Polynomial.natDegree_mul_le
            (Nat.add_le_add hc (le_trans (Polynomial.natDegree_C_mul_le _ _) hdeg))
        omega
    have hp3 : PowerSeries.coeff j (U_eq ^ 2 * R₂) = 0 := by
      have hrew : U_eq ^ 2 * R₂ =
          PowerSeries.X ^ (2 * (q * L)) *
            (PowerSeries.C (Polynomial.X ^ (q * L ^ a)) ^ 2 * R₂) := by
        simp only [U_eq]; ring
      rw [hrew, PowerSeries.coeff_X_pow_mul', if_neg]
      have : q * M' < q * L := Nat.mul_lt_mul_of_pos_left hM'_lt_L hq_pos
      have : M' ≤ q * M' := by simpa using Nat.mul_le_mul_right M' hq_pos
      simp only [j]; omega
    have hp4 : (c * (Polynomial.C (p.coeff (q * n)) *
        PowerSeries.coeff j (U_gt * R₁))).coeff (q * L ^ a + d) = 0 := by
      have hdvd : Polynomial.X ^ (q * (L + 1) ^ a) ∣
          c * (Polynomial.C (p.coeff (q * n)) * PowerSeries.coeff j (U_gt * R₁)) := by
        refine dvd_mul_of_dvd_right (dvd_mul_of_dvd_right ?_ _) _
        rw [PowerSeries.coeff_mul]
        exact Finset.dvd_sum fun uv _ => dvd_mul_of_dvd_left (hgt_dvd uv.1) _
      rcases hdvd with ⟨Q, hQ⟩
      rw [hQ, Polynomial.coeff_X_pow_mul', if_neg]
      have hgap : q * (a * L ^ (a - 1)) ≤ q * (L + 1) ^ a - q * L ^ a := by
        rw [← Nat.mul_sub_left_distrib]
        exact Nat.mul_le_mul_left q (pow_succ_sub_ge a L (by omega))
      have hd_lt : d < q * (a * L ^ (a - 1)) := by
        have h1 : d < L := by
          have : M' ^ a ≤ (M' + 1) ^ a := Nat.pow_le_pow_left (by omega) a
          omega
        have h2 : L ≤ q * (a * L ^ (a - 1)) := by
          calc L = 1 * (1 * L ^ 1) := by simp
            _ ≤ q * (a * L ^ (a - 1)) :=
                Nat.mul_le_mul hq_pos
                  (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by omega) (by omega)))
        exact lt_of_lt_of_le h1 h2
      omega
    rw [hp1, zero_add, hp3, mul_zero, mul_zero, Polynomial.coeff_zero, add_zero, hp4, add_zero]
    have hn_cast : (n : PowerSeries (Polynomial k)) =
        PowerSeries.C (Polynomial.C (n : k)) := by simp [map_natCast]
    have hrew2 : (n : PowerSeries (Polynomial k)) * (U_eq * U_lt ^ (n - 1)) =
        PowerSeries.X ^ (q * L) *
          (PowerSeries.C (Polynomial.C (n : k) * Polynomial.X ^ (q * L ^ a)) *
            U_lt ^ (n - 1)) := by
      rw [hn_cast]; simp only [U_eq, map_mul]; ring
    rw [hrew2, PowerSeries.coeff_X_pow_mul']
    by_cases hn0 : n = 0
    · subst hn0; simp
    · by_cases hi : i ≤ M'
      · have hj_eq : j = q * L + M' - i := rfl
        rw [if_pos (by omega), if_pos ⟨hi, by omega⟩,
          show j - q * L = M' - i by omega, PowerSeries.coeff_C_mul]
        have hpow_ag : ∀ t : ℕ, ∀ s < q * L,
            PowerSeries.coeff s (U_lt ^ t) = PowerSeries.coeff s (Uq ^ t) := by
          intro t
          induction t with
          | zero => intro _ _; rfl
          | succ t iht =>
            intro s hs
            rw [pow_succ, pow_succ, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
            apply Finset.sum_congr rfl
            intro uv huv; rw [mem_antidiag] at huv
            exact congrArg₂ (· * ·) (iht uv.1 (by omega)) (hlt_agree uv.2 (by omega))
        rw [hpow_ag (n - 1) (M' - i) (by
          have : M' < q * L := lt_of_lt_of_le hM'_lt_L
            (by simpa using Nat.mul_le_mul_right L hq_pos)
          omega)]
        have hshift : c * (Polynomial.C (p.coeff (q * n)) *
            (Polynomial.C (n : k) * Polynomial.X ^ (q * L ^ a) *
              PowerSeries.coeff (M' - i) (Uq ^ (n - 1)))) =
          Polynomial.X ^ (q * L ^ a) *
            (c * (Polynomial.C ((n : k) * p.coeff (q * n)) *
              PowerSeries.coeff (M' - i) (Uq ^ (n - 1)))) := by
          rw [Polynomial.C_mul]; ring
        rw [hshift, add_comm (q * L ^ a) d, Polynomial.coeff_X_pow_mul, ← hUq_eq]
      · have hnot : ¬ q * L ≤ j := by
          have : j = q * L + M' - i := rfl
          have : 1 ≤ q * L := Nat.mul_pos hq_pos (by omega)
          omega
        rw [if_neg hnot, if_neg (fun h => hi h.1)]
        simp
  let N := p.natDegree + 1
  rw [coeff_wildPsi_C m a b p j (q * N) (by
      have : p.natDegree ≤ q * p.natDegree :=
        by simpa using Nat.mul_le_mul_right p.natDegree hq_pos
      simp only [N]; nlinarith),
    Finset.mul_sum, Polynomial.finsetSum_coeff]
  have hsum_q :
      ∑ r ∈ Finset.range (q * N + 1),
        (c * (Polynomial.C (p.coeff r) *
          PowerSeries.coeff j (wildUSeries k m a ^ r))).coeff (q * L ^ a + d) =
      ∑ n ∈ Finset.range (N + 1),
        (c * (Polynomial.C (p.coeff (q * n)) *
          PowerSeries.coeff j (Uq ^ n))).coeff (q * L ^ a + d) := by
    let qSet := (Finset.range (q * N + 1)).filter (fun r => q ∣ r)
    trans (∑ r ∈ qSet,
        (c * (Polynomial.C (p.coeff r) *
          PowerSeries.coeff j (wildUSeries k m a ^ r))).coeff (q * L ^ a + d))
    · symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro r hr hnr
      simp only [Finset.mem_filter] at hnr
      rw [hp r (fun hd' => hnr ⟨hr, hd'⟩)]; simp
    · apply Finset.sum_nbij' (fun r => r / q) (fun n => q * n)
      · intro r hr
        simp only [qSet, Finset.mem_filter, Finset.mem_range] at hr ⊢
        rcases hr.2 with ⟨n, rfl⟩
        rw [Nat.mul_div_cancel_left n hq_pos]
        by_contra hgt
        have : q * (N + 1) ≤ q * n := Nat.mul_le_mul_left q (by omega)
        nlinarith
      · intro n hn
        simp only [qSet, Finset.mem_filter, Finset.mem_range] at hn ⊢
        exact ⟨by have : q * n ≤ q * N := Nat.mul_le_mul_left q (by omega); omega,
          dvd_mul_right q n⟩
      · intro r hr; simp only [qSet, Finset.mem_filter] at hr; exact Nat.mul_div_cancel' hr.2
      · intro n _; exact Nat.mul_div_cancel_left n hq_pos
      · intro r hr
        simp only [qSet, Finset.mem_filter] at hr
        rcases hr.2 with ⟨n, rfl⟩
        rw [Nat.mul_div_cancel_left n hq_pos]
        simp [Uq, pow_mul]
  rw [hsum_q, Finset.sum_congr rfl (fun n _ => hterm n)]
  have hfx_coeff : ∀ r : ℕ, (frobXDeriv q p).coeff r =
      if q ∣ r then ((r / q + 1 : ℕ) : k) * p.coeff (r + q) else 0 := by
    intro r
    simp only [frobXDeriv, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
    by_cases hdvd : q ∣ r
    · rcases hdvd with ⟨n, rfl⟩
      rw [if_pos (dvd_mul_right q n), Nat.mul_div_cancel_left n hq_pos]
      by_cases hn : n < p.natDegree + 1
      · rw [Finset.sum_eq_single n]
        · simp [show q * (n + 1) = q * n + q by ring]
        · intro n' _ hne
          rw [if_neg (fun h => hne (Nat.eq_of_mul_eq_mul_left hq_pos h))]
        · intro hm; exact absurd (Finset.mem_range.mpr hn) hm
      · rw [Finset.sum_eq_zero,
          Polynomial.coeff_eq_zero_of_natDegree_lt (by
            have : n ≤ q * n := by simpa using Nat.mul_le_mul_right n hq_pos
            omega),
          mul_zero]
        intro n' hn'; rw [Finset.mem_range] at hn'
        rw [if_neg (fun h => by have := Nat.eq_of_mul_eq_mul_left hq_pos h; omega)]
    · rw [if_neg hdvd]
      apply Finset.sum_eq_zero
      intro n _; rw [if_neg (fun h => hdvd ⟨n, h.symm⟩)]
  have hfx_deg : (frobXDeriv q p).natDegree ≤ q * (N - 1) := by
    simp only [frobXDeriv, N, Nat.add_sub_cancel]
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro n hn; rw [Finset.mem_range] at hn
    exact le_trans (Polynomial.natDegree_monomial_le _)
      (Nat.mul_le_mul_left q (by omega))
  by_cases hi : i ≤ M'
  · rw [if_pos hi, Finset.sum_range_succ']
    simp only [show ¬ (1 ≤ 0) by omega, and_false, if_false, add_zero]
    rw [coeff_wildPsi_C m a b (frobXDeriv q p) (M' - i) (q * (N - 1)) hfx_deg,
      Finset.mul_sum, Polynomial.finsetSum_coeff]
    symm
    let qSet := (Finset.range (q * (N - 1) + 1)).filter (fun r => q ∣ r)
    trans (∑ r ∈ qSet, (c * (Polynomial.C ((frobXDeriv q p).coeff r) *
        PowerSeries.coeff (M' - i) (wildUSeries k m a ^ r))).coeff d)
    · symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro r hr hnr
      simp only [Finset.mem_filter] at hnr
      rw [hfx_coeff, if_neg (fun hd' => hnr ⟨hr, hd'⟩)]; simp
    · apply Finset.sum_nbij' (fun r => r / q) (fun n => q * n)
      · intro r hr
        simp only [qSet, Finset.mem_filter, Finset.mem_range] at hr ⊢
        rcases hr.2 with ⟨n, rfl⟩
        rw [Nat.mul_div_cancel_left n hq_pos]
        have : n ≤ N - 1 := by
          by_contra hgt
          have : q * (N - 1 + 1) ≤ q * n := Nat.mul_le_mul_left q (by omega)
          nlinarith
        simp only [N] at this ⊢; omega
      · intro n hn
        simp only [qSet, Finset.mem_filter, Finset.mem_range] at hn ⊢
        have hnle : n ≤ p.natDegree := by dsimp only [N] at hn; omega
        have hqn : q * n ≤ q * p.natDegree := Nat.mul_le_mul_left q hnle
        exact ⟨by dsimp only [N]; simp only [Nat.add_sub_cancel]; omega,
          dvd_mul_right q n⟩
      · intro r hr; simp only [qSet, Finset.mem_filter] at hr; exact Nat.mul_div_cancel' hr.2
      · intro n _; exact Nat.mul_div_cancel_left n hq_pos
      · intro r hr
        simp only [qSet, Finset.mem_filter] at hr
        rcases hr.2 with ⟨n, rfl⟩
        rw [Nat.mul_div_cancel_left n hq_pos, if_pos ⟨hi, by omega⟩, hfx_coeff,
          if_pos (dvd_mul_right q n), Nat.mul_div_cancel_left n hq_pos]
        simp [Uq, pow_mul, show q * n + q = q * (n + 1) by ring]
  · rw [if_neg hi]
    apply Finset.sum_eq_zero
    intro n _; rw [if_neg (fun h => hi h.1)]

private lemma x_deriv_prop_of_BP_eq (m a b D q : ℕ)
    (hm : 1 ≤ m) (ha : 2 ≤ a) (hq : IsFrobExp k q)
    (AP BP : PowerSeries (Polynomial k)) (hBP_ne : BP ≠ 0)
    (hAP_deg : ∀ i : ℕ, D < i → PowerSeries.coeff i AP = 0)
    (hBP_deg : ∀ i : ℕ, D < i → PowerSeries.coeff i BP = 0)
    (p₀ q₀ : Polynomial k) (hp₀ : IsXPowSupported q p₀) (hq₀ : IsXPowSupported q q₀)
    (heq : BP * wildPsi k m a b (PowerSeries.C p₀) =
      AP * wildPsi k m a b (PowerSeries.C q₀)) :
    frobXDeriv q p₀ * q₀ = p₀ * frobXDeriv q q₀ := by
  let aP : ℕ → Polynomial k := fun i => PowerSeries.coeff i AP
  let bP : ℕ → Polynomial k := fun i => PowerSeries.coeff i BP
  let MP : ℕ := (Finset.range (D + 1)).sup (fun i => max (aP i).natDegree (bP i).natDegree)
  have haP_deg : ∀ i ∈ Finset.range (D + 1), (aP i).natDegree ≤ MP :=
    fun i hi => le_trans (le_max_left _ _)
      (Finset.le_sup (f := fun j => max (aP j).natDegree (bP j).natDegree) hi)
  have hbP_deg : ∀ i ∈ Finset.range (D + 1), (bP i).natDegree ≤ MP :=
    fun i hi => le_trans (le_max_right _ _)
      (Finset.le_sup (f := fun j => max (aP j).natDegree (bP j).natDegree) hi)
  have hrec : ∀ J : ℕ, D ≤ J →
      ∑ i ∈ Finset.range (D + 1),
        bP i * PowerSeries.coeff (J - i) (wildPsi k m a b (PowerSeries.C p₀)) =
      ∑ i ∈ Finset.range (D + 1),
        aP i * PowerSeries.coeff (J - i) (wildPsi k m a b (PowerSeries.C q₀)) := by
    intro J hJ
    have hside : ∀ (CP : PowerSeries (Polynomial k))
        (hC : ∀ i, D < i → PowerSeries.coeff i CP = 0) (p : Polynomial k),
        PowerSeries.coeff J (CP * wildPsi k m a b (PowerSeries.C p)) =
          ∑ i ∈ Finset.range (D + 1),
            PowerSeries.coeff i CP *
              PowerSeries.coeff (J - i) (wildPsi k m a b (PowerSeries.C p)) := by
      intro CP hC p
      rw [PowerSeries.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun i j => PowerSeries.coeff i CP *
            PowerSeries.coeff j (wildPsi k m a b (PowerSeries.C p)))]
      symm
      apply Finset.sum_subset (Finset.range_mono (by omega))
      intro i _ hi; rw [Finset.mem_range] at hi; rw [hC i (by omega), zero_mul]
    have hJ' := congrArg (PowerSeries.coeff J) heq
    rwa [hside BP hBP_deg p₀, hside AP hAP_deg q₀] at hJ'
  have hderiv_eq : BP * wildPsi k m a b (PowerSeries.C (frobXDeriv q p₀)) =
      AP * wildPsi k m a b (PowerSeries.C (frobXDeriv q q₀)) := by
    ext M' d
    have hprod : ∀ (CP : PowerSeries (Polynomial k))
        (hC : ∀ i, D < i → PowerSeries.coeff i CP = 0) (p : Polynomial k),
        (PowerSeries.coeff M' (CP * wildPsi k m a b (PowerSeries.C p))).coeff d =
          ∑ i ∈ Finset.range (D + 1),
            if i ≤ M' then
              (PowerSeries.coeff i CP *
                PowerSeries.coeff (M' - i) (wildPsi k m a b (PowerSeries.C p))).coeff d
            else 0 := by
      intro CP hC p
      rw [PowerSeries.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun i j => PowerSeries.coeff i CP *
            PowerSeries.coeff j (wildPsi k m a b (PowerSeries.C p))),
        Polynomial.finsetSum_coeff]
      by_cases hDM : D ≤ M'
      · symm
        trans (∑ i ∈ Finset.range (D + 1),
            (PowerSeries.coeff i CP *
              PowerSeries.coeff (M' - i) (wildPsi k m a b (PowerSeries.C p))).coeff d)
        · apply Finset.sum_congr rfl
          intro i hi; rw [Finset.mem_range] at hi; rw [if_pos (by omega)]
        · apply Finset.sum_subset (Finset.range_mono (by omega))
          intro i _ hi; rw [Finset.mem_range] at hi
          rw [hC i (by omega), zero_mul, Polynomial.coeff_zero]
      · trans (∑ i ∈ Finset.range (M' + 1),
            if i ≤ M' then
              (PowerSeries.coeff i CP *
                PowerSeries.coeff (M' - i) (wildPsi k m a b (PowerSeries.C p))).coeff d
            else 0)
        · apply Finset.sum_congr rfl
          intro i hi; rw [Finset.mem_range] at hi; rw [if_pos (by omega)]
        · apply Finset.sum_subset (Finset.range_mono (by omega))
          intro i _ hi; rw [Finset.mem_range] at hi; rw [if_neg (by omega)]
    have hfx_supp : ∀ p : Polynomial k, IsXPowSupported q (frobXDeriv q p) := by
      intro p r hr
      simp only [frobXDeriv, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
      apply Finset.sum_eq_zero
      intro n _; rw [if_neg (fun h => hr ⟨n, h.symm⟩)]
    have hdeg_a : ∀ (CP : PowerSeries (Polynomial k))
        (hCP : ∀ i ∈ Finset.range (D + 1), (PowerSeries.coeff i CP).natDegree ≤ MP)
        (p : Polynomial k) (hp : IsXPowSupported q p),
        ∀ i ∈ Finset.range (D + 1), i ≤ M' →
          (PowerSeries.coeff i CP *
            PowerSeries.coeff (M' - i) (wildPsi k m a b (PowerSeries.C p))).natDegree ≤
          M' ^ a + MP := by
      intro CP hCP p hp i hi hiM
      refine le_trans Polynomial.natDegree_mul_le ?_
      rw [add_comm]
      refine Nat.add_le_add ?_ (hCP i hi)
      rw [coeff_wildPsi_C m a b p (M' - i) p.natDegree le_rfl]
      apply Polynomial.natDegree_sum_le_of_forall_le
      intro r _
      by_cases hcz : p.coeff r = 0
      · simp [hcz]
      · have hdvd : q ∣ r := by by_contra hnd; exact hcz (hp r hnd)
        rcases hdvd with ⟨n, rfl⟩
        refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
        rw [pow_mul]
        exact le_trans (coeff_wildU_frob_pow_deg_le (k := k) m a q n (M' - i) hq (by omega))
          (Nat.pow_le_pow_left (by omega) a)
    rw [hprod BP hBP_deg (frobXDeriv q p₀), hprod AP hAP_deg (frobXDeriv q q₀)]
    by_cases hd : d ≤ M' ^ a + MP
    · let L : ℕ := max D (max (max m 2) ((M' + 1) ^ a + MP + 4))
      have hL2 : max (max m 2) ((M' + 1) ^ a + MP + 4) ≤ L := le_max_right _ _
      have hJD : D ≤ q * L + M' := by
        have : L ≤ q * L := by simpa using Nat.mul_le_mul_right L hq.1
        have : D ≤ L := le_max_left _ _
        omega
      have hspec := congrArg (fun P : Polynomial k => P.coeff (q * L ^ a + d))
        (hrec (q * L + M') hJD)
      simp only [Polynomial.finsetSum_coeff] at hspec
      rw [← Finset.sum_congr rfl (fun i hi =>
          x_window_isolation_single m a b q hm ha hq p₀ hp₀ (bP i) MP M' i L d
            (hbP_deg i hi) hL2 hd),
        ← Finset.sum_congr rfl (fun i hi =>
          x_window_isolation_single m a b q hm ha hq q₀ hq₀ (aP i) MP M' i L d
            (haP_deg i hi) hL2 hd),
        hspec]
    · rw [Finset.sum_eq_zero (fun i hi => by
          split_ifs with hiM
          · exact Polynomial.coeff_eq_zero_of_natDegree_lt
              (lt_of_le_of_lt (hdeg_a BP hbP_deg _ (hfx_supp p₀) i hi hiM) (by omega))
          · rfl),
        Finset.sum_eq_zero (fun i hi => by
          split_ifs with hiM
          · exact Polynomial.coeff_eq_zero_of_natDegree_lt
              (lt_of_le_of_lt (hdeg_a AP haP_deg _ (hfx_supp q₀) i hi hiM) (by omega))
          · rfl)]
  have hcross : BP * wildPsi k m a b (PowerSeries.C (frobXDeriv q p₀ * q₀)) =
      BP * wildPsi k m a b (PowerSeries.C (p₀ * frobXDeriv q q₀)) := by
    rw [map_mul, map_mul, wildPsi_mul, wildPsi_mul, ← mul_assoc, hderiv_eq, mul_assoc,
      mul_comm (wildPsi k m a b (PowerSeries.C (frobXDeriv q q₀)))
        (wildPsi k m a b (PowerSeries.C q₀)), ← mul_assoc, ← heq, mul_assoc]
  have hC := wildPsi_injective m a b _ _ (mul_left_cancel₀ hBP_ne hcross)
  exact PowerSeries.C_injective hC

/-! ### Frobenius `p^e`-iteration in `t` and `x` -/

private lemma frobTDeriv_mul {q : ℕ} (hq : 1 ≤ q) {f g : Chart k}
    (hf : IsTPowSupported q f) (hg : IsTPowSupported q g) :
    frobTDeriv q (f * g) = frobTDeriv q f * g + f * frobTDeriv q g := by
  apply PowerSeries.ext; intro s
  rw [map_add, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  by_cases hdvd : q ∣ s
  · rcases hdvd with ⟨M, rfl⟩
    simp only [frobTDeriv, PowerSeries.coeff_mk, if_pos (dvd_mul_right q M),
      Nat.mul_div_cancel_left M hq, PowerSeries.coeff_mul]
    have hcollapse : ∀ (N : ℕ) (F : ℕ × ℕ → Polynomial k)
        (hvan : ∀ uv ∈ antidiag (q * N), ¬ (q ∣ uv.1 ∧ q ∣ uv.2) → F uv = 0),
        ∑ uv ∈ antidiag (q * N), F uv =
          ∑ ab ∈ antidiag N, F (q * ab.1, q * ab.2) := by
      intro N F hvan
      let filt := (antidiag (q * N)).filter (fun uv => q ∣ uv.1 ∧ q ∣ uv.2)
      trans (∑ uv ∈ filt, F uv)
      · symm; exact Finset.sum_subset (Finset.filter_subset _ _)
          (fun uv huv hnf => hvan uv huv (fun hc => hnf (Finset.mem_filter.mpr ⟨huv, hc⟩)))
      · apply Finset.sum_nbij' (fun uv => (uv.1 / q, uv.2 / q)) (fun ab => (q * ab.1, q * ab.2))
        · intro uv huv
          simp only [filt, Finset.mem_filter, mem_antidiag] at huv ⊢
          rcases huv.2 with ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
          rw [ha, hb, Nat.mul_div_cancel_left a hq, Nat.mul_div_cancel_left b hq]
          exact Nat.eq_of_mul_eq_mul_left hq (by rw [mul_add, ← ha, ← hb, huv.1])
        · intro ab hab
          simp only [filt, Finset.mem_filter, mem_antidiag] at hab ⊢
          exact ⟨by rw [← mul_add, hab], dvd_mul_right _ _, dvd_mul_right _ _⟩
        · intro uv huv
          simp only [filt, Finset.mem_filter] at huv
          exact Prod.ext (Nat.mul_div_cancel' huv.2.1) (Nat.mul_div_cancel' huv.2.2)
        · intro ab _
          exact Prod.ext (Nat.mul_div_cancel_left _ hq) (Nat.mul_div_cancel_left _ hq)
        · intro uv huv
          simp only [filt, Finset.mem_filter] at huv
          rw [Nat.mul_div_cancel' huv.2.1, Nat.mul_div_cancel' huv.2.2]
    rw [show q * M + q = q * (M + 1) by ring,
      hcollapse (M + 1) _ (fun uv _ hnd => by
        by_cases h1 : q ∣ uv.1
        · rw [hg uv.2 (fun h2 => hnd ⟨h1, h2⟩), mul_zero]
        · rw [hf uv.1 h1, zero_mul]),
      hcollapse M _ (fun uv _ hnd => by
        by_cases h1 : q ∣ uv.1
        · rw [hg uv.2 (fun h2 => hnd ⟨h1, h2⟩), mul_zero]
        · simp [if_neg h1]),
      hcollapse M _ (fun uv _ hnd => by
        by_cases h1 : q ∣ uv.1
        · simp [if_neg (fun h2 => hnd ⟨h1, h2⟩)]
        · rw [hf uv.1 h1, zero_mul])]
    simp only [if_pos (dvd_mul_right q _), Nat.mul_div_cancel_left _ hq,
      show ∀ x : ℕ, q * x + q = q * (x + 1) by intro x; ring]
    -- Use ∑_{a+b=M+1} (M+1) f_a g_b = ∑_{a+b=M} (a+1) f_{a+1} g_b + ∑_{a+b=M} (b+1) f_a g_{b+1}.
    rw [Finset.smul_sum,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun a b => ((M + 1 : ℕ) : k) •
          (PowerSeries.coeff (q * a) f * PowerSeries.coeff (q * b) g)),
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun a b => (((a + 1 : ℕ) : k) • PowerSeries.coeff (q * (a + 1)) f) *
          PowerSeries.coeff (q * b) g),
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun a b => PowerSeries.coeff (q * a) f *
          (((b + 1 : ℕ) : k) • PowerSeries.coeff (q * (b + 1)) g))]
    have hsplit_L :
        ∑ a ∈ Finset.range (M + 2),
          ((M + 1 : ℕ) : k) •
            (PowerSeries.coeff (q * a) f * PowerSeries.coeff (q * (M + 1 - a)) g) =
        (∑ a ∈ Finset.range (M + 2),
          (a : k) • (PowerSeries.coeff (q * a) f * PowerSeries.coeff (q * (M + 1 - a)) g)) +
        (∑ a ∈ Finset.range (M + 2),
          ((M + 1 - a : ℕ) : k) •
            (PowerSeries.coeff (q * a) f * PowerSeries.coeff (q * (M + 1 - a)) g)) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro a ha; rw [Finset.mem_range] at ha
      rw [← add_smul]
      congr 1
      have : a + (M + 1 - a) = M + 1 := by omega
      rw [← Nat.cast_add, this]
    rw [hsplit_L]
    congr 1
    · rw [Finset.sum_range_succ']
      simp [show ∀ a, M + 1 - (a + 1) = M - a by intro a; omega]
    · rw [Finset.sum_range_succ]
      simp only [Nat.sub_self, Nat.cast_zero, zero_smul, add_zero, mul_smul_comm]
      apply Finset.sum_congr rfl
      intro a ha; rw [Finset.mem_range] at ha
      rw [show M + 1 - a = M - a + 1 by omega]
  · simp only [frobTDeriv, PowerSeries.coeff_mk, if_neg hdvd]
    symm
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro uv huv
    rw [mem_antidiag] at huv
    have hnot : ¬ (q ∣ uv.1 ∧ q ∣ uv.2) := fun hc => hdvd (huv ▸ dvd_add hc.1 hc.2)
    by_cases h1 : q ∣ uv.1
    · have h2 : ¬ q ∣ uv.2 := fun h2 => hnot ⟨h1, h2⟩
      simp [hg uv.2 h2, if_neg h2]
    · simp [hf uv.1 h1, if_neg h1]

private lemma isTPowSupported_mul {q : ℕ} {f g : Chart k}
    (hf : IsTPowSupported q f) (hg : IsTPowSupported q g) : IsTPowSupported q (f * g) := by
  intro s hs
  rw [PowerSeries.coeff_mul]
  apply Finset.sum_eq_zero
  intro uv huv
  rw [mem_antidiag] at huv
  by_cases h1 : q ∣ uv.1
  · rw [hg uv.2 (fun h2 => hs (huv ▸ dvd_add h1 h2)), mul_zero]
  · rw [hf uv.1 h1, zero_mul]

private lemma isTPowSupported_pow {q : ℕ} {g : Chart k} (hg : IsTPowSupported q g) (n : ℕ) :
    IsTPowSupported q (g ^ n) := by
  induction n with
  | zero =>
    intro s hs
    rw [pow_zero, PowerSeries.coeff_one, if_neg (fun h => hs (by rw [h]; exact dvd_zero q))]
  | succ n ih =>
    rw [pow_succ]; exact isTPowSupported_mul ih hg

private lemma frobTDeriv_pow {q : ℕ} (hq : 1 ≤ q) {g : Chart k}
    (hg : IsTPowSupported q g) (n : ℕ) :
    frobTDeriv q (g ^ n) = (n : k) • (g ^ (n - 1) * frobTDeriv q g) := by
  have hsmul_chart : ∀ (c : k) (Z : Chart k), c • Z = algebraMap k (Chart k) c * Z := by
    intro c Z; ext s
    simp [algebraMap_chart_apply, PowerSeries.coeff_C_mul, Polynomial.smul_eq_C_mul]
  induction n with
  | zero =>
    ext s
    simp only [pow_zero, Nat.cast_zero, zero_smul, map_zero, frobTDeriv, PowerSeries.coeff_mk]
    split_ifs
    · rw [PowerSeries.coeff_one, if_neg (by omega), smul_zero]
    · rfl
  | succ n ih =>
    cases n with
    | zero => simp
    | succ n' =>
      rw [pow_succ g (n' + 1), frobTDeriv_mul hq (isTPowSupported_pow hg (n' + 1)) hg, ih]
      simp only [Nat.add_sub_cancel, hsmul_chart, pow_succ g n']
      push_cast; ring

private lemma frob_step_t_support {p e : ℕ} (hp : p.Prime) [hchar : CharP k p]
    {f g : Chart k} (hf : IsTPowSupported (p ^ e) f) (hg : IsTPowSupported (p ^ e) g)
    (hprop : frobTDeriv (p ^ e) f * g = f * frobTDeriv (p ^ e) g) :
    IsTPowSupported (p ^ (e + 1)) (f * g ^ (p - 1)) ∧
    IsTPowSupported (p ^ (e + 1)) (g ^ p) := by
  have hp2 : 2 ≤ p := hp.two_le
  set q := p ^ e
  have hq : 1 ≤ q := Nat.one_le_pow e p hp.pos
  have hzero_iff : ∀ h : Chart k, IsTPowSupported q h → frobTDeriv q h = 0 →
      IsTPowSupported (p ^ (e + 1)) h := by
    intro h hh hdh s hs
    by_cases hqs : q ∣ s
    · rcases hqs with ⟨n, rfl⟩
      by_cases hn0 : n = 0
      · subst hn0; exact absurd (dvd_zero _) hs
      · have hp_ndvd : ¬ p ∣ n := by
          intro hpn; rcases hpn with ⟨t, rfl⟩
          exact hs ⟨t, by rw [pow_succ]; ring⟩
        have hc_ne : (n : k) ≠ 0 := fun hz => hp_ndvd ((CharP.cast_eq_zero_iff k p n).mp hz)
        have h1 := congrArg (PowerSeries.coeff (q * (n - 1))) hdh
        have hqeq : q * (n - 1) + q = q * n := by
          rw [← Nat.mul_succ]; congr 1; omega
        simp only [frobTDeriv, PowerSeries.coeff_mk, if_pos (dvd_mul_right q (n - 1)),
          Nat.mul_div_cancel_left _ hq, show n - 1 + 1 = n by omega,
          hqeq, map_zero] at h1
        exact (smul_eq_zero.mp h1).resolve_left hc_ne
    · exact hh s hqs
  have hsmul_chart : ∀ (c : k) (Z : Chart k), c • Z = algebraMap k (Chart k) c * Z := by
    intro c Z; ext s
    simp [algebraMap_chart_apply, PowerSeries.coeff_C_mul, Polynomial.smul_eq_C_mul]
  refine ⟨hzero_iff _ (isTPowSupported_mul hf (isTPowSupported_pow hg (p - 1))) ?_,
    hzero_iff _ (isTPowSupported_pow hg p) ?_⟩
  · rw [frobTDeriv_mul hq hf (isTPowSupported_pow hg (p - 1)), frobTDeriv_pow hq hg (p - 1),
      hsmul_chart]
    have hpm1 : ((p - 1 : ℕ) : k) = -1 := by
      have : ((p - 1 : ℕ) : k) + 1 = 0 := by
        have h1 : ((p - 1 + 1 : ℕ) : k) = 0 := by
          rw [show p - 1 + 1 = p by omega, CharP.cast_eq_zero]
        rwa [Nat.cast_add, Nat.cast_one] at h1
      exact eq_neg_of_add_eq_zero_left this
    have hgpow : g ^ (p - 1) = g * g ^ (p - 1 - 1) := by
      conv_lhs => rw [show p - 1 = (p - 1 - 1) + 1 by omega, pow_succ']
    rw [hpm1, map_neg, map_one, hgpow]
    calc frobTDeriv q f * (g * g ^ (p - 1 - 1)) +
          f * (-1 * (g ^ (p - 1 - 1) * frobTDeriv q g))
        = (frobTDeriv q f * g - f * frobTDeriv q g) * g ^ (p - 1 - 1) := by ring
      _ = 0 := by rw [hprop, sub_self, zero_mul]
  · rw [frobTDeriv_pow hq hg p, CharP.cast_eq_zero, zero_smul]

private lemma frobXDeriv_coeff {q : ℕ} (hq : 1 ≤ q) (p : Polynomial k) (r : ℕ) :
    (frobXDeriv q p).coeff r =
      if q ∣ r then ((r / q + 1 : ℕ) : k) * p.coeff (r + q) else 0 := by
  simp only [frobXDeriv, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
  by_cases hdvd : q ∣ r
  · rcases hdvd with ⟨n, rfl⟩
    rw [if_pos (dvd_mul_right q n), Nat.mul_div_cancel_left n hq]
    by_cases hn : n < p.natDegree + 1
    · rw [Finset.sum_eq_single n]
      · simp [show q * (n + 1) = q * n + q by ring]
      · intro n' _ hne; rw [if_neg (fun h => hne (Nat.eq_of_mul_eq_mul_left hq h))]
      · intro hm; exact absurd (Finset.mem_range.mpr hn) hm
    · rw [Finset.sum_eq_zero,
        Polynomial.coeff_eq_zero_of_natDegree_lt (by
          have : n ≤ q * n := by simpa using Nat.mul_le_mul_right n hq
          omega), mul_zero]
      intro n' hn'; rw [Finset.mem_range] at hn'
      rw [if_neg (fun h => by have := Nat.eq_of_mul_eq_mul_left hq h; omega)]
  · rw [if_neg hdvd]
    apply Finset.sum_eq_zero
    intro n _; rw [if_neg (fun h => hdvd ⟨n, h.symm⟩)]

private noncomputable def polyToTChart (k : Type*) [Field k] : Polynomial k →+* Chart k :=
  Polynomial.eval₂RingHom (PowerSeries.C.comp Polynomial.C) PowerSeries.X

private lemma coeff_polyToTChart (p : Polynomial k) (n : ℕ) :
    PowerSeries.coeff n (polyToTChart k p) = Polynomial.C (p.coeff n) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [map_add, hp, hq]
  | monomial m c =>
    simp only [polyToTChart, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial,
      RingHom.comp_apply, PowerSeries.coeff_C_mul_X_pow, Polynomial.coeff_monomial]
    by_cases h : n = m
    · rw [if_pos h, if_pos h.symm]
    · rw [if_neg h, if_neg (Ne.symm h), map_zero]

private lemma polyToTChart_frobXDeriv {q : ℕ} (hq : 1 ≤ q) (p : Polynomial k) :
    polyToTChart k (frobXDeriv q p) = frobTDeriv q (polyToTChart k p) := by
  ext r j
  rw [coeff_polyToTChart, frobXDeriv_coeff hq, frobTDeriv, PowerSeries.coeff_mk]
  split_ifs with hdvd
  · rw [coeff_polyToTChart, Polynomial.coeff_smul, Polynomial.coeff_C, Polynomial.coeff_C,
      smul_eq_mul]
    split_ifs <;> ring
  · simp

private lemma frob_step_x_support {p e : ℕ} (hp : p.Prime) [CharP k p]
    {p₀ q₀ : Polynomial k} (hp₀ : IsXPowSupported (p ^ e) p₀) (hq₀ : IsXPowSupported (p ^ e) q₀)
    (hprop : frobXDeriv (p ^ e) p₀ * q₀ = p₀ * frobXDeriv (p ^ e) q₀) :
    IsXPowSupported (p ^ (e + 1)) (p₀ * q₀ ^ (p - 1)) ∧
    IsXPowSupported (p ^ (e + 1)) (q₀ ^ p) := by
  have hq : 1 ≤ p ^ e := Nat.one_le_pow e p hp.pos
  have hfT : IsTPowSupported (p ^ e) (polyToTChart k p₀) := by
    intro s hs; rw [coeff_polyToTChart, hp₀ s hs, map_zero]
  have hgT : IsTPowSupported (p ^ e) (polyToTChart k q₀) := by
    intro s hs; rw [coeff_polyToTChart, hq₀ s hs, map_zero]
  have hpropT : frobTDeriv (p ^ e) (polyToTChart k p₀) * polyToTChart k q₀ =
      polyToTChart k p₀ * frobTDeriv (p ^ e) (polyToTChart k q₀) := by
    rw [← polyToTChart_frobXDeriv hq, ← polyToTChart_frobXDeriv hq, ← map_mul, ← map_mul, hprop]
  rcases frob_step_t_support hp hfT hgT hpropT with ⟨h1, h2⟩
  refine ⟨?_, ?_⟩
  · intro r hr
    have := h1 r hr
    rw [← map_pow, ← map_mul, coeff_polyToTChart] at this
    simpa using congrArg (fun P : Polynomial k => P.coeff 0) this
  · intro r hr
    have := h2 r hr
    rw [← map_pow, coeff_polyToTChart] at this
    simpa using congrArg (fun P : Polynomial k => P.coeff 0) this

private lemma wildTransition_compatible_iff_constant (m a b : ℕ)
    (hm : 1 ≤ m) (ha : 2 ≤ a) (hab : a < b) :
    let φ := wildTransition k m a b hm (by omega) (by omega)
    ∀ f g : Chart k, g ≠ 0 → (Compatible k φ f g ↔ IsConstant k f g) := by
  have hb : 2 ≤ b := by omega
  intro φ f g hg
  constructor
  · intro hcompat
    by_cases hf0 : f = 0
    · exact ⟨0, by simp [hf0]⟩
    -- Step 1: obtain the all-J polynomial recurrence BP * Ψ(f) = AP * Ψ(g).
    -- Cancel common t-powers and ensure constantCoeff g₁ ≠ 0 (swapping if needed).
    have hconst_of_g0 : ∀ f₁ g₁ : Chart k, g₁ ≠ 0 → PowerSeries.constantCoeff g₁ ≠ 0 →
        Compatible k φ f₁ g₁ → IsConstant k f₁ g₁ := by
      intro f₁ g₁ hg₁ hg₁0 hc₁
      rcases wild_full_poly_recurrence m a b hm ha hb f₁ g₁ hg₁ hc₁ with
        ⟨AP, BP, D, hBP_ne, hAP_deg, hBP_deg, hbase⟩
      let f₀ : Polynomial k := PowerSeries.constantCoeff f₁
      let g₀ : Polynomial k := PowerSeries.constantCoeff g₁
      -- Step 1a: show f₁ * C g₀ = C f₀ * g₁ by Hasse t-derivative + Frobenius iteration.
      have ht_const : f₁ * PowerSeries.C g₀ = PowerSeries.C f₀ * g₁ := by
        rcases CharP.exists k with ⟨p, hchar⟩
        rcases CharP.char_is_prime_or_zero k p with hp | rfl
        · -- Positive characteristic p: iterate (F, G) ↦ (F G^{p-1}, G^p).
          have hiter : ∀ e : ℕ,
              IsTPowSupported (p ^ e) (f₁ * g₁ ^ (p ^ e - 1)) ∧
              IsTPowSupported (p ^ e) (g₁ ^ (p ^ e)) := by
            intro e
            induction e with
            | zero =>
              simp only [pow_zero, Nat.sub_self, mul_one, pow_one]
              exact ⟨fun _ h => absurd (one_dvd _) h, fun _ h => absurd (one_dvd _) h⟩
            | succ e ih =>
              let Fe := f₁ * g₁ ^ (p ^ e - 1)
              let Ge := g₁ ^ (p ^ e)
              have hq_pos : 1 ≤ p ^ e := Nat.one_le_pow e p hp.pos
              have heq_e : BP * wildPsi k m a b Fe = AP * wildPsi k m a b Ge := by
                have hGe : Ge = g₁ * g₁ ^ (p ^ e - 1) := by
                  simp only [Ge]
                  conv_lhs => rw [show p ^ e = 1 + (p ^ e - 1) by omega, pow_add, pow_one]
                simp only [Fe, hGe, wildPsi_mul, ← mul_assoc, hbase]
              have hq_frob : IsFrobExp k (p ^ e) := ⟨hq_pos, Or.inr ⟨p, e, hp, hchar, rfl⟩⟩
              have hprop := t_deriv_prop_of_BP_eq m a b D (p ^ e) hm ha hab hq_frob
                AP BP hBP_ne hAP_deg hBP_deg Fe Ge ih.1 ih.2 heq_e
              rcases frob_step_t_support hp ih.1 ih.2 hprop with ⟨hs1, hs2⟩
              have hF_next : Fe * Ge ^ (p - 1) = f₁ * g₁ ^ (p ^ (e + 1) - 1) := by
                simp only [Fe, Ge, mul_assoc, ← pow_mul, ← pow_add]
                congr 2
                have hp1 : 1 ≤ p := hp.one_lt.le
                rw [Nat.mul_sub_left_distrib, mul_one, ← pow_succ]
                have hp2 : p ^ e ≤ p ^ (e + 1) := Nat.pow_le_pow_right hp.pos (by omega)
                omega
              have hG_next : Ge ^ p = g₁ ^ (p ^ (e + 1)) := by
                simp only [Ge, ← pow_mul, pow_succ]
              rw [hF_next] at hs1
              rw [hG_next] at hs2
              exact ⟨hs1, hs2⟩
          by_contra hdiff
          rcases firstTIndex_spec (sub_ne_zero.mpr hdiff) with ⟨n₀, hn₀, hn₀_lt⟩
          have hn₀_pos : 1 ≤ n₀ := by
            by_contra h0
            have h0' : n₀ = 0 := by omega
            subst h0'
            apply hn₀
            simp [PowerSeries.coeff_zero_eq_constantCoeff, f₀, g₀, mul_comm]
          -- Take e = n₀ so n₀ < p^{n₀}, hence ¬ p^{n₀} ∣ n₀.
          have hlt_pe : n₀ < p ^ n₀ := Nat.lt_pow_self hp.one_lt
          have hndvd : ¬ p ^ n₀ ∣ n₀ := fun hd' =>
            not_lt_of_ge (Nat.le_of_dvd (by omega) hd') hlt_pe
          rcases hiter n₀ with ⟨hF_sup, hG_sup⟩
          let q := p ^ n₀
          have hq_pos : 1 ≤ q := Nat.one_le_pow n₀ p hp.pos
          let Δ : Chart k := g₁ ^ (q - 1) * (f₁ * PowerSeries.C g₀ - PowerSeries.C f₀ * g₁)
          have hΔ_eq : Δ = (f₁ * g₁ ^ (q - 1)) * PowerSeries.C g₀ -
              PowerSeries.C f₀ * g₁ ^ q := by
            have hgq : g₁ ^ q = g₁ ^ (q - 1) * g₁ := by
              conv_lhs => rw [show q = (q - 1) + 1 by omega, pow_add, pow_one]
            simp only [Δ, hgq]; ring
          have hΔ_zero : PowerSeries.coeff n₀ Δ = 0 := by
            rw [hΔ_eq, map_sub, mul_comm _ (PowerSeries.C g₀), PowerSeries.coeff_C_mul,
              PowerSeries.coeff_C_mul, hF_sup n₀ hndvd, hG_sup n₀ hndvd, mul_zero, mul_zero,
              sub_self]
          have hgq0 : PowerSeries.coeff 0 (g₁ ^ (q - 1)) ≠ 0 := by
            rw [PowerSeries.coeff_zero_eq_constantCoeff, map_pow]
            exact pow_ne_zero _ hg₁0
          have hΔ_ne := (exists_first_coeff_mul hgq0 (fun _ h => absurd h (Nat.not_lt_zero _))
            hn₀ hn₀_lt).2.1
          rw [zero_add] at hΔ_ne
          exact hΔ_ne hΔ_zero
        · -- Characteristic 0: single step q = 1 gives frobTDeriv 1 f₁ * g₁ = f₁ * frobTDeriv 1 g₁.
          have : CharZero k := CharP.charP_to_charZero k
          have hprop := t_deriv_prop_of_BP_eq m a b D 1 hm ha hab ⟨le_rfl, Or.inl rfl⟩
            AP BP hBP_ne hAP_deg hBP_deg f₁ g₁
            (fun _ h => absurd (one_dvd _) h) (fun _ h => absurd (one_dvd _) h) hbase
          by_contra hdiff
          rcases firstTIndex_spec (sub_ne_zero.mpr hdiff) with ⟨n₀, hn₀, hn₀_lt⟩
          have hn₀_pos : 1 ≤ n₀ := by
            by_contra h0
            have h0' : n₀ = 0 := by omega
            subst h0'; apply hn₀
            simp [PowerSeries.coeff_zero_eq_constantCoeff, f₀, g₀, mul_comm]
          -- Applying frobTDeriv 1 to g₁ * (f₁ C g₀ - C f₀ g₁): simpler, compute coeff (n₀ - 1)
          -- of frobTDeriv 1 (f₁ * C g₀ - C f₀ * g₁) * g₁ = ... * frobTDeriv 1 g₁.
          let E : Chart k := f₁ * PowerSeries.C g₀ - PowerSeries.C f₀ * g₁
          have hEd : frobTDeriv 1 E * g₁ = E * frobTDeriv 1 g₁ := by
            have h1s : ∀ Z : Chart k, IsTPowSupported 1 Z := fun _ _ h => absurd (one_dvd _) h
            have hC0 : ∀ P : Polynomial k, frobTDeriv 1 (PowerSeries.C P) = 0 := by
              intro P; ext s; simp [frobTDeriv]
            have hsub_d : ∀ X Y : Chart k, frobTDeriv 1 (X - Y) =
                frobTDeriv 1 X - frobTDeriv 1 Y := by
              intro X Y; ext s; simp [frobTDeriv, smul_sub]
            simp only [E, hsub_d, frobTDeriv_mul le_rfl (h1s _) (h1s _), hC0,
              mul_zero, zero_mul, add_zero, zero_add]
            calc (frobTDeriv 1 f₁ * PowerSeries.C g₀ - PowerSeries.C f₀ * frobTDeriv 1 g₁) * g₁
                = (frobTDeriv 1 f₁ * g₁) * PowerSeries.C g₀ -
                    PowerSeries.C f₀ * g₁ * frobTDeriv 1 g₁ := by ring
              _ = (f₁ * PowerSeries.C g₀ - PowerSeries.C f₀ * g₁) * frobTDeriv 1 g₁ := by
                  rw [hprop]; ring
          have hlhs := congrArg (PowerSeries.coeff (n₀ - 1)) hEd
          have hR0 : PowerSeries.coeff (n₀ - 1) (E * frobTDeriv 1 g₁) = 0 := by
            rw [PowerSeries.coeff_mul]
            apply Finset.sum_eq_zero
            intro uv huv; rw [mem_antidiag] at huv
            rw [hn₀_lt uv.1 (by omega), zero_mul]
          have hL_eq : PowerSeries.coeff (n₀ - 1) (frobTDeriv 1 E * g₁) =
              ((n₀ : k) • PowerSeries.coeff n₀ E) * g₀ := by
            rw [PowerSeries.coeff_mul, Finset.sum_eq_single (n₀ - 1, 0)]
            · rw [frobTDeriv, PowerSeries.coeff_mk, if_pos (one_dvd _), Nat.div_one,
                show n₀ - 1 + 1 = n₀ by omega, PowerSeries.coeff_zero_eq_constantCoeff]
            · intro uv huv hne
              rw [mem_antidiag] at huv
              have hlt : uv.1 + 1 < n₀ := by
                by_contra hge; exact hne (Prod.ext (by omega) (by omega))
              rw [frobTDeriv, PowerSeries.coeff_mk, if_pos (one_dvd _), Nat.div_one,
                hn₀_lt (uv.1 + 1) hlt, smul_zero, zero_mul]
            · intro hmem; exact (hmem (mem_antidiag.mpr (by omega))).elim
          rw [hL_eq, hR0] at hlhs
          have hsm0 : (n₀ : k) • PowerSeries.coeff n₀ E = 0 :=
            (mul_eq_zero.mp hlhs).resolve_right hg₁0
          have hn₀_cast : (n₀ : k) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          exact hn₀ ((smul_eq_zero.mp hsm0).resolve_left hn₀_cast)
      -- Step 1b: reduce the recurrence to (f₀, g₀) ∈ k[x]^2 with g₀ ≠ 0.
      have hpsi_zero : wildPsi k m a b 0 = 0 := by
        apply PowerSeries.ext; intro j; simp [wildPsi]
      have hbase0 : BP * wildPsi k m a b (PowerSeries.C f₀) =
          AP * wildPsi k m a b (PowerSeries.C g₀) := by
        have hψg_ne : wildPsi k m a b g₁ ≠ 0 := fun hz =>
          hg₁ (wildPsi_injective m a b g₁ 0 (hz.trans hpsi_zero.symm))
        apply mul_right_cancel₀ hψg_ne
        calc BP * wildPsi k m a b (PowerSeries.C f₀) * wildPsi k m a b g₁
            = BP * wildPsi k m a b (PowerSeries.C f₀ * g₁) := by rw [wildPsi_mul, mul_assoc]
          _ = BP * wildPsi k m a b (f₁ * PowerSeries.C g₀) := by rw [← ht_const]
          _ = (BP * wildPsi k m a b f₁) * wildPsi k m a b (PowerSeries.C g₀) := by
              rw [wildPsi_mul, mul_assoc]
          _ = AP * wildPsi k m a b (PowerSeries.C g₀) * wildPsi k m a b g₁ := by
              rw [hbase]; ring
      -- Step 1c: cancel common X-powers from (f₀, g₀) and ensure q₀(0) ≠ 0, then iterate in x.
      have hx_const_of_q0 : ∀ (P Q : PowerSeries (Polynomial k)),
          P ≠ 0 →
          (∀ i, D < i → PowerSeries.coeff i P = 0) →
          (∀ i, D < i → PowerSeries.coeff i Q = 0) →
          ∀ p₀ q₀ : Polynomial k, q₀.coeff 0 ≠ 0 →
          P * wildPsi k m a b (PowerSeries.C p₀) =
            Q * wildPsi k m a b (PowerSeries.C q₀) →
          ∃ c : k, p₀ = Polynomial.C c * q₀ := by
        intro P Q hP_ne hP_deg hQ_deg p₀ q₀ hq₀0 hrec0
        refine ⟨p₀.coeff 0 * (q₀.coeff 0)⁻¹, ?_⟩
        suffices heq0 : p₀ * Polynomial.C (q₀.coeff 0) = Polynomial.C (p₀.coeff 0) * q₀ by
          calc p₀ = p₀ * Polynomial.C (q₀.coeff 0) * Polynomial.C (q₀.coeff 0)⁻¹ := by
                  rw [mul_assoc, ← map_mul, mul_inv_cancel₀ hq₀0, map_one, mul_one]
            _ = Polynomial.C (p₀.coeff 0 * (q₀.coeff 0)⁻¹) * q₀ := by
                  rw [heq0, map_mul]; ring
        rcases CharP.exists k with ⟨p, hchar⟩
        rcases CharP.char_is_prime_or_zero k p with hp | rfl
        · have hiter : ∀ e : ℕ,
              IsXPowSupported (p ^ e) (p₀ * q₀ ^ (p ^ e - 1)) ∧
              IsXPowSupported (p ^ e) (q₀ ^ (p ^ e)) := by
            intro e
            induction e with
            | zero =>
              simp only [pow_zero, Nat.sub_self, mul_one, pow_one]
              exact ⟨fun _ h => absurd (one_dvd _) h, fun _ h => absurd (one_dvd _) h⟩
            | succ e ih =>
              let Pe := p₀ * q₀ ^ (p ^ e - 1)
              let Qe := q₀ ^ (p ^ e)
              have hq_pos : 1 ≤ p ^ e := Nat.one_le_pow e p hp.pos
              have heq_e : P * wildPsi k m a b (PowerSeries.C Pe) =
                  Q * wildPsi k m a b (PowerSeries.C Qe) := by
                have hQe : Qe = q₀ * q₀ ^ (p ^ e - 1) := by
                  simp only [Qe]
                  conv_lhs => rw [show p ^ e = 1 + (p ^ e - 1) by omega, pow_add, pow_one]
                simp only [Pe, hQe, map_mul, wildPsi_mul, ← mul_assoc, hrec0]
              have hq_frob : IsFrobExp k (p ^ e) := ⟨hq_pos, Or.inr ⟨p, e, hp, hchar, rfl⟩⟩
              have hprop := x_deriv_prop_of_BP_eq m a b D (p ^ e) hm ha hq_frob
                Q P hP_ne hQ_deg hP_deg Pe Qe ih.1 ih.2 heq_e
              rcases frob_step_x_support hp ih.1 ih.2 hprop with ⟨hs1, hs2⟩
              have hP_next : Pe * Qe ^ (p - 1) = p₀ * q₀ ^ (p ^ (e + 1) - 1) := by
                simp only [Pe, Qe, mul_assoc, ← pow_mul, ← pow_add]
                congr 2
                rw [Nat.mul_sub_left_distrib, mul_one, ← pow_succ]
                have : p ^ e ≤ p ^ (e + 1) := Nat.pow_le_pow_right hp.pos (by omega)
                omega
              have hQ_next : Qe ^ p = q₀ ^ (p ^ (e + 1)) := by
                simp only [Qe, ← pow_mul, pow_succ]
              rw [hP_next] at hs1
              rw [hQ_next] at hs2
              exact ⟨hs1, hs2⟩
          by_contra hdiff
          rcases firstXIndex_spec (sub_ne_zero.mpr hdiff) with ⟨r₀, hr₀, hr₀_lt⟩
          have hr₀_pos : 1 ≤ r₀ := by
            rcases Nat.eq_zero_or_pos r₀ with h0 | hpos
            · exfalso; apply hr₀
              rw [h0, Polynomial.coeff_sub, Polynomial.coeff_mul_C, Polynomial.coeff_C_mul,
                mul_comm, sub_self]
            · exact hpos
          have hndvd : ¬ p ^ r₀ ∣ r₀ := fun hd' =>
            not_lt_of_ge (Nat.le_of_dvd (by omega) hd') (Nat.lt_pow_self hp.one_lt)
          rcases hiter r₀ with ⟨hP_sup, hQ_sup⟩
          let q := p ^ r₀
          have hq_pos : 1 ≤ q := Nat.one_le_pow r₀ p hp.pos
          let Δp : Polynomial k :=
            q₀ ^ (q - 1) * (p₀ * Polynomial.C (q₀.coeff 0) - Polynomial.C (p₀.coeff 0) * q₀)
          have hΔ_eq : Δp = (p₀ * q₀ ^ (q - 1)) * Polynomial.C (q₀.coeff 0) -
              Polynomial.C (p₀.coeff 0) * q₀ ^ q := by
            have hqq : q₀ ^ q = q₀ ^ (q - 1) * q₀ := by
              conv_lhs => rw [show q = (q - 1) + 1 by omega, pow_add, pow_one]
            simp only [Δp, hqq]; ring
          have hΔ0 : Δp.coeff r₀ = 0 := by
            rw [hΔ_eq, Polynomial.coeff_sub, mul_comm _ (Polynomial.C (q₀.coeff 0)),
              Polynomial.coeff_C_mul, Polynomial.coeff_C_mul, hP_sup r₀ hndvd,
              hQ_sup r₀ hndvd, mul_zero, mul_zero, sub_self]
          have hΔ_val : Δp.coeff r₀ =
              (q₀.coeff 0) ^ (q - 1) *
                (p₀ * Polynomial.C (q₀.coeff 0) - Polynomial.C (p₀.coeff 0) * q₀).coeff r₀ := by
            simp only [Δp]
            rw [Polynomial.coeff_mul, Finset.sum_eq_single (0, r₀)]
            · congr 1
              clear hΔ_eq hΔ0
              induction q - 1 with
              | zero => simp
              | succ t iht => rw [pow_succ, Polynomial.mul_coeff_zero, iht, pow_succ]
            · intro uv huv hne; rw [mem_antidiag] at huv
              have hlt2 : uv.2 < r₀ := by
                by_contra hge; exact hne (Prod.ext (by omega) (by omega))
              rw [hr₀_lt uv.2 hlt2, mul_zero]
            · intro hm'; exact (hm' (mem_antidiag.mpr (zero_add r₀))).elim
          rw [hΔ_val] at hΔ0
          exact mul_ne_zero (pow_ne_zero _ hq₀0) hr₀ hΔ0
        · have : CharZero k := CharP.charP_to_charZero k
          have hprop := x_deriv_prop_of_BP_eq m a b D 1 hm ha ⟨le_rfl, Or.inl rfl⟩
            Q P hP_ne hQ_deg hP_deg p₀ q₀
            (fun _ h => absurd (one_dvd _) h) (fun _ h => absurd (one_dvd _) h) hrec0
          have hpropT : frobTDeriv 1 (polyToTChart k p₀) * polyToTChart k q₀ =
              polyToTChart k p₀ * frobTDeriv 1 (polyToTChart k q₀) := by
            rw [← polyToTChart_frobXDeriv le_rfl, ← polyToTChart_frobXDeriv le_rfl,
              ← map_mul, ← map_mul, hprop]
          by_contra hdiff
          rcases firstXIndex_spec (sub_ne_zero.mpr hdiff) with ⟨r₀, hr₀, hr₀_lt⟩
          have hr₀_pos : 1 ≤ r₀ := by
            rcases Nat.eq_zero_or_pos r₀ with h0 | hpos
            · exfalso; apply hr₀
              rw [h0, Polynomial.coeff_sub, Polynomial.coeff_mul_C, Polynomial.coeff_C_mul,
                mul_comm, sub_self]
            · exact hpos
          let Ep : Polynomial k := p₀ * Polynomial.C (q₀.coeff 0) - Polynomial.C (p₀.coeff 0) * q₀
          have hEd : frobXDeriv 1 Ep * q₀ = Ep * frobXDeriv 1 q₀ := by
            have hlin : frobXDeriv 1 Ep =
                frobXDeriv 1 p₀ * Polynomial.C (q₀.coeff 0) -
                  Polynomial.C (p₀.coeff 0) * frobXDeriv 1 q₀ := by
              ext r
              simp only [Ep, frobXDeriv_coeff le_rfl, if_pos (one_dvd r), Nat.div_one,
                Polynomial.coeff_sub, mul_comm _ (Polynomial.C (q₀.coeff 0)),
                Polynomial.coeff_C_mul]
              ring
            rw [hlin]
            calc (frobXDeriv 1 p₀ * Polynomial.C (q₀.coeff 0) -
                  Polynomial.C (p₀.coeff 0) * frobXDeriv 1 q₀) * q₀
                = (frobXDeriv 1 p₀ * q₀) * Polynomial.C (q₀.coeff 0) -
                    Polynomial.C (p₀.coeff 0) * q₀ * frobXDeriv 1 q₀ := by ring
              _ = Ep * frobXDeriv 1 q₀ := by rw [hprop]; simp only [Ep]; ring
          have hc := congrArg (fun P : Polynomial k => P.coeff (r₀ - 1)) hEd
          have hR0 : (Ep * frobXDeriv 1 q₀).coeff (r₀ - 1) = 0 := by
            rw [Polynomial.coeff_mul]
            apply Finset.sum_eq_zero
            intro uv huv; rw [mem_antidiag] at huv
            rw [hr₀_lt uv.1 (by omega), zero_mul]
          have hL_val : (frobXDeriv 1 Ep * q₀).coeff (r₀ - 1) =
              (r₀ : k) * Ep.coeff r₀ * q₀.coeff 0 := by
            rw [Polynomial.coeff_mul, Finset.sum_eq_single (r₀ - 1, 0)]
            · simp [frobXDeriv_coeff le_rfl, show r₀ - 1 + 1 = r₀ by omega]
            · intro uv huv hne; rw [mem_antidiag] at huv
              have hlt1 : uv.1 + 1 < r₀ := by
                by_contra hge; exact hne (Prod.ext (by omega) (by omega))
              rw [frobXDeriv_coeff le_rfl, if_pos (one_dvd _), Nat.div_one,
                hr₀_lt (uv.1 + 1) hlt1, mul_zero, zero_mul]
            · intro hm'; exact (hm' (mem_antidiag.mpr (by omega))).elim
          rw [hL_val, hR0] at hc
          exact mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) hr₀) hq₀0 hc
      -- Factor common X-power from (f₀, g₀) and swap if ord_x(f₀) < ord_x(g₀).
      have hf₀g₀_const : ∃ c : k, f₀ = Polynomial.C c * g₀ := by
        by_cases hf₀z : f₀ = 0
        · exact ⟨0, by simp [hf₀z]⟩
        · rcases firstXIndex_spec hf₀z with ⟨vf, hvf, hvf0⟩
          rcases firstXIndex_spec hg₁0 with ⟨vg, hvg, hvg0⟩
          let v := min vf vg
          let shiftX (P : Polynomial k) : Polynomial k :=
            ∑ r ∈ Finset.range (P.natDegree + 1), Polynomial.monomial r (P.coeff (r + v))
          have hshift_eq : ∀ P : Polynomial k, (∀ r < v, P.coeff r = 0) →
              P = Polynomial.X ^ v * shiftX P ∧ ∀ r, (shiftX P).coeff r = P.coeff (r + v) := by
            intro P hP
            have hc : ∀ r, (shiftX P).coeff r = P.coeff (r + v) := by
              intro r
              simp only [shiftX, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
              by_cases hr : r < P.natDegree + 1
              · rw [Finset.sum_eq_single r]
                · simp
                · intro r' _ hne; exact if_neg hne
                · intro hm'; exact absurd (Finset.mem_range.mpr hr) hm'
              · rw [Finset.sum_eq_zero (fun r' hr' =>
                    if_neg (by rw [Finset.mem_range] at hr'; omega)),
                  Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
            refine ⟨?_, hc⟩
            ext r
            rw [Polynomial.coeff_X_pow_mul']
            split_ifs with hle
            · rw [hc, Nat.sub_add_cancel hle]
            · exact hP r (by omega)
          let p₁ := shiftX f₀
          let q₁ := shiftX g₀
          have hp₁ := hshift_eq f₀ (fun r hr => hvf0 r (by omega))
          have hq₁ := hshift_eq g₀ (fun r hr => hvg0 r (by omega))
          have hrec1 : BP * wildPsi k m a b (PowerSeries.C p₁) =
              AP * wildPsi k m a b (PowerSeries.C q₁) := by
            have hXne : wildPsi k m a b (PowerSeries.C (Polynomial.X ^ v)) ≠ 0 :=
              fun hz => (pow_ne_zero v Polynomial.X_ne_zero)
                (PowerSeries.C_injective (by
                  simpa only [map_zero] using
                    wildPsi_injective m a b _ 0 (hz.trans hpsi_zero.symm)))
            apply mul_right_cancel₀ hXne
            rw [mul_assoc, ← wildPsi_mul, ← map_mul, mul_comm p₁, ← hp₁.1, hbase0,
              hq₁.1, map_mul, wildPsi_mul,
              mul_comm (wildPsi k m a b (PowerSeries.C (Polynomial.X ^ v))),
              mul_assoc]
          by_cases hle : vg ≤ vf
          · have hq₁0 : q₁.coeff 0 ≠ 0 := by
              rw [hq₁.2, zero_add, show v = vg from min_eq_right hle]; exact hvg
            rcases hx_const_of_q0 BP AP hBP_ne hBP_deg hAP_deg p₁ q₁ hq₁0 hrec1 with ⟨c, hc⟩
            exact ⟨c, by rw [hp₁.1, hq₁.1]; change _ * p₁ = _ * (_ * q₁); rw [hc]; ring⟩
          · have hp₁0 : p₁.coeff 0 ≠ 0 := by
              rw [hp₁.2, zero_add, show v = vf from min_eq_left (by omega)]; exact hvf
            have hAP_ne : AP ≠ 0 := by
              intro hz
              rw [hz, zero_mul] at hrec1
              have hp₁_ne : p₁ ≠ 0 := fun hpz => hp₁0 (by simp [hpz])
              have hψp : wildPsi k m a b (PowerSeries.C p₁) ≠ 0 := fun hpz =>
                hp₁_ne (PowerSeries.C_injective (by
                  simpa only [map_zero] using
                    wildPsi_injective m a b _ 0 (hpz.trans hpsi_zero.symm)))
              exact mul_ne_zero hBP_ne hψp hrec1
            rcases hx_const_of_q0 AP BP hAP_ne hAP_deg hBP_deg q₁ p₁ hp₁0 hrec1.symm with ⟨c, hc⟩
            have hc_ne : c ≠ 0 := by
              intro hcz
              rw [hcz, map_zero, zero_mul] at hc
              exact hg₁0 (by
                have h : g₀ = Polynomial.X ^ v * q₁ := hq₁.1
                change g₀ = 0; rw [h, hc, mul_zero])
            refine ⟨c⁻¹, ?_⟩
            rw [hp₁.1, hq₁.1]
            change Polynomial.X ^ v * p₁ = Polynomial.C c⁻¹ * (Polynomial.X ^ v * q₁)
            rw [hc]
            calc Polynomial.X ^ v * p₁
                = Polynomial.C (c⁻¹ * c) * (Polynomial.X ^ v * p₁) := by
                    rw [inv_mul_cancel₀ hc_ne, map_one, one_mul]
              _ = Polynomial.C c⁻¹ * (Polynomial.X ^ v * (Polynomial.C c * p₁)) := by
                    rw [map_mul]; ring
      rcases hf₀g₀_const with ⟨c, hc⟩
      refine ⟨c, ?_⟩
      have hCg₀_ne : (PowerSeries.C g₀ : Chart k) ≠ 0 :=
        fun hz => hg₁0 (PowerSeries.C_injective (by simpa using hz))
      apply mul_right_cancel₀ hCg₀_ne
      rw [ht_const, hc, map_mul, algebraMap_chart_apply]; ring
    -- Cancel common t-powers from (f, g) and swap if ord_t(f) < ord_t(g).
    rcases firstTIndex_spec hf0 with ⟨rf, hrf, hrf0⟩
    rcases firstTIndex_spec hg with ⟨rg, hrg, hrg0⟩
    let r := min rf rg
    let f₁ : Chart k := PowerSeries.mk fun n => PowerSeries.coeff (n + r) f
    let g₁ : Chart k := PowerSeries.mk fun n => PowerSeries.coeff (n + r) g
    have hf_eq : f = PowerSeries.X ^ r * f₁ := by
      apply PowerSeries.ext; intro n; rw [PowerSeries.coeff_X_pow_mul']
      split_ifs with hle
      · simp [f₁, Nat.sub_add_cancel hle]
      · exact hrf0 n (by omega)
    have hg_eq : g = PowerSeries.X ^ r * g₁ := by
      apply PowerSeries.ext; intro n; rw [PowerSeries.coeff_X_pow_mul']
      split_ifs with hle
      · simp [g₁, Nat.sub_add_cancel hle]
      · exact hrg0 n (by omega)
    have hf₁_ne : f₁ ≠ 0 := fun hz => hf0 (by rw [hf_eq, hz, mul_zero])
    have hg₁_ne : g₁ ≠ 0 := fun hz => hg (by rw [hg_eq, hz, mul_zero])
    have hc₁ : Compatible k φ f₁ g₁ := by
      rcases hcompat with ⟨f', g', hg', hfg⟩
      refine ⟨f', g', hg', ?_⟩
      have hXr_ne : φ (toOverlap k (PowerSeries.X ^ r)) ≠ 0 := fun hz =>
        pow_ne_zero r (PowerSeries.X_ne_zero (R := Polynomial k))
          (toOverlap_injective (φ.injective (by simpa using hz)))
      apply mul_left_cancel₀ hXr_ne
      rw [hf_eq, hg_eq] at hfg
      simp only [map_mul] at hfg
      calc φ (toOverlap k (PowerSeries.X ^ r)) * (φ (toOverlap k f₁) * toOverlap k g')
          = φ (toOverlap k (PowerSeries.X ^ r)) * φ (toOverlap k f₁) * toOverlap k g' := by ring
        _ = toOverlap k f' * (φ (toOverlap k (PowerSeries.X ^ r)) * φ (toOverlap k g₁)) := hfg
        _ = φ (toOverlap k (PowerSeries.X ^ r)) * (toOverlap k f' * φ (toOverlap k g₁)) := by ring
    by_cases hle : rg ≤ rf
    · have hg₁0 : PowerSeries.constantCoeff g₁ ≠ 0 := by
        simp [g₁, show r = rg from min_eq_right hle, hrg]
      rcases hconst_of_g0 f₁ g₁ hg₁_ne hg₁0 hc₁ with ⟨c, hc⟩
      exact ⟨c, by rw [hf_eq, hg_eq, hc]; ring⟩
    · have hf₁0 : PowerSeries.constantCoeff f₁ ≠ 0 := by
        simp [f₁,
          show r = rf from min_eq_left (by omega), hrf]
      have hc₁_swap : Compatible k φ g₁ f₁ := by
        rcases hc₁ with ⟨f', g', hg', hfg⟩
        have hf'_ne : f' ≠ 0 := by
          intro hz
          rw [hz, map_zero, zero_mul] at hfg
          have hφf₁ : φ (toOverlap k f₁) ≠ 0 := fun h0 =>
            hf₁_ne (toOverlap_injective (φ.injective (by simpa using h0)))
          have hg'o : toOverlap k g' ≠ 0 := fun h0 => hg' (toOverlap_injective (by simpa using h0))
          exact mul_ne_zero hφf₁ hg'o hfg
        exact ⟨g', f', hf'_ne, by linear_combination -hfg⟩
      rcases hconst_of_g0 g₁ f₁ hf₁_ne hf₁0 hc₁_swap with ⟨c, hc⟩
      have hc_ne : c ≠ 0 := fun hz => hg₁_ne (by rw [hc, hz, map_zero, zero_mul])
      refine ⟨c⁻¹, ?_⟩
      rw [hf_eq, hg_eq, hc]
      calc PowerSeries.X ^ r * f₁
          = (algebraMap k (Chart k) c⁻¹ * algebraMap k (Chart k) c) *
              (PowerSeries.X ^ r * f₁) := by
              rw [← map_mul, inv_mul_cancel₀ hc_ne, map_one, one_mul]
        _ = algebraMap k (Chart k) c⁻¹ *
              (PowerSeries.X ^ r * (algebraMap k (Chart k) c * f₁)) := by ring
  · rintro ⟨c, rfl⟩
    refine ⟨algebraMap k (Chart k) c, 1, one_ne_zero, ?_⟩
    simp [map_mul, toOverlap_algebraMap, AlgEquiv.commutes]

/-- **Multi-parameter wild formal thickenings theorem (resolving Questions 2 and 3).**
For every field `k` of arbitrary characteristic, every integer threshold `m ≥ 1`, and all integer
exponents `2 ≤ a < b`, there exists a `k`-algebra automorphism `φ` of `k[x, x^{-1}][[t]]` sending
`x` to `x^{-1} + ∑_{j ≥ m} t^{j^a} x^{-j}` and `t` to `t x^{-1} + ∑_{j ≥ max m 2} t^{j^b} x^{-j}`;
it glues the reduced projective line with normal bundle `O(1)`, and its field of formal-rational
functions consists solely of the constants `k`. -/
theorem wild_family_constant (k : Type*) [Field k] (m a b : ℕ)
    (hm : 1 ≤ m) (ha : 2 ≤ a) (hab : a < b) :
    ∃ φ : Overlap k ≃ₐ[k] Overlap k,
      φ (coordinateX k) = wildX k m a ∧
      φ PowerSeries.X = wildT k m b ∧
      GluesLine k φ ∧
      ∀ f g : Chart k, g ≠ 0 → (Compatible k φ f g ↔ IsConstant k f g) := by
  rcases wildTransition_spec (k := k) m a b hm (by omega) (by omega) with
    ⟨hφx, hφt, _, hglue⟩
  exact ⟨wildTransition k m a b hm (by omega) (by omega), hφx, hφt, hglue,
    wildTransition_compatible_iff_constant m a b hm ha hab⟩

end WildConstant

/-! ## Section 5: Complete resolution of all three questions -/

/-- **Complete affirmative resolution of all three questions over every field `k`.**
1. The standard transition `φ₁(x) = x^{-1}`, `φ₁(t) = t x^{-1}` has formal-rational function field
   `k(x, t)`.
2. The explicit lacunary transition `φ₂(x) = x^{-1} + ∑_{j ≥ 1} t^{j^2} x^{-j}`,
   `φ₂(t) = ∑_{j ≥ 1} t^{j^3} x^{-j}` has formal-rational function field `k`.
3. There exists an explicit `k`-algebra automorphism `φ₃` of `k[x, x^{-1}][[t]]` gluing the reduced
   projective line with normal bundle `O(1)` whose formal-rational function field is `k`. -/
theorem mathoverflow_511466 (k : Type*) [Field k] :
    (∃ φ : Overlap k ≃ₐ[k] Overlap k,
      φ (coordinateX k) = inverseX k ∧
      φ PowerSeries.X = PowerSeries.X * inverseX k ∧
      ∀ (f g : Chart k), g ≠ 0 → (Compatible k φ f g ↔ IsRational k f g)) ∧
    (∃ φ : Overlap k ≃ₐ[k] Overlap k,
      φ (coordinateX k) = inverseX k + sparseSeries k 2 ∧
      φ PowerSeries.X = sparseSeries k 3 ∧
      ∀ (f g : Chart k), g ≠ 0 → (Compatible k φ f g ↔ IsConstant k f g)) ∧
    (∃ φ : Overlap k ≃ₐ[k] Overlap k, GluesLine k φ ∧
      ∀ (f g : Chart k), g ≠ 0 → (Compatible k φ f g ↔ IsConstant k f g)) := by
  rcases standard_thickening_rational k 1 le_rfl with ⟨φ₁, h1x, h1t, _, _, h1r⟩
  rcases wild_family_constant k 1 2 3 le_rfl le_rfl (by omega) with ⟨φ₂, h2x, h2t, h2gl, h2c⟩
  rw [wildX, tailSparseSeries_one_eq_sparseSeries] at h2x
  rw [wildT_one_eq_sparseSeries 3 (by omega)] at h2t
  exact ⟨⟨φ₁, h1x, by simpa [inverseX] using h1t, h1r⟩, ⟨φ₂, h2x, h2t, h2c⟩, ⟨φ₂, h2gl, h2c⟩⟩

end Mathoverflow511466

theorem OMA.solution : type_of% @OMA.S_mo_511466.main := by
  exact fun k _ => Mathoverflow511466.mathoverflow_511466 k
