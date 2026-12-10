import OMAStatements.S_arxiv_2402_10657

open MeasureTheory Set OMA.S_arxiv_2402_10657

theorem OMA.solution : type_of% @OMA.S_arxiv_2402_10657.main := by
  intro ρ hρ hInt hMass M σM
  have hM : 0 < M := hMass
  have hσM : 0 < σM := by
    change 0 < 3 / (32 * Real.pi * M ^ 2)
    positivity
  have hIntegrand : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ t ^ 2 * ρ t := by
    intro t ht
    exact mul_nonneg (sq_nonneg t) (hρ t ht.le)
  have massBounds (r : ℝ) (hr : 0 < r) :
      0 ≤ 2 * enclosedMass ρ r / r ∧ 2 * enclosedMass ρ r / r ≤ 2 * M / r := by
    constructor
    · have hNonneg : 0 ≤ ∫ t in 0..r, t ^ 2 * ρ t :=
        intervalIntegral.integral_nonneg hr.le fun t ht =>
          mul_nonneg (sq_nonneg t) (hρ t ht.1)
      unfold enclosedMass
      positivity
    · have hNonneg : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] (fun t => t ^ 2 * ρ t) :=
        (ae_restrict_mem measurableSet_Ioi).mono hIntegrand
      have hSubset : Ioc (0 : ℝ) r ⊆ Ioi 0 := fun _ ht => ht.1
      have hBound := setIntegral_mono_set hInt hNonneg hSubset.eventuallyLE
      rw [← intervalIntegral.integral_of_le hr.le] at hBound
      change 2 * enclosedMass ρ r / r ≤ 2 * totalMass ρ / r
      unfold enclosedMass totalMass
      gcongr
  have capBound (σ : ℝ) (hCap : ∀ t : ℝ, 0 ≤ t → ρ t ≤ σ) (r : ℝ) (hr : 0 < r) :
      2 * enclosedMass ρ r / r ≤ (σ / σM) * (r / (2 * M)) ^ 2 := by
    have hRadial : IntervalIntegrable (fun t => t ^ 2 * ρ t) volume 0 r :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hr.le).2
        (hInt.mono_set fun _ ht => ht.1)
    have hPolynomial : IntervalIntegrable (fun t : ℝ => t ^ 2 * σ) volume 0 r :=
      ((continuous_id.pow 2).mul continuous_const).intervalIntegrable 0 r
    have hIntegral : (∫ t in 0..r, t ^ 2 * ρ t) ≤ r ^ 3 / 3 * σ := by
      calc
        (∫ t in 0..r, t ^ 2 * ρ t) ≤ ∫ t in 0..r, t ^ 2 * σ :=
          intervalIntegral.integral_mono_on hr.le hRadial hPolynomial fun t ht =>
            mul_le_mul_of_nonneg_left (hCap t ht.1) (sq_nonneg t)
        _ = r ^ 3 / 3 * σ := by
          rw [intervalIntegral.integral_mul_const, integral_pow]
          norm_num
    calc
      2 * enclosedMass ρ r / r ≤ 2 * (4 * Real.pi * (r ^ 3 / 3 * σ)) / r := by
        unfold enclosedMass
        gcongr
      _ = (σ / σM) * (r / (2 * M)) ^ 2 := by
        change _ = (σ / (3 / (32 * Real.pi * M ^ 2))) * (r / (2 * M)) ^ 2
        field_simp [hr.ne', hM.ne', Real.pi_ne_zero]
        ring
  have bound (σ : ℝ) (hCap : ∀ t : ℝ, 0 ≤ t → ρ t ≤ σ) (r : ℝ) (hr : 0 < r) :
      2 * enclosedMass ρ r / r ≤ (σ / σM) ^ ((1 : ℝ) / 3) := by
    have hσ : 0 ≤ σ := (hρ 0 le_rfl).trans (hCap 0 le_rfl)
    have hRatio : 0 ≤ σ / σM := div_nonneg hσ hσM.le
    obtain ⟨hNonneg, hTotal⟩ := massBounds r hr
    have hDensity := capBound σ hCap r hr
    have hCube : (2 * enclosedMass ρ r / r) ^ 3 ≤ σ / σM := by
      calc
        (2 * enclosedMass ρ r / r) ^ 3 =
            (2 * enclosedMass ρ r / r) ^ 2 * (2 * enclosedMass ρ r / r) := by ring
        _ ≤ (2 * M / r) ^ 2 * ((σ / σM) * (r / (2 * M)) ^ 2) :=
          mul_le_mul (pow_le_pow_left₀ hNonneg hTotal 2) hDensity hNonneg (sq_nonneg _)
        _ = σ / σM := by
          field_simp [hr.ne', hM.ne', hσM.ne']
    have hRoot : ((σ / σM) ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) = σ / σM := by
      rw [← Real.rpow_mul_natCast hRatio]
      norm_num
    exact (pow_le_pow_iff_left₀ hNonneg (Real.rpow_nonneg hRatio _) (by decide : 3 ≠ 0)).mp
      (hRoot.symm ▸ hCube)
  refine ⟨fun σ hCap _ r hr => bound σ hCap r hr, ?_, ?_⟩
  · intro σ hCap hStrict r hr
    have hσ : 0 ≤ σ := (hρ 0 le_rfl).trans (hCap 0 le_rfl)
    have hRatio : σ / σM < 1 := (div_lt_one hσM).2 hStrict
    refine ⟨bound σ hCap r hr, ?_⟩
    simpa only [Real.one_rpow] using
      Real.rpow_lt_rpow (div_nonneg hσ hσM.le) hRatio (by norm_num : 0 < (1 : ℝ) / 3)
  · intro hCap r hr hEq
    have hTotal := (massBounds r hr).2
    rw [hEq] at hTotal
    have hUpper : r ≤ 2 * M := by simpa only [one_mul] using (le_div_iff₀ hr).mp hTotal
    have hDensity := capBound σM hCap r hr
    rw [hEq, div_self hσM.ne', one_mul] at hDensity
    have hScaled : 0 ≤ r / (2 * M) := by positivity
    have hLower : (1 : ℝ) ≤ r / (2 * M) :=
      (sq_le_sq₀ zero_le_one hScaled).mp (by simpa only [one_pow] using hDensity)
    exact le_antisymm hUpper (by
      simpa only [one_mul] using (le_div_iff₀ (by positivity : 0 < 2 * M)).mp hLower)
