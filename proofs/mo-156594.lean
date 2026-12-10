import OMAStatements.S_mo_156594

open OMA.S_mo_156594

theorem OMA.solution : type_of% @OMA.S_mo_156594.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro u p₀ p₁ p₂ y₀ y₁ hu hp
    linear_combination y₀ ^ 5 * hp + y₁ ^ 5 * hu
  · intro u p₀ p₁ p₂ hp a b hab
    have h0 : p₀ * a.1 = p₀ * b.1 := by
      simpa using congrFun hab (0 : Fin 5)
    have h1 : p₁ * a.1 = p₁ * b.1 := by
      simpa using congrFun hab (1 : Fin 5)
    have h2 : p₂ * a.1 = p₂ * b.1 := by
      simpa using congrFun hab (2 : Fin 5)
    have h4 : a.2 = b.2 := by
      simpa using congrFun hab (4 : Fin 5)
    apply Prod.ext _ h4
    by_cases h₀ : p₀ = 0
    · by_cases h₁ : p₁ = 0
      · have h₂ : p₂ ≠ 0 := by
          intro hh
          exact hp (by simp [h₀, h₁, hh])
        exact mul_left_cancel₀ h₂ h2
      · exact mul_left_cancel₀ h₁ h1
    · exact mul_left_cancel₀ h₀ h0
  · apply Set.Infinite.of_image (Prod.fst : ℂ × ℂ → ℂ)
    have eq : (Prod.fst : ℂ × ℂ → ℂ) '' {p : ℂ × ℂ | 1 + p.1 ^ 5 + p.2 ^ 5 = 0} = Set.univ := by
      apply Set.eq_univ_of_forall
      intro t
      obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (-(1 + t ^ 5)) (n := 5) (by decide)
      refine ⟨(t,c), ?_, rfl⟩
      change 1 + t ^ 5 + c ^ 5 = 0
      rw [hc]
      ring
    rw [eq]
    exact Set.infinite_univ
