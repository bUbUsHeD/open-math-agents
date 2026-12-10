import OMAStatements.S_mo_428478

open Set Matroid OMA.S_mo_428478

theorem OMA.solution : type_of% @OMA.S_mo_428478.main := by
  intro V _ C hC M hM
  have ground : M✶.E = univ := by simpa using hM
  have spanning_compl (s : Set V) : M✶.Spanning sᶜ ↔ M.Indep s := by
    rw [M✶.spanning_iff_compl_coindep (by simp [hM]), ground,
      ← compl_eq_univ_sdiff, compl_compl, dual_coindep_iff]
  -- Complementing the index turns the duality condition into a description of the faces.
  have duality :
      (∀ s, s ∈ AlexanderDual C ↔ M.Indep s) ↔ (∀ s, s ∈ C ↔ ¬ M✶.Spanning s) := by
    conv_rhs => rw [(@compl_surjective (Set V) _).forall]
    refine forall_congr' fun s => ?_
    change (¬ sᶜ ∈ C ↔ M.Indep s) ↔ _
    rw [← spanning_compl]
    exact not_iff_comm.trans Iff.comm
  rw [duality]
  simp only [Facet, Hyperplane, ground, subset_univ, true_and]
  -- In each finite family, extend the given set to a maximal member.
  refine ⟨fun h s => by simp only [h], fun h s => ⟨?_, ?_⟩⟩
  · intro hs hsp
    obtain ⟨t, hst, ht⟩ := Finite.exists_le_maximal hs
    exact ((h t).mp ht).1 (hsp.superset hst (by simp [hM]))
  · intro hs
    obtain ⟨t, hst, ht⟩ := Finite.exists_le_maximal (p := fun t => ¬ M✶.Spanning t) hs
    exact hC ((h t).mpr ht).1 hst
