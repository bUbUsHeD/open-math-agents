import OMAStatements.S_mo_265354
import Mathlib.Topology.Instances.CantorSet
import Mathlib.Topology.Separation.Profinite
import Mathlib.Topology.UnitInterval

open Set Topology OMA.S_mo_265354

private theorem coveringDimension_eq_zero_of_cover
    {Y : Type*} [TopologicalSpace Y] (h : HasCoveringDimensionLE Y 0) :
    coveringDimension Y = 0 := by
  apply le_antisymm _ zero_le
  unfold coveringDimension
  exact (iInf_le _ 0).trans (by simpa using (iInf_le (fun _ : HasCoveringDimensionLE Y 0 =>
    (0 : ℕ∞)) h))

private theorem one_le_coveringDimension
    {Y : Type*} [TopologicalSpace Y] (h : ¬ HasCoveringDimensionLE Y 0) :
    1 ≤ coveringDimension Y := by
  unfold coveringDimension
  refine le_iInf (fun n => le_iInf fun hn => ?_)
  cases n with
  | zero => exact (h hn).elim
  | succ n => exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)

private theorem hasCoveringDimensionLE_zero_of_compact
    (Y : Type*) [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    [TotallyDisconnectedSpace Y] : HasCoveringDimensionLE Y 0 := by
  classical
  intro U _ hOpen hCover
  have existsClopen (x : Y) : ∃ D : Set Y, IsClopen D ∧ x ∈ D ∧ ∃ A ∈ U, D ⊆ A := by
    have hx : x ∈ ⋃₀ U := hCover.symm ▸ mem_univ x
    obtain ⟨A, hAU, hxA⟩ := mem_sUnion.mp hx
    obtain ⟨D, hD, hxD, hDA⟩ := compact_exists_isClopen_in_isOpen (hOpen A hAU) hxA
    exact ⟨D, hD, hxD, A, hAU, hDA⟩
  choose D hD hxD hDU using existsClopen
  obtain ⟨I, hI⟩ := isCompact_univ.elim_finite_subcover D (fun i => (hD i).isOpen)
    (fun x _ => mem_iUnion.mpr ⟨x, hxD x⟩)
  obtain ⟨C, hC, -, hCD, hDC, hDisj⟩ :=
    exists_clopen_partition_of_clopen_cover
      (Z := fun _ : (I : Set Y) => (∅ : Set Y)) (D := fun i => D i.val)
      (fun _ => isClosed_empty) (fun i => hD i.val) (fun _ => empty_subset _)
      (by intro i _ j _ _; simp)
  refine ⟨range C, finite_range C, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨i, rfl⟩
    exact (hC i).isOpen
  · apply eq_univ_of_forall
    intro x
    have hx := hI (mem_univ x)
    simp only [mem_iUnion] at hx
    obtain ⟨i, hi, hxi⟩ := hx
    obtain ⟨j, hj⟩ := mem_iUnion.mp (hDC (mem_iUnion.mpr ⟨⟨i, hi⟩, hxi⟩))
    exact mem_sUnion.mpr ⟨C j, mem_range_self j, hj⟩
  · rintro _ ⟨i, rfl⟩
    obtain ⟨A, hAU, hDA⟩ := hDU i.val
    exact ⟨A, hAU, (hCD i).trans hDA⟩
  · intro x
    simp only [zero_add, Nat.cast_one, encard_le_one_iff]
    rintro _ _ ⟨⟨i, rfl⟩, hi⟩ ⟨⟨j, rfl⟩, hj⟩
    by_cases hij : i = j
    · exact congrArg C hij
    · exact (Set.disjoint_left.mp (hDisj (mem_univ i) (mem_univ j) hij) hi hj).elim

private theorem not_hasCoveringDimensionLE_zero_of_preconnected
    (Y : Type*) [TopologicalSpace Y] [T1Space Y] [PreconnectedSpace Y] [Nontrivial Y] :
    ¬ HasCoveringDimensionLE Y 0 := by
  classical
  intro h
  obtain ⟨p, q, hpq⟩ := exists_pair_ne Y
  let U : Set (Set Y) := {({p} : Set Y)ᶜ, ({q} : Set Y)ᶜ}
  obtain ⟨V, -, hVOpen, hVCover, hRefine, hMult⟩ :=
    h U (by simp [U]) (by simp [U, isOpen_compl_iff])
      (by
        apply eq_univ_of_forall
        intro x
        by_cases hx : x = p
        · subst x
          exact mem_sUnion.mpr ⟨({q} : Set Y)ᶜ, by simp [U], by simpa using hpq⟩
        · exact mem_sUnion.mpr ⟨({p} : Set Y)ᶜ, by simp [U], by simpa using hx⟩)
  have hp : p ∈ ⋃₀ V := hVCover.symm ▸ mem_univ p
  obtain ⟨B, hBV, hpB⟩ := mem_sUnion.mp hp
  have uniqueMember {y : Y} {A : Set Y} (hAV : A ∈ V) (hyA : y ∈ A) (hyB : y ∈ B) :
      A = B := by
    have hy := hMult y
    simp only [zero_add, Nat.cast_one, encard_le_one_iff] at hy
    exact hy A B ⟨hAV, hyA⟩ ⟨hBV, hyB⟩
  have hCompl : Bᶜ = ⋃₀ (V \ {B}) := by
    ext y
    constructor
    · intro hy
      obtain ⟨A, hAV, hyA⟩ := mem_sUnion.mp (hVCover.symm ▸ mem_univ y)
      exact mem_sUnion.mpr ⟨A, ⟨hAV, fun hAB => hy ((mem_singleton_iff.mp hAB) ▸ hyA)⟩, hyA⟩
    · rintro ⟨A, ⟨hAV, hAB⟩, hyA⟩ hyB
      exact hAB (mem_singleton_iff.mpr (uniqueMember hAV hyA hyB))
  have hBClopen : IsClopen B :=
    ⟨isOpen_compl_iff.mp (hCompl ▸ isOpen_sUnion fun A hA => hVOpen A hA.1), hVOpen B hBV⟩
  have hBUniv : B = univ := hBClopen.eq_univ ⟨p, hpB⟩
  obtain ⟨A, hAU, hBA⟩ := hRefine B hBV
  simp only [U, mem_insert_iff, mem_singleton_iff] at hAU
  rw [hBUniv] at hBA
  rcases hAU with rfl | rfl
  · exact (hBA (mem_univ p)) (mem_singleton p)
  · exact (hBA (mem_univ q)) (mem_singleton q)

private noncomputable def binaryValue (s : ℕ → Bool) : unitInterval :=
  ⟨Real.ofDigits (fun i => cond (s i) (1 : Fin 2) 0),
    Real.ofDigits_nonneg _, Real.ofDigits_le_one _⟩

private theorem continuous_binaryValue : Continuous binaryValue := by
  apply (Real.continuous_ofDigits.comp _).subtype_mk
  have hDigit : Continuous (fun b : Bool => cond b (1 : Fin 2) 0) :=
    continuous_of_discreteTopology
  exact continuous_pi fun i => hDigit.comp (continuous_apply i)

private theorem binaryValue_surjective : Function.Surjective binaryValue := by
  intro x
  obtain ⟨d, -, hd⟩ := Real.ofDigits_SurjOn (b := 2) (by decide) x.property
  refine ⟨fun i => decide (d i = 1), Subtype.ext ?_⟩
  have hDigits : (fun i => cond (decide (d i = 1)) (1 : Fin 2) 0) = d := by
    funext i
    generalize d i = b
    fin_cases b <;> decide
  exact (congrArg Real.ofDigits hDigits).trans hd

private def retainFirst : Fin 1 ↪ Fin 2 := Fin.castLEEmb (by decide)

private noncomputable def cantorGraph (x : cantorSet) : Fin 2 → ULift unitInterval :=
  ![ULift.up (binaryValue (cantorSetHomeomorphNatToBool x)),
    ULift.up ⟨x.val, cantorSet_subset_unitInterval x.property⟩]

private theorem continuous_cantorGraph : Continuous cantorGraph := by
  apply continuous_pi
  intro i
  fin_cases i
  · exact continuous_uliftUp.comp (continuous_binaryValue.comp
      cantorSetHomeomorphNatToBool.continuous)
  · exact continuous_uliftUp.comp (continuous_subtype_val.subtype_mk _)

private theorem cantorGraph_injective : Function.Injective cantorGraph := by
  intro x y h
  exact Subtype.ext (congrArg (fun f => (f 1).down.val) h)

private theorem projection_cantorGraph_surjective :
    Function.Surjective (coordinateProjection retainFirst ∘ cantorGraph) := by
  intro y
  obtain ⟨s, hs⟩ := binaryValue_surjective (y 0).down
  refine ⟨cantorSetHomeomorphNatToBool.symm s, ?_⟩
  funext i
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  change ULift.up (binaryValue
    (cantorSetHomeomorphNatToBool (cantorSetHomeomorphNatToBool.symm s))) = y 0
  rw [Homeomorph.apply_symm_apply, hs]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_265354.main) := by
  intro h
  -- The second coordinate embeds the Cantor set. The first is the binary value map.
  let : CompactSpace cantorSet := isCompact_iff_compactSpace.mp isCompact_cantorSet
  let S := range cantorGraph
  have hCompact : IsCompact S := isCompact_range continuous_cantorGraph
  let : CompactSpace S := isCompact_iff_compactSpace.mp hCompact
  let graphHomeomorph : cantorSet ≃ₜ S := Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofInjective cantorGraph cantorGraph_injective)
    (continuous_cantorGraph.subtype_mk _)
  let : TotallyDisconnectedSpace cantorSet :=
    cantorSetHomeomorphNatToBool.symm.totallyDisconnectedSpace
  let : TotallyDisconnectedSpace S :=
    graphHomeomorph.totallyDisconnectedSpace
  have hZero : coveringDimension S = 0 :=
    coveringDimension_eq_zero_of_cover (hasCoveringDimensionLE_zero_of_compact S)
  have hImage : coordinateProjection retainFirst '' S = univ := by
    rw [show S = range cantorGraph from rfl, ← range_comp]
    exact projection_cantorGraph_surjective.range_eq
  -- Each fiber is a closed subset of the compact, totally disconnected graph.
  have hFibers (a : (coordinateProjection retainFirst '' S : Set _)) :
      coveringDimension {x ∈ S | coordinateProjection retainFirst x = a.val} = 0 := by
    let F := {x ∈ S | coordinateProjection retainFirst x = a.val}
    have hClosed : IsClosed {x | coordinateProjection retainFirst x = a.val} :=
      isClosed_eq (continuous_pi fun i => continuous_apply (retainFirst i)) continuous_const
    let : CompactSpace F := isCompact_iff_compactSpace.mp (hCompact.inter_right hClosed)
    have hDisconnected := totallyDisconnectedSpace_subtype_iff.mp ‹TotallyDisconnectedSpace S›
    let : TotallyDisconnectedSpace F := totallyDisconnectedSpace_subtype_iff.mpr
      (fun t ht => hDisconnected t (ht.trans fun _ hx => hx.1))
    exact coveringDimension_eq_zero_of_cover (hasCoveringDimensionLE_zero_of_compact F)
  have hPos : 1 ≤ coveringDimension (coordinateProjection retainFirst '' S) := by
    rw [hImage]
    let : ConnectedSpace (ULift unitInterval) :=
      ULift.up_surjective.connectedSpace continuous_uliftUp
    let : Nontrivial (univ : Set (Fin 1 → ULift unitInterval)) :=
      Set.nontrivial_univ.coe_sort
    let : PreconnectedSpace (univ : Set (Fin 1 → ULift unitInterval)) :=
      isPreconnected_iff_preconnectedSpace.mp isPreconnected_univ
    exact one_le_coveringDimension (not_hasCoveringDimensionLE_zero_of_preconnected _)
  have hNonempty : S.Nonempty := ⟨_, mem_range_self ⟨0, zero_mem_cantorSet⟩⟩
  obtain ⟨x, hx⟩ := hNonempty
  let : Nonempty (coordinateProjection retainFirst '' S : Set _) :=
    ⟨⟨_, mem_image_of_mem _ hx⟩⟩
  have hFormula := h (ULift unitInterval) 2 1 retainFirst S ⟨x, hx⟩
  simp only [hZero, hFibers, iInf_const, add_zero] at hFormula
  rw [← hFormula] at hPos
  exact (not_le_of_gt (by decide : (0 : ℕ∞) < 1)) hPos
