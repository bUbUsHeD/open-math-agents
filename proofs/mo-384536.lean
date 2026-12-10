import OMAStatements.S_mo_384536
import Mathlib

namespace OMA.W253KM
open MeasureTheory Set OMA.S_mo_384536
open scoped ENNReal

theorem aux.{u, v} :
    ∀ (X : Type u) (Y : Type v) [MetricSpace X] [LocallyCompactSpace X] [MetricSpace Y]
      [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
      (μ : Measure X) [IsProbabilityMeasure μ] (f g : X → Y),
      Measurable f → Measurable g →
      (let D (x : X) := edist (f x) (g x)
       let P := sInf {δ : ℝ≥0∞ | 0 < δ ∧ ∀ K, Good μ f g δ K → ∀ x ∈ K, D x ≤ δ}
       let M := sInf {δ : ℝ≥0∞ | 0 < δ ∧ ∃ K, Good μ f g δ K ∧ ∀ x ∈ K, D x ≤ δ}
       let F := sInf {δ : ℝ≥0∞ | 0 < δ ∧ μ {x | δ < D x} < δ}
       ((∀ δ > 0, ∃ K, Good μ f g δ K) → P = (⨆ x, D x) ∧ M = F) ∧
       (∀ δ > 0, (¬ ∃ K, Good μ f g δ K) → P = 0 ∧ δ ≤ M)) := by
  intro X Y _ _ _ _ _ _ _ μ _ f g _ _
  intro D P M F
  refine ⟨fun hK => ⟨?_, ?_⟩, fun δ hδ hno => ⟨?_, ?_⟩⟩
  · apply le_antisymm
    · apply ENNReal.le_of_forall_pos_le_add
      intro ε hε _
      apply sInf_le
      refine ⟨?_, fun K _ x _ => ?_⟩
      · exact lt_of_lt_of_le (by exact_mod_cast hε) le_add_self
      · exact le_trans (le_iSup (fun x => D x) x) le_self_add
    · apply le_sInf
      rintro δ ⟨hδ, hS⟩
      apply iSup_le
      intro x0
      obtain ⟨K, hKc, hfK, hgK, hμ⟩ := hK δ hδ
      apply hS (K ∪ {x0}) _ x0 (Or.inr rfl)
      refine ⟨hKc.union isCompact_singleton, ?_, ?_, ?_⟩
      · exact hfK.union_of_isClosed (continuousOn_singleton _ _) hKc.isClosed isClosed_singleton
      · exact hgK.union_of_isClosed (continuousOn_singleton _ _) hKc.isClosed isClosed_singleton
      · exact lt_of_le_of_lt (measure_mono (compl_subset_compl.mpr subset_union_left)) hμ
  · show sInf _ = sInf _
    congr 1
    ext δ
    constructor
    · rintro ⟨hδ, K, ⟨hKc, hfK, hgK, hμ⟩, hD⟩
      refine ⟨hδ, lt_of_le_of_lt (measure_mono ?_) hμ⟩
      intro x hx hxK
      exact absurd (hD x hxK) (not_le.mpr hx)
    · rintro ⟨hδ, ha⟩
      obtain ⟨η, hη, hlt⟩ := ENNReal.lt_iff_exists_add_pos_lt.mp ha
      obtain ⟨K, hKc, hfK, hgK, hμ⟩ := hK (η : ℝ≥0∞) (by exact_mod_cast hη)
      have hDK : ContinuousOn D K := continuous_edist.comp_continuousOn (hfK.prodMk hgK)
      have hcl : IsClosed (K ∩ D ⁻¹' Iic δ) :=
        hDK.preimage_isClosed_of_isClosed hKc.isClosed isClosed_Iic
      refine ⟨hδ, K ∩ D ⁻¹' Iic δ, ⟨hKc.of_isClosed_subset hcl inter_subset_left,
        hfK.mono inter_subset_left, hgK.mono inter_subset_left, ?_⟩, fun x hx => hx.2⟩
      have hsub : (K ∩ D ⁻¹' Iic δ)ᶜ ⊆ Kᶜ ∪ {x | δ < D x} := by
        intro x hx
        by_cases hxK : x ∈ K
        · right
          show δ < D x
          by_contra h
          exact hx ⟨hxK, not_lt.mp h⟩
        · left; exact hxK
      calc μ (K ∩ D ⁻¹' Iic δ)ᶜ ≤ μ (Kᶜ ∪ {x | δ < D x}) := measure_mono hsub
        _ ≤ μ Kᶜ + μ {x | δ < D x} := measure_union_le _ _
        _ ≤ (η : ℝ≥0∞) + μ {x | δ < D x} := add_le_add hμ.le le_rfl
        _ = μ {x | δ < D x} + η := add_comm _ _
        _ < δ := hlt
  · apply le_antisymm _ (by simp)
    apply ENNReal.le_of_forall_pos_le_add
    intro ε hε _
    rw [zero_add]
    apply sInf_le_of_le (b := min (ε : ℝ≥0∞) δ) _ (min_le_left _ _)
    refine ⟨lt_min (by exact_mod_cast hε) hδ, fun K hK => ?_⟩
    exact absurd ⟨K, hK.1, hK.2.1, hK.2.2.1, lt_of_lt_of_le hK.2.2.2 (min_le_right _ _)⟩ hno
  · apply le_sInf
    rintro δ' ⟨_, K, hK, _⟩
    by_contra h
    exact hno ⟨K, hK.1, hK.2.1, hK.2.2.1, lt_trans hK.2.2.2 (not_le.mp h)⟩

end OMA.W253KM

theorem OMA.solution : type_of% @OMA.S_mo_384536.main := OMA.W253KM.aux
