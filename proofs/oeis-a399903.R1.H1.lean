-- Credit: @longvvy
import OMAReductions.R_oeis_a399903_R1

open OMA.S_oeis_a399903

namespace OMA.Proof_oeis_a399903_R1_H1

private lemma sum_ge_triangular :
    ∀ (S : Finset ℕ), (∀ x ∈ S, 0 < x) → S.card * (S.card + 1) / 2 ≤ S.sum id := by
  intro S
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | h n ih =>
    intro hpos
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · simp
    · have hne : S.Nonempty := Finset.card_pos.mp (hn ▸ hn_pos)
      let m := S.max' hne
      have hm_mem : m ∈ S := Finset.max'_mem S hne
      have hsub : S ⊆ Finset.Icc 1 m := by
        intro x hx
        exact Finset.mem_Icc.mpr ⟨hpos x hx, Finset.le_max' S x hx⟩
      have hcard_le : n ≤ m := by
        have := Finset.card_le_card hsub
        simpa [hn] using this
      let S' := S.erase m
      have hcard' : S'.card = n - 1 := by
        rw [Finset.card_erase_of_mem hm_mem, hn]
      have hpos' : ∀ x ∈ S', 0 < x := fun x hx => hpos x (Finset.mem_of_mem_erase hx)
      have hih : (n - 1) * n / 2 ≤ S'.sum id := by
        have := ih (n - 1) (by omega) S' hcard' hpos'
        simpa [Nat.sub_add_cancel hn_pos] using this
      have hsum : S.sum id = S'.sum id + m := by
        rw [← Finset.add_sum_erase S id hm_mem, id, Nat.add_comm]
      have htri : n * (n + 1) / 2 = (n - 1) * n / 2 + n := by
        rcases n with _ | k
        · omega
        · have h1 : (k + 1) * (k + 1 + 1) = k * (k + 1) + 2 * (k + 1) := by ring
          rw [h1, Nat.add_mul_div_left _ _ (by decide), Nat.add_sub_cancel]
      rw [hsum, htri]
      omega

private lemma sumPrefix_ge_triangular {row : ℕ → ℕ}
    (hpos : ∀ j, 0 < row j) (hinj : Function.Injective row) (c : ℕ) :
    c * (c + 1) / 2 ≤ (Finset.range c).sum row := by
  have himg : ((Finset.range c).image row).sum id = (Finset.range c).sum row := by
    rw [Finset.sum_image (fun a _ b _ hab => hinj hab)]
    rfl
  have hcard : ((Finset.range c).image row).card = c := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
  have hSpos : ∀ x ∈ (Finset.range c).image row, 0 < x := by
    rintro x hx
    rw [Finset.mem_image] at hx
    rcases hx with ⟨j, _, rfl⟩
    exact hpos j
  rw [← himg]
  calc
    c * (c + 1) / 2 = ((Finset.range c).image row).card * (((Finset.range c).image row).card + 1) / 2 := by
      rw [hcard]
    _ ≤ ((Finset.range c).image row).sum id := sum_ge_triangular _ hSpos

private def FreshList (L : List ℕ) (x : ℕ) : Prop :=
  0 < x ∧ x ∉ L

private lemma mem_le_foldr_max (L : List ℕ) (y : ℕ) (hy : y ∈ L) : y ≤ L.foldr max 0 := by
  induction L with
  | nil => simp at hy
  | cons a t ih =>
    simp only [List.foldr_cons, List.mem_cons] at hy ⊢
    rcases hy with rfl | hy
    · exact le_max_left _ _
    · exact (ih hy).trans (le_max_right _ _)

private lemma freshList_nonempty (L : List ℕ) : ∃ x, FreshList L x := by
  refine ⟨(L.foldr max 0) + 1, by omega, ?_⟩
  intro hmem
  have := mem_le_foldr_max L _ hmem
  omega

private lemma sum_range_getD (L : List ℕ) :
    (Finset.range L.length).sum (fun j => L.getD j 0) = L.sum := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.length_cons, List.sum_cons]
    rw [Finset.sum_range_succ']
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    rw [ih, Nat.add_comm]

def StepProp (r : ℕ) (prev : ℕ → ℕ → ℕ) (row cut : ℕ → ℕ) : Prop :=
  ∀ b : ℕ, let c := cut b
    ∃ k, IsLeast {x | Fresh row c x} k ∧
      ((∀ i < r, ∀ c' : ℕ, 0 < c' → (Finset.range c').sum (prev i) ≠ (Finset.range c).sum row + k) →
        row c = k ∧ cut (b + 1) = c + 1) ∧
      ((¬ ∀ i < r, ∀ c' : ℕ, 0 < c' → (Finset.range c').sum (prev i) ≠ (Finset.range c).sum row + k) →
        IsLeast {x | Fresh row c x ∧ x ≠ k ∧
          (∀ i < r, ∀ c' : ℕ, 0 < c' → (Finset.range c').sum (prev i) ≠ (Finset.range c).sum row + x) ∧
          (∀ i < r, ∀ c' : ℕ, 0 < c' → (Finset.range c').sum (prev i) ≠ (Finset.range c).sum row + x + k)} (row c) ∧
          row (c + 1) = k ∧ cut (b + 1) = c + 2)

structure RowOut where
  row : ℕ → ℕ
  cut : ℕ → ℕ
  pos : ∀ j, 0 < row j
  inj : Function.Injective row
  cut0 : cut 0 = 0

noncomputable def buildRowAux (r : ℕ) (prev : ℕ → ℕ → ℕ)
    (hprev_pos : ∀ i < r, ∀ j, 0 < prev i j)
    (hprev_inj : ∀ i < r, Function.Injective (prev i)) :
    { out : RowOut // StepProp r prev out.row out.cut } := by
  classical
  let avail : ℕ → Prop := fun v => ∀ i < r, ∀ c' : ℕ, 0 < c' → (Finset.range c').sum (prev i) ≠ v
  have helper_nonempty : ∀ (L : List ℕ) (k : ℕ),
      ∃ x, FreshList L x ∧ x ≠ k ∧ avail (L.sum + x) ∧ avail (L.sum + x + k) := by
    intro L k
    let s := L.sum
    let Q := 4 * r + L.length + s + k + 10
    let M := Q ^ 2
    let dom := Finset.Icc 1 M
    let badL : Finset ℕ := L.toFinset
    let badK : Finset ℕ := {k}
    let bad1 : Finset ℕ := (Finset.range r).biUnion fun i =>
      (Finset.Icc 1 (2 * Q)).image fun c' => (Finset.range c').sum (prev i) - s
    let bad2 : Finset ℕ := (Finset.range r).biUnion fun i =>
      (Finset.Icc 1 (2 * Q)).image fun c' => (Finset.range c').sum (prev i) - (s + k)
    let bad := badL ∪ badK ∪ bad1 ∪ bad2
    have hbad1_card : bad1.card ≤ r * (2 * Q) := by
      refine (Finset.card_biUnion_le).trans ?_
      calc
        ∑ i ∈ Finset.range r, ((Finset.Icc 1 (2 * Q)).image _).card
            ≤ ∑ _i ∈ Finset.range r, (Finset.Icc 1 (2 * Q)).card := by
              refine Finset.sum_le_sum fun i _ => Finset.card_image_le
        _ = r * (2 * Q) := by simp
    have hbad2_card : bad2.card ≤ r * (2 * Q) := by
      refine (Finset.card_biUnion_le).trans ?_
      calc
        ∑ i ∈ Finset.range r, ((Finset.Icc 1 (2 * Q)).image _).card
            ≤ ∑ _i ∈ Finset.range r, (Finset.Icc 1 (2 * Q)).card := by
              refine Finset.sum_le_sum fun i _ => Finset.card_image_le
        _ = r * (2 * Q) := by simp
    have hbad_card : bad.card < dom.card := by
      have h1 : bad.card ≤ badL.card + badK.card + bad1.card + bad2.card := by
        calc
          bad.card ≤ (badL ∪ badK ∪ bad1).card + bad2.card := Finset.card_union_le _ _
          _ ≤ (badL ∪ badK).card + bad1.card + bad2.card := by
              have := Finset.card_union_le (badL ∪ badK) bad1
              omega
          _ ≤ badL.card + badK.card + bad1.card + bad2.card := by
              have := Finset.card_union_le badL badK
              omega
      have hL : badL.card ≤ L.length := List.toFinset_card_le L
      have hK : badK.card = 1 := Finset.card_singleton k
      have hdom : dom.card = Q ^ 2 := by simp [dom, M]
      have hQ_sq : L.length + 1 + 4 * r * Q < Q ^ 2 := by
        have hmul : (4 * r + L.length + 10) * Q ≤ Q * Q :=
          Nat.mul_le_mul_right Q (by omega)
        have hQ10 : 10 ≤ Q := by omega
        nlinarith [mul_le_mul_of_nonneg_left hQ10 (Nat.zero_le 0)]
      have h4r : r * (2 * Q) + r * (2 * Q) = 4 * r * Q := by ring
      omega
    obtain ⟨x, hxdom, hxnot⟩ := Finset.exists_mem_notMem_of_card_lt_card hbad_card
    have hx1 : 1 ≤ x := (Finset.mem_Icc.mp hxdom).1
    have hxM : x ≤ M := (Finset.mem_Icc.mp hxdom).2
    have hxL : x ∉ L := by
      intro hmem
      exact hxnot (Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr
        (Or.inl (List.mem_toFinset.mpr hmem)))))))
    have hxk : x ≠ k := by
      intro heq
      exact hxnot (Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr
        (Or.inr (Finset.mem_singleton.mpr heq)))))))
    have hc_bound : ∀ i < r, ∀ c' : ℕ, 0 < c' →
        (Finset.range c').sum (prev i) ≤ s + M + k → c' ≤ 2 * Q := by
      intro i hi c' hc' hsum
      have htri := sumPrefix_ge_triangular (hprev_pos i hi) (hprev_inj i hi) c'
      have hQ_bound : s + M + k ≤ 2 * Q ^ 2 := by
        have hQsk : s + k ≤ Q := by omega
        have : Q ≤ Q ^ 2 := Nat.le_self_pow (by decide) Q
        omega
      have htri2 : c' * (c' + 1) ≤ 4 * Q ^ 2 + 1 := by omega
      have htri3 : c' * c' ≤ c' * (c' + 1) := Nat.mul_le_mul_left c' (by omega)
      by_contra hgt
      have hge : 2 * Q + 1 ≤ c' := by omega
      have hsq : (2 * Q + 1) * (2 * Q + 1) ≤ c' * c' := Nat.mul_le_mul hge hge
      have hQ10 : 10 ≤ Q := by omega
      nlinarith
    have hav1 : avail (s + x) := by
      intro i hi c' hc' heq
      have hsum : (Finset.range c').sum (prev i) ≤ s + M + k := by omega
      have hc'Q := hc_bound i hi c' hc' hsum
      apply hxnot
      refine Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr ?_)))
      rw [Finset.mem_biUnion]
      refine ⟨i, Finset.mem_range.mpr hi, ?_⟩
      rw [Finset.mem_image]
      exact ⟨c', Finset.mem_Icc.mpr ⟨hc', hc'Q⟩, by omega⟩
    have hav2 : avail (s + x + k) := by
      intro i hi c' hc' heq
      have hsum : (Finset.range c').sum (prev i) ≤ s + M + k := by omega
      have hc'Q := hc_bound i hi c' hc' hsum
      apply hxnot
      refine Finset.mem_union.mpr (Or.inr ?_)
      rw [Finset.mem_biUnion]
      refine ⟨i, Finset.mem_range.mpr hi, ?_⟩
      rw [Finset.mem_image]
      exact ⟨c', Finset.mem_Icc.mpr ⟨hc', hc'Q⟩, by omega⟩
    exact ⟨x, ⟨by omega, hxL⟩, hxk, hav1, hav2⟩
  let stepFn : List ℕ → List ℕ := fun L =>
    let k := Nat.find (freshList_nonempty L)
    if avail (L.sum + k) then L ++ [k]
    else L ++ [Nat.find (helper_nonempty L k), k]
  let stage : ℕ → List ℕ := Nat.rec [] (fun _ L => stepFn L)
  have stage_succ : ∀ b, stage (b + 1) = stepFn (stage b) := fun _ => rfl
  have stage_inv : ∀ b : ℕ, (∀ x ∈ stage b, 0 < x) ∧ (stage b).Nodup ∧ b ≤ (stage b).length := by
    intro b
    induction b with
    | zero => simp [stage]
    | succ b ih =>
      rcases ih with ⟨ih_pos, ih_nodup, ih_len⟩
      rw [stage_succ]
      dsimp only [stepFn]
      set L := stage b
      set k := Nat.find (freshList_nonempty L)
      have hk_spec : FreshList L k := Nat.find_spec (freshList_nonempty L)
      split
      · refine ⟨?_, ?_, ?_⟩
        · intro x hx
          simp only [List.mem_append, List.mem_singleton] at hx
          rcases hx with hx | rfl
          · exact ih_pos x hx
          · exact hk_spec.1
        · rw [List.nodup_append]
          refine ⟨ih_nodup, List.nodup_singleton k, ?_⟩
          intro a ha b' hb' hab
          simp only [List.mem_singleton] at hb'
          subst hb'; subst hab
          exact hk_spec.2 ha
        · simp; omega
      · set x := Nat.find (helper_nonempty L k)
        have hx_spec := Nat.find_spec (helper_nonempty L k)
        have hxk : x ≠ k := hx_spec.2.1
        refine ⟨?_, ?_, ?_⟩
        · intro y hy
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hy
          rcases hy with hy | rfl | rfl
          · exact ih_pos y hy
          · exact hx_spec.1.1
          · exact hk_spec.1
        · rw [List.nodup_append]
          refine ⟨ih_nodup, ?_, ?_⟩
          · simp [hxk]
          · intro a ha b' hb' hab
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hb'
            subst hab
            rcases hb' with rfl | rfl
            · exact hx_spec.1.2 ha
            · exact hk_spec.2 ha
        · simp; omega
  have stage_prefix : ∀ b : ℕ, stage b <+: stage (b + 1) := by
    intro b
    rw [stage_succ]
    dsimp only [stepFn]
    split <;> exact List.prefix_append _ _
  have stage_mono : ∀ {a b : ℕ}, a ≤ b → stage a <+: stage b := by
    intro a b hab
    induction b with
    | zero =>
      obtain rfl : a = 0 := by omega
      exact List.prefix_rfl
    | succ b ih =>
      rcases Nat.eq_or_lt_of_le hab with rfl | hlt
      · exact List.prefix_rfl
      · exact (ih (by omega)).trans (stage_prefix b)
  let row : ℕ → ℕ := fun j => (stage (j + 1)).getD j 0
  let cut : ℕ → ℕ := fun b => (stage b).length
  have hrow_eq : ∀ (b j : ℕ) (hj : j < (stage b).length), row j = (stage b)[j] := by
    intro b j hj
    dsimp only [row]
    have hlt1 : j < (stage (j + 1)).length := by
      have := (stage_inv (j + 1)).2.2
      omega
    have hgetD : (stage (j + 1)).getD j 0 = (stage (j + 1))[j] := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt1]
    rw [hgetD]
    rcases le_or_gt (j + 1) b with hle | hgt
    · exact (stage_mono hle).getElem hlt1
    · have hle' : b ≤ j + 1 := by omega
      exact ((stage_mono hle').getElem hj).symm
  have hpos : ∀ j, 0 < row j := by
    intro j
    have hlt1 : j < (stage (j + 1)).length := by
      have := (stage_inv (j + 1)).2.2
      omega
    rw [hrow_eq (j + 1) j hlt1]
    exact (stage_inv (j + 1)).1 _ (List.getElem_mem hlt1)
  have hinj : Function.Injective row := by
    intro j₁ j₂ heq
    let b := max j₁ j₂ + 1
    have hj₁ : j₁ < (stage b).length := by
      have := (stage_inv b).2.2
      omega
    have hj₂ : j₂ < (stage b).length := by
      have := (stage_inv b).2.2
      omega
    rw [hrow_eq b j₁ hj₁, hrow_eq b j₂ hj₂] at heq
    exact congrArg Fin.val (List.Nodup.get_inj_iff (stage_inv b).2.1 |>.mp heq)
  have hsum_eq : ∀ b, (Finset.range (cut b)).sum row = (stage b).sum := by
    intro b
    have h1 : (Finset.range (stage b).length).sum row =
        (Finset.range (stage b).length).sum (fun j => (stage b).getD j 0) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' : j < (stage b).length := Finset.mem_range.mp hj
      rw [hrow_eq b j hj']
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj']
    rw [h1, sum_range_getD]
  have hfresh_iff : ∀ b x, Fresh row (cut b) x ↔ FreshList (stage b) x := by
    intro b x
    simp only [Fresh, FreshList]
    constructor
    · rintro ⟨hx0, hx⟩
      refine ⟨hx0, ?_⟩
      intro hmem
      rw [List.mem_iff_getElem] at hmem
      rcases hmem with ⟨j, hj, rfl⟩
      exact hx j hj (hrow_eq b j hj)
    · rintro ⟨hx0, hx⟩
      refine ⟨hx0, ?_⟩
      intro j hj heq
      apply hx
      rw [← heq, hrow_eq b j hj]
      exact List.getElem_mem hj
  refine ⟨⟨row, cut, hpos, hinj, rfl⟩, ?_⟩
  intro b
  dsimp only
  set L := stage b
  have hL_len : cut b = L.length := rfl
  set k := Nat.find (freshList_nonempty L)
  have hk_least : IsLeast {x | Fresh row (cut b) x} k := by
    refine ⟨(hfresh_iff b k).mpr (Nat.find_spec (freshList_nonempty L)), ?_⟩
    intro y hy
    exact Nat.find_min' (freshList_nonempty L) ((hfresh_iff b y).mp hy)
  refine ⟨k, hk_least, ?_, ?_⟩
  · intro hav
    have hav' : avail (L.sum + k) := by
      simpa [avail, hsum_eq b] using hav
    have hnext : stage (b + 1) = L ++ [k] := by
      rw [stage_succ]
      dsimp only [stepFn]
      exact if_pos hav'
    have hc_lt : L.length < (stage (b + 1)).length := by
      rw [hnext]; simp
    have hrc : row (cut b) = k := by
      rw [hL_len, hrow_eq (b + 1) L.length hc_lt]
      simp only [hnext]
      rw [List.getElem_append_right le_rfl]
      simp
    have hcut1 : cut (b + 1) = cut b + 1 := by
      dsimp only [cut]
      rw [hnext]
      change (L ++ [k]).length = L.length + 1
      simp
    exact ⟨hrc, hcut1⟩
  · intro hnav
    have hnav' : ¬ avail (L.sum + k) := by
      simpa [avail, hsum_eq b] using hnav
    set x := Nat.find (helper_nonempty L k)
    have hnext : stage (b + 1) = L ++ [x, k] := by
      rw [stage_succ]
      dsimp only [stepFn]
      exact if_neg hnav'
    have hc_lt : L.length < (stage (b + 1)).length := by
      rw [hnext]; simp
    have hc1_lt : L.length + 1 < (stage (b + 1)).length := by
      rw [hnext]; simp
    have hrc : row (cut b) = x := by
      rw [hL_len, hrow_eq (b + 1) L.length hc_lt]
      simp only [hnext]
      rw [List.getElem_append_right le_rfl]
      simp
    have hrc1 : row (cut b + 1) = k := by
      rw [hL_len, hrow_eq (b + 1) (L.length + 1) hc1_lt]
      simp only [hnext]
      rw [List.getElem_append_right (by omega : L.length ≤ L.length + 1)]
      simp
    have hcut1 : cut (b + 1) = cut b + 2 := by
      dsimp only [cut]
      rw [hnext]
      change (L ++ [x, k]).length = L.length + 2
      simp
    have hx_least : IsLeast {y | Fresh row (cut b) y ∧ y ≠ k ∧
        (∀ i < r, ∀ c' : ℕ, 0 < c' → (Finset.range c').sum (prev i) ≠ (Finset.range (cut b)).sum row + y) ∧
        (∀ i < r, ∀ c' : ℕ, 0 < c' → (Finset.range c').sum (prev i) ≠ (Finset.range (cut b)).sum row + y + k)} x := by
      have hx_spec := Nat.find_spec (helper_nonempty L k)
      refine ⟨⟨(hfresh_iff b x).mpr hx_spec.1, hx_spec.2.1, ?_, ?_⟩, ?_⟩
      · simpa [avail, hsum_eq b] using hx_spec.2.2.1
      · simpa [avail, hsum_eq b] using hx_spec.2.2.2
      · intro y hy
        apply Nat.find_min' (helper_nonempty L k)
        refine ⟨(hfresh_iff b y).mp hy.1, hy.2.1, ?_, ?_⟩
        · simpa [avail, hsum_eq b] using hy.2.2.1
        · simpa [avail, hsum_eq b] using hy.2.2.2
    rw [hrc]
    exact ⟨hx_least, hrc1, hcut1⟩

noncomputable def rowsPkg : ℕ → RowOut :=
  WellFounded.fix Nat.lt_wfRel.wf fun r rec =>
    (buildRowAux r (fun i => if h : i < r then (rec i h).row else fun _ => 0)
      (fun i hi j => by
        simp only [dif_pos hi]
        exact (rec i hi).pos j)
      (fun i hi => by
        simp only [dif_pos hi]
        exact (rec i hi).inj)).1

lemma rowsPkg_step (r : ℕ) :
    StepProp r (fun i => (rowsPkg i).row) (rowsPkg r).row (rowsPkg r).cut := by
  have hfix : rowsPkg r =
      (buildRowAux r (fun i => if h : i < r then (rowsPkg i).row else fun _ => 0)
        (fun i hi j => by simp only [dif_pos hi]; exact (rowsPkg i).pos j)
        (fun i hi => by simp only [dif_pos hi]; exact (rowsPkg i).inj)).1 := by
    simpa only [rowsPkg] using WellFounded.fix_eq Nat.lt_wfRel.wf
      (fun r rec =>
        (buildRowAux r (fun i => if h : i < r then (rec i h).row else fun _ => 0)
          (fun i hi j => by simp only [dif_pos hi]; exact (rec i hi).pos j)
          (fun i hi => by simp only [dif_pos hi]; exact (rec i hi).inj)).1) r
  have hprop := (buildRowAux r (fun i => if h : i < r then (rowsPkg i).row else fun _ => 0)
    (fun i hi j => by simp only [dif_pos hi]; exact (rowsPkg i).pos j)
    (fun i hi => by simp only [dif_pos hi]; exact (rowsPkg i).inj)).2
  rw [← hfix] at hprop
  intro b
  obtain ⟨k, hk, h1, h2⟩ := hprop b
  refine ⟨k, hk, ?_, ?_⟩
  · intro hav
    apply h1
    intro i hi c' hc'
    simp only [dif_pos hi]
    exact hav i hi c' hc'
  · intro hnav
    have hnav' : ¬ ∀ i < r, ∀ c' : ℕ, 0 < c' →
        (Finset.range c').sum (if h : i < r then (rowsPkg i).row else fun _ => 0) ≠
          (Finset.range ((rowsPkg r).cut b)).sum (rowsPkg r).row + k := by
      intro hav
      apply hnav
      intro i hi c' hc'
      have := hav i hi c' hc'
      simpa only [dif_pos hi] using this
    obtain ⟨hleast, hrc1, hcut1⟩ := h2 hnav'
    have hset : {y | Fresh (rowsPkg r).row ((rowsPkg r).cut b) y ∧ y ≠ k ∧
        (∀ i < r, ∀ c' : ℕ, 0 < c' → (Finset.range c').sum (rowsPkg i).row ≠
          (Finset.range ((rowsPkg r).cut b)).sum (rowsPkg r).row + y) ∧
        (∀ i < r, ∀ c' : ℕ, 0 < c' → (Finset.range c').sum (rowsPkg i).row ≠
          (Finset.range ((rowsPkg r).cut b)).sum (rowsPkg r).row + y + k)} =
        {y | Fresh (rowsPkg r).row ((rowsPkg r).cut b) y ∧ y ≠ k ∧
        (∀ i < r, ∀ c' : ℕ, 0 < c' →
          (Finset.range c').sum (if h : i < r then (rowsPkg i).row else fun _ => 0) ≠
            (Finset.range ((rowsPkg r).cut b)).sum (rowsPkg r).row + y) ∧
        (∀ i < r, ∀ c' : ℕ, 0 < c' →
          (Finset.range c').sum (if h : i < r then (rowsPkg i).row else fun _ => 0) ≠
            (Finset.range ((rowsPkg r).cut b)).sum (rowsPkg r).row + y + k)} := by
      ext y
      constructor
      · rintro ⟨hy1, hy2, hy3, hy4⟩
        refine ⟨hy1, hy2, ?_, ?_⟩
        · intro i hi c' hc'; simp only [dif_pos hi]; exact hy3 i hi c' hc'
        · intro i hi c' hc'; simp only [dif_pos hi]; exact hy4 i hi c' hc'
      · rintro ⟨hy1, hy2, hy3, hy4⟩
        refine ⟨hy1, hy2, ?_, ?_⟩
        · intro i hi c' hc'; simpa only [dif_pos hi] using hy3 i hi c' hc'
        · intro i hi c' hc'; simpa only [dif_pos hi] using hy4 i hi c' hc'
    rw [hset]
    exact ⟨hleast, hrc1, hcut1⟩

end OMA.Proof_oeis_a399903_R1_H1

theorem OMA.solution : OMA.R_oeis_a399903_R1.H1 := by
  refine ⟨fun r => (OMA.Proof_oeis_a399903_R1_H1.rowsPkg r).row,
    fun r => (OMA.Proof_oeis_a399903_R1_H1.rowsPkg r).cut, ?_, ?_⟩
  · intro r
    dsimp only
    have hfix : OMA.Proof_oeis_a399903_R1_H1.rowsPkg r =
        (OMA.Proof_oeis_a399903_R1_H1.buildRowAux r
          (fun i => if h : i < r then (OMA.Proof_oeis_a399903_R1_H1.rowsPkg i).row else fun _ => 0)
          (fun i hi j => by simp only [dif_pos hi]; exact (OMA.Proof_oeis_a399903_R1_H1.rowsPkg i).pos j)
          (fun i hi => by simp only [dif_pos hi]; exact (OMA.Proof_oeis_a399903_R1_H1.rowsPkg i).inj)).1 := by
      simpa only [OMA.Proof_oeis_a399903_R1_H1.rowsPkg] using WellFounded.fix_eq Nat.lt_wfRel.wf
        (fun r rec =>
          (OMA.Proof_oeis_a399903_R1_H1.buildRowAux r
            (fun i => if h : i < r then (rec i h).row else fun _ => 0)
            (fun i hi j => by simp only [dif_pos hi]; exact (rec i hi).pos j)
            (fun i hi => by simp only [dif_pos hi]; exact (rec i hi).inj)).1) r
    rw [hfix]
    exact (OMA.Proof_oeis_a399903_R1_H1.buildRowAux _ _ _ _).1.cut0
  · intro r b
    exact OMA.Proof_oeis_a399903_R1_H1.rowsPkg_step r b
