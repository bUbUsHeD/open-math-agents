import OMAReductions.R_oeis_a022558_R1_H2_R1_H1_R1

open OMA.S_oeis_a022558

namespace A022sol

def ext {n : ℕ} (q : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 1)) where
  toFun i := Fin.lastCases (Fin.last n) (fun j => (q j).castSucc) i
  invFun i := Fin.lastCases (Fin.last n) (fun j => (q.symm j).castSucc) i
  left_inv i := by
    induction i using Fin.lastCases <;> simp
  right_inv i := by
    induction i using Fin.lastCases <;> simp

@[simp] lemma ext_last {n : ℕ} (q : Equiv.Perm (Fin n)) : ext q (Fin.last n) = Fin.last n := by
  simp [ext]

@[simp] lemma ext_castSucc {n : ℕ} (q : Equiv.Perm (Fin n)) (j : Fin n) :
    ext q j.castSucc = (q j).castSucc := by
  simp [ext]

lemma ne_last {n : ℕ} (p : Equiv.Perm (Fin (n + 1))) (hp : p (Fin.last n) = Fin.last n)
    (j : Fin n) : p j.castSucc ≠ Fin.last n := by
  intro h
  rw [← hp] at h
  exact (Fin.castSucc_lt_last j).ne (p.injective h)

lemma ne_last' {n : ℕ} (p : Equiv.Perm (Fin (n + 1))) (hp : p (Fin.last n) = Fin.last n)
    (j : Fin n) : p.symm j.castSucc ≠ Fin.last n := by
  have hs : p.symm (Fin.last n) = Fin.last n := by rw [Equiv.symm_apply_eq]; exact hp.symm
  intro h
  rw [← hs] at h
  exact (Fin.castSucc_lt_last j).ne (p.symm.injective h)

def res {n : ℕ} (p : Equiv.Perm (Fin (n + 1))) (hp : p (Fin.last n) = Fin.last n) :
    Equiv.Perm (Fin n) where
  toFun j := (p j.castSucc).castPred (ne_last p hp j)
  invFun j := (p.symm j.castSucc).castPred (ne_last' p hp j)
  left_inv j := by
    apply Fin.castSucc_injective
    simp
  right_inv j := by
    apply Fin.castSucc_injective
    simp

lemma ext_res {n : ℕ} (p : Equiv.Perm (Fin (n + 1))) (hp : p (Fin.last n) = Fin.last n) :
    ext (res p hp) = p := by
  ext i
  induction i using Fin.lastCases with
  | last => simp [hp]
  | cast j => simp [res]

lemma avoids_ext {n k : ℕ} (q : Equiv.Perm (Fin n)) (pat : Fin k → ℕ)
    (hpat : ∀ t : Fin k, (∀ a, a ≠ t → pat a < pat t) → ∃ a, t < a) :
    AvoidsPattern (ext q) pat ↔ AvoidsPattern q pat := by
  unfold AvoidsPattern
  constructor
  · rintro h ⟨pos, hpos⟩
    apply h
    refine ⟨pos.trans Fin.castSuccOrderEmb, fun i j => ?_⟩
    simp only [RelEmbedding.coe_trans, Function.comp_apply, Fin.castSuccOrderEmb_apply,
      ext_castSucc, Fin.castSucc_lt_castSucc_iff]
    exact hpos i j
  · rintro h ⟨pos, hpos⟩
    apply h
    have hne : ∀ i, pos i ≠ Fin.last n := by
      intro t ht
      obtain ⟨a, hta⟩ := hpat t (fun a hat => by
        rw [← hpos, ht, ext_last]
        have : pos a ≠ Fin.last n := fun e => hat (pos.injective (e.trans ht.symm))
        have h2 := Fin.castSucc_castPred (pos a) this
        rw [← h2, ext_castSucc]
        exact Fin.castSucc_lt_last _)
      have := pos.strictMono hta
      rw [ht] at this
      exact absurd this (not_lt.2 (Fin.le_last _))
    refine ⟨OrderEmbedding.ofStrictMono (fun i => (pos i).castPred (hne i)) ?_, fun i j => ?_⟩
    · intro a b hab
      rw [Fin.castPred_lt_castPred_iff]
      exact pos.strictMono hab
    · show q ((pos i).castPred (hne i)) < q ((pos j).castPred (hne j)) ↔ _
      rw [← hpos]
      have e1 : ext q (pos i) = (q ((pos i).castPred (hne i))).castSucc := by
        rw [← ext_castSucc, Fin.castSucc_castPred]
      have e2 : ext q (pos j) = (q ((pos j).castPred (hne j))).castSucc := by
        rw [← ext_castSucc, Fin.castSucc_castPred]
      rw [e1, e2, Fin.castSucc_lt_castSucc_iff]

lemma inc_ext {n w : ℕ} (q : Equiv.Perm (Fin n)) (hw : w ≤ n) :
    (∀ i j : Fin (n + 1), i < j → j.val < w → ext q i < ext q j) ↔
      (∀ i j : Fin n, i < j → j.val < w → q i < q j) := by
  constructor
  · intro h i j hij hj
    have := h i.castSucc j.castSucc (Fin.castSucc_lt_castSucc_iff.2 hij) (by simpa using hj)
    simpa using this
  · intro h i j hij hj
    have hjn : j ≠ Fin.last n := by
      intro e; rw [e] at hj; simp at hj; omega
    have hin : i ≠ Fin.last n := by
      intro e; rw [e] at hij; exact absurd hij (not_lt.2 (Fin.le_last _))
    rw [← Fin.castSucc_castPred i hin, ← Fin.castSucc_castPred j hjn, ext_castSucc, ext_castSucc,
      Fin.castSucc_lt_castSucc_iff]
    apply h
    · rw [Fin.castPred_lt_castPred_iff]; exact hij
    · simpa using hj

lemma p1 : ∀ t : Fin 4, (∀ a, a ≠ t → (![2, 1, 4, 3] : Fin 4 → ℕ) a < ![2, 1, 4, 3] t) →
    ∃ a, t < a := by decide

lemma p2 : ∀ t : Fin 6, (∀ a, a ≠ t → (![4, 1, 5, 2, 6, 3] : Fin 6 → ℕ) a < ![4, 1, 5, 2, 6, 3] t) →
    ∃ a, t < a := by decide

lemma mono_one {m : ℕ} (p : Equiv.Perm (Fin m)) (h : StrictMono p) : p = 1 := by
  have e : StrictMono.orderIsoOfSurjective p h p.surjective = OrderIso.refl _ := Subsingleton.elim _ _
  refine Equiv.ext fun i => ?_
  have := congrArg (fun f : Fin m ≃o Fin m => (f i : Fin m)) e
  simpa using this

lemma one_avoids {m : ℕ} : AvoidsPattern (1 : Equiv.Perm (Fin m)) ![2, 1, 4, 3] := by
  rintro ⟨pos, hpos⟩
  have := (hpos 0 1).1 (by simp only [Equiv.Perm.coe_one, id]; exact pos.strictMono (show (0 : Fin 4) < 1 from Fin.zero_lt_one))
  simp at this

lemma one_avoids' {m : ℕ} : AvoidsPattern (1 : Equiv.Perm (Fin m)) ![4, 1, 5, 2, 6, 3] := by
  rintro ⟨pos, hpos⟩
  have := (hpos 0 1).1 (by simp only [Equiv.Perm.coe_one, id]; exact pos.strictMono (show (0 : Fin 6) < 1 from Fin.zero_lt_one))
  simp at this

end A022sol

open A022sol in
theorem OMA.solution : OMA.R_oeis_a022558_R1_H2_R1_H1_R1.H1 := by
  intro n w
  beta_reduce
  by_cases hw : w = n + 1
  · subst hw
    rw [if_pos rfl, Nat.cast_eq_one, Nat.card_eq_one_iff_unique]
    refine ⟨⟨fun a b => ?_⟩, ⟨⟨⟨1, one_avoids, one_avoids', le_rfl, fun i j hij _ => hij⟩, rfl⟩⟩⟩
    have key : ∀ x : {p : {p : Equiv.Perm (Fin (n + 1)) // AvoidsPattern p ![2, 1, 4, 3] ∧
        AvoidsPattern p ![4, 1, 5, 2, 6, 3] ∧ n + 1 ≤ n + 1 ∧
        ∀ i j : Fin (n + 1), i < j → j.val < n + 1 → p i < p j} //
          p.val (Fin.last n) = Fin.last n}, x.val.val = 1 := by
      intro x
      exact mono_one _ (fun i j hij => x.val.prop.2.2.2 i j hij j.isLt)
    apply Subtype.ext; apply Subtype.ext
    rw [key a, key b]
  · rw [if_neg hw]
    by_cases hwn : w ≤ n
    · congr 1
      refine Nat.card_congr (Equiv.ofBijective
        (fun x => ⟨res x.val.val x.prop, ?_, ?_, hwn, ?_⟩) ⟨?_, ?_⟩)
      · rw [← avoids_ext _ _ p1, ext_res]; exact x.val.prop.1
      · rw [← avoids_ext _ _ p2, ext_res]; exact x.val.prop.2.1
      · rw [← inc_ext _ hwn, ext_res]; exact x.val.prop.2.2.2
      · intro x y hxy
        have h := congrArg (fun z => ext z.val) hxy
        simp only [ext_res] at h
        exact Subtype.ext (Subtype.ext h)
      · intro y
        refine ⟨⟨⟨ext y.val, (avoids_ext _ _ p1).2 y.prop.1, (avoids_ext _ _ p2).2 y.prop.2.1,
          by omega, (inc_ext _ hwn).2 y.prop.2.2.2⟩, ext_last _⟩, ?_⟩
        apply Subtype.ext
        apply Equiv.ext
        intro j
        apply Fin.castSucc_injective
        simp [res]
    · rw [Nat.card_eq_zero.2 (Or.inl ⟨fun x => ?_⟩), Nat.card_eq_zero.2 (Or.inl ⟨fun x => ?_⟩)]
      · exact hwn x.prop.2.2.1
      · have := x.val.prop.2.2.1
        omega
