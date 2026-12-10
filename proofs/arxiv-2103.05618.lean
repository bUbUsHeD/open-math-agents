import OMAStatements.S_arxiv_2103_05618
import Mathlib

open MvPolynomial

private noncomputable def monomialFun {K : Type} [CommSemiring K] {n d : ℕ} (V : Set (Fin n → K))
    (s : Sym (Fin (n + 1)) d) (x : V) : K :=
  ∏ j : Fin n, (x.val j) ^ ((s : Multiset (Fin (n + 1))).count (Fin.castSucc j))

private def symOfDeg {n d : ℕ} (e : Fin n → ℕ) (he : ∑ j : Fin n, e j ≤ d) :
    Sym (Fin (n + 1)) d :=
  Sym.mk
    ((∑ j : Fin n, Multiset.replicate (e j) (Fin.castSucc j)) +
      Multiset.replicate (d - ∑ j : Fin n, e j) (Fin.last n))
    (by
      rw [Multiset.card_add, Multiset.card_sum]
      simp [Nat.add_sub_of_le he])

private lemma count_symOfDeg {n d : ℕ} (e : Fin n → ℕ) (he : ∑ j : Fin n, e j ≤ d) (j : Fin n) :
    ((symOfDeg e he : Multiset (Fin (n + 1))).count (Fin.castSucc j)) = e j := by
  simp only [symOfDeg, Sym.coe_mk, Multiset.count_add, Multiset.count_sum',
    Multiset.count_replicate]
  have hne : Fin.last n ≠ Fin.castSucc j := (Fin.castSucc_lt_last j).ne'
  simp [hne, Fin.castSucc_inj]

private lemma flatteningColumn_mem_span {K : Type} [Field K] {n r d : ℕ} {V : Set (Fin n → K)}
    (f : MvPolynomial (Fin (r + 1) × Fin n) K) (hf : f.totalDegree ≤ d)
    (i : Fin (r + 1)) (y : Fin r → V) :
    OMA.S_arxiv_2103_05618.flatteningColumn (V := V) f i y ∈
      Submodule.span K (Set.range (monomialFun V (n := n) (d := d))) := by
  have hm_le : ∀ m ∈ f.support, ∑ j : Fin n, m (i, j) ≤ d := by
    intro m hm
    have h1 : m.sum (fun _ e => e) ≤ d :=
      le_trans (MvPolynomial.le_totalDegree hm) hf
    calc
      ∑ j : Fin n, m (i, j)
        ≤ ∑ a : Fin (r + 1), ∑ j : Fin n, m (a, j) :=
          Finset.single_le_sum (f := fun a => ∑ j : Fin n, m (a, j))
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      _ = ∑ p : Fin (r + 1) × Fin n, m p := by rw [← Fintype.sum_prod_type]
      _ = m.sum (fun _ e => e) := by rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
      _ ≤ d := h1
  have hfun : OMA.S_arxiv_2103_05618.flatteningColumn (V := V) f i y =
      ∑ m ∈ f.support.attach,
        (f.coeff m.1 * ∏ k : Fin r, ∏ j : Fin n, ((y k).val j) ^ (m.1 (i.succAbove k, j))) •
          monomialFun V (symOfDeg (fun j => m.1 (i, j)) (hm_le m.1 m.2)) := by
    ext x
    simp only [OMA.S_arxiv_2103_05618.flatteningColumn, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, monomialFun, count_symOfDeg]
    conv_lhs => rw [f.as_sum]
    simp only [map_sum, eval_monomial]
    rw [← Finset.sum_attach f.support]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finsupp.prod_fintype _ _ (fun _ => by simp)]
    rw [Fintype.prod_prod_type]
    rw [Fin.prod_univ_succAbove _ i]
    simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
    ring
  rw [hfun]
  refine Submodule.sum_mem _ fun m _ => ?_
  refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

theorem OMA.solution : type_of% @OMA.S_arxiv_2103_05618.main := by
  intro K _ n r d V _ f hf i
  have hle : Submodule.span K (Set.range (OMA.S_arxiv_2103_05618.flatteningColumn (V := V) f i)) ≤
      Submodule.span K (Set.range (monomialFun V (n := n) (d := d))) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨y, rfl⟩
    exact flatteningColumn_mem_span f hf i y
  have : Module.Finite K (Submodule.span K (Set.range (monomialFun V (n := n) (d := d)))) :=
    Module.Finite.span_of_finite K (Set.finite_range _)
  calc
    Module.finrank K (Submodule.span K
        (Set.range (OMA.S_arxiv_2103_05618.flatteningColumn (V := V) f i)))
      ≤ Module.finrank K (Submodule.span K (Set.range (monomialFun V (n := n) (d := d)))) :=
        Submodule.finrank_mono hle
    _ ≤ Fintype.card (Sym (Fin (n + 1)) d) :=
        finrank_range_le_card (R := K) (monomialFun V (n := n) (d := d))
    _ = (n + d).choose d := by
        rw [Sym.card_sym_eq_choose, Fintype.card_fin]
        simp
