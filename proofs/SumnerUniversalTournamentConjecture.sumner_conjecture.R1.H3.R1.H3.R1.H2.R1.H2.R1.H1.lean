-- Credit: @longvvy
import OMAReductions.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R1_H3_R1_H3_R1_H2_R1_H2_R1
import Mathlib

/-!
# Semidegree `n - 5` Embedding for Singleton-Leaf Trees with `≥ 10` Leaves

Proves `OMA.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R1_H3_R1_H3_R1_H2_R1_H2_R1.H1`:
every oriented tree `D` on `n` vertices with `k ≥ 10` leaves, `n - k ≥ 2` core vertices, and
at most one leaf neighbor per core vertex embeds into every tournament `G` on `2n - 2` vertices
with minimum semidegree `≥ n - 5`.

Reuses the tree-core / master Hall-deficit framework (`a = 4`) adapted from the parent
`SumnerUniversalTournamentConjecture.sumner_conjecture.R1.H3.R1.H3.R1.H2.R1` reduction,
together with a `BadFive` core-embedding avoidance argument handling the unique tight case
`k = 10`, `(k₊, k₋) = (5, 5)`, `d = 1`.
-/

section SumnerAlphaFour

open SimpleGraph Digraph SumnerUniversalTournamentConjecture Finset

private lemma ne_of_adj_tourn {V : Type*} {G : Digraph V} (hG : G.IsTournament)
    {u v : V} (h : G.Adj u v) : u ≠ v :=
  fun heq => hG.1 u (heq ▸ h)

private lemma not_adj_rev_tourn {V : Type*} {G : Digraph V} (hG : G.IsTournament)
    {u v : V} (h : G.Adj u v) : ¬ G.Adj v u :=
  (hG.2 u v (ne_of_adj_tourn hG h)).mp h

private lemma adj_or_rev_tourn {V : Type*} {G : Digraph V} (hG : G.IsTournament)
    {u v : V} (hne : u ≠ v) : G.Adj u v ∨ G.Adj v u := by
  by_cases h : G.Adj u v
  · exact Or.inl h
  · exact Or.inr (not_not.mp ((hG.2 u v hne).not.mp h))

private lemma adj_or_rev_orient {W : Type*} {D : Digraph W} {T : SimpleGraph W}
    (hO : D.IsOrientation T) {u v : W} (hT : T.Adj u v) : D.Adj u v ∨ D.Adj v u := by
  by_cases h : D.Adj u v
  · exact Or.inl h
  · exact Or.inr (not_not.mp ((hO.2 u v hT).not.mp h))

private lemma degree_sum_finset {V : Type*} [DecidableEq V] {G : Digraph V}
    [DecidableRel G.Adj] (hG : G.IsTournament) (P : Finset V) (v : V) (hv : v ∈ P) :
    (P.filter (G.Adj v)).card + (P.filter (fun u => G.Adj u v)).card = P.card - 1 := by
  have hdisj : Disjoint (P.filter (G.Adj v)) (P.filter (fun u => G.Adj u v)) :=
    Finset.disjoint_left.mpr fun u hu hw =>
      not_adj_rev_tourn hG (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hw).2
  have hunion : P.filter (G.Adj v) ∪ P.filter (fun u => G.Adj u v) = P.erase v := by
    ext u
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro (⟨huP, h⟩ | ⟨huP, h⟩)
      · exact ⟨(ne_of_adj_tourn hG h).symm, huP⟩
      · exact ⟨ne_of_adj_tourn hG h, huP⟩
    · rintro ⟨hne, huP⟩
      rcases adj_or_rev_tourn hG hne.symm with h | h
      · exact Or.inl ⟨huP, h⟩
      · exact Or.inr ⟨huP, h⟩
  have hc := congrArg Finset.card hunion
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_erase_of_mem hv] at hc
  exact hc

private lemma sum_outDeg_eq_sum_inDeg {V : Type*} [DecidableEq V] (G : Digraph V)
    [DecidableRel G.Adj] (P : Finset V) :
    ∑ v ∈ P, (P.filter (G.Adj v)).card = ∑ v ∈ P, (P.filter (fun u => G.Adj u v)).card := by
  simp only [Finset.card_filter]
  exact Finset.sum_comm

private lemma two_mul_sum_inDeg_finset {V : Type*} [DecidableEq V] {G : Digraph V}
    [DecidableRel G.Adj] (hG : G.IsTournament) (P : Finset V) :
    2 * (∑ v ∈ P, (P.filter (fun u => G.Adj u v)).card) = P.card * (P.card - 1) := by
  have hsum : ∑ v ∈ P, ((P.filter (G.Adj v)).card + (P.filter (fun u => G.Adj u v)).card) =
      ∑ _v ∈ P, (P.card - 1) :=
    Finset.sum_congr rfl fun v hv => degree_sum_finset hG P v hv
  rw [Finset.sum_add_distrib, sum_outDeg_eq_sum_inDeg G P, Finset.sum_const, smul_eq_mul] at hsum
  omega

private lemma two_mul_sum_outDeg_finset {V : Type*} [DecidableEq V] {G : Digraph V}
    [DecidableRel G.Adj] (hG : G.IsTournament) (P : Finset V) :
    2 * (∑ v ∈ P, (P.filter (G.Adj v)).card) = P.card * (P.card - 1) := by
  rw [sum_outDeg_eq_sum_inDeg G P]
  exact two_mul_sum_inDeg_finset hG P

private lemma exists_outDeg_ge_n_sub_one {n : ℕ} (hn : 2 ≤ n)
    {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]
    (hV : Fintype.card V = 2 * n - 2) (hG : G.IsTournament) :
    ∃ v : V, n - 1 ≤ (Finset.univ.filter (G.Adj v)).card := by
  by_contra! hlt
  have hle : ∀ v ∈ (Finset.univ : Finset V), 2 * (Finset.univ.filter (G.Adj v)).card ≤ 2 * n - 4 :=
    fun v _ => by have := hlt v; omega
  have hsum_le : ∑ v ∈ (Finset.univ : Finset V), 2 * (Finset.univ.filter (G.Adj v)).card ≤
      (Finset.univ : Finset V).card * (2 * n - 4) := by
    calc ∑ v ∈ (Finset.univ : Finset V), 2 * (Finset.univ.filter (G.Adj v)).card
        ≤ ∑ _v ∈ (Finset.univ : Finset V), (2 * n - 4) := Finset.sum_le_sum hle
      _ = (Finset.univ : Finset V).card * (2 * n - 4) := by rw [Finset.sum_const, smul_eq_mul]
  rw [← Finset.mul_sum] at hsum_le
  have h2 := two_mul_sum_outDeg_finset hG (Finset.univ : Finset V)
  rw [Finset.card_univ, hV] at hsum_le h2
  have hlt_mul : (2 * n - 2) * (2 * n - 4) < (2 * n - 2) * (2 * n - 2 - 1) :=
    Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
  omega

private lemma exists_inDeg_ge_n_sub_one {n : ℕ} (hn : 2 ≤ n)
    {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]
    (hV : Fintype.card V = 2 * n - 2) (hG : G.IsTournament) :
    ∃ v : V, n - 1 ≤ (Finset.univ.filter (fun u => G.Adj u v)).card := by
  let Grev : Digraph V := ⟨fun u v => G.Adj v u⟩
  have hGrev : Grev.IsTournament := ⟨fun v => hG.1 v, fun u v huv => hG.2 v u huv.symm⟩
  exact exists_outDeg_ge_n_sub_one hn Grev hV hGrev

private lemma embeds_rooted_of_minDeg_ge :
    ∀ (m : ℕ), 1 ≤ m →
      ∀ {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj],
        Fintype.card W = m → IsOrientedTree D →
        ∀ (r : W) {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj],
          (∀ v : V, ¬ G.Adj v v) →
          ∀ (d : ℕ), m ≤ d + 1 →
          (∀ v : V, d ≤ (Finset.univ.filter (fun u : V => G.Adj v u)).card ∧
                    d ≤ (Finset.univ.filter (fun u : V => G.Adj u v)).card) →
          ∀ (v0 : V), ∃ f : D →g G, Function.Injective f ∧ f r = v0 := by
  intro m
  induction m with
  | zero => intro h0; omega
  | succ m' ih =>
    intro _ W _ _ D _ hW hD r V _ _ G _ hirr d hmd hdeg v0
    classical
    obtain ⟨T, hT, hO⟩ := hD
    by_cases hm' : m' = 0
    · subst hm'
      have hall_r : ∀ w : W, w = r := by
        intro w; by_contra hne
        have hlt : 1 < Fintype.card W := Fintype.one_lt_card_iff.mpr ⟨w, r, hne⟩
        omega
      refine ⟨⟨fun _ => v0, ?_⟩, ?_, rfl⟩
      · intro a b hab
        exact absurd ((hall_r a).trans (hall_r b).symm) (T.ne_of_adj (hO.1 a b hab))
      · intro a b _; exact (hall_r a).trans (hall_r b).symm
    · have : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      obtain ⟨l1, l2, hl12, hl1deg, hl2deg⟩ := hT.exists_ne_and_degree_eq_one
      have hex_leaf : ∃ l : W, l ≠ r ∧ T.degree l = 1 := by
        by_cases h1 : l1 = r
        · exact ⟨l2, fun h => hl12 (h1.trans h.symm), hl2deg⟩
        · exact ⟨l1, h1, hl1deg⟩
      obtain ⟨l, hlr, hldeg⟩ := hex_leaf
      have hnb_card : (T.neighborFinset l).card = 1 := by
        rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hldeg
      obtain ⟨p, hp_eq⟩ := Finset.card_eq_one.mp hnb_card
      have hTlp : T.Adj l p := by
        have : p ∈ T.neighborFinset l := hp_eq.symm ▸ Finset.mem_singleton_self p
        exact (SimpleGraph.mem_neighborFinset T l p).mp this
      have hpl_ne : p ≠ l := (T.ne_of_adj hTlp).symm
      have hl_uniq : ∀ z : W, T.Adj l z → z = p := by
        intro z hz
        have : z ∈ ({p} : Finset W) := hp_eq ▸ (SimpleGraph.mem_neighborFinset T l z).mpr hz
        exact Finset.mem_singleton.mp this
      let S : Set W := ({l} : Set W)ᶜ
      have hT' : (T.induce S).IsTree :=
        ⟨hT.connected.induce_compl_singleton_of_degree_eq_one hldeg, hT.isAcyclic.induce S⟩
      let D' : Digraph S := ⟨fun a b => D.Adj a.1 b.1⟩
      have hO' : D'.IsOrientation (T.induce S) :=
        ⟨fun a b h => hO.1 a.1 b.1 h, fun a b h => hO.2 a.1 b.1 h⟩
      have hcardS : Fintype.card S = m' := by
        have h1 : Fintype.card S = Fintype.card ↥(Finset.univ.erase l) := by
          refine Fintype.card_of_bijective
            (f := fun x : S => (⟨x.1, Finset.mem_erase.mpr ⟨x.2, Finset.mem_univ _⟩⟩ : Finset.univ.erase l))
            ⟨?_, ?_⟩
          · intro a b h; exact Subtype.ext (congrArg (fun z : ↥(Finset.univ.erase l) => z.1) h)
          · rintro ⟨w, hw⟩; exact ⟨⟨w, (Finset.mem_erase.mp hw).1⟩, rfl⟩
        rw [h1, Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ l), Finset.card_univ, hW]; omega
      have hrS : r ∈ S := fun h => hlr (Set.mem_singleton_iff.mp h).symm
      have hpS : p ∈ S := fun h => hpl_ne (Set.mem_singleton_iff.mp h)
      obtain ⟨f', hf'_inj, hf'_r⟩ := ih (by omega) D' hcardS ⟨T.induce S, hT', hO'⟩
        ⟨r, hrS⟩ G hirr d (by omega) hdeg v0
      let img : Finset V := Finset.univ.image f'
      have himg_card : img.card = m' := by
        rw [Finset.card_image_of_injective _ hf'_inj, Finset.card_univ, hcardS]
      have hfp_mem : f' ⟨p, hpS⟩ ∈ img := Finset.mem_image_of_mem f' (Finset.mem_univ _)
      have hex_z : ∃ z : V, z ∉ img ∧
          (D.Adj p l → G.Adj (f' ⟨p, hpS⟩) z) ∧ (D.Adj l p → G.Adj z (f' ⟨p, hpS⟩)) := by
        rcases adj_or_rev_orient hO hTlp.symm with hDpl | hDlp
        · have hsub : (Finset.univ.filter (fun u : V => G.Adj (f' ⟨p, hpS⟩) u)) \
              (img.erase (f' ⟨p, hpS⟩)) ⊆
              (Finset.univ.filter (fun u : V => G.Adj (f' ⟨p, hpS⟩) u)) \ img := by
            intro u hu
            simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_erase] at hu ⊢
            refine ⟨hu.1, fun huimg => hu.2 ⟨?_, huimg⟩⟩
            intro heq; exact hirr u (heq ▸ hu.1)
          have hc1 := Finset.card_le_card hsub
          have hc2 := Finset.le_card_sdiff (img.erase (f' ⟨p, hpS⟩))
            (Finset.univ.filter (fun u : V => G.Adj (f' ⟨p, hpS⟩) u))
          have hc3 : (img.erase (f' ⟨p, hpS⟩)).card = m' - 1 := by
            rw [Finset.card_erase_of_mem hfp_mem, himg_card]
          have hd_le := (hdeg (f' ⟨p, hpS⟩)).1
          obtain ⟨z, hz⟩ := Finset.card_pos.mp (by omega :
            0 < ((Finset.univ.filter (fun u : V => G.Adj (f' ⟨p, hpS⟩) u)) \ img).card)
          simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and] at hz
          exact ⟨z, hz.2, fun _ => hz.1, fun h => absurd h ((hO.2 p l (hO.1 p l hDpl)).mp hDpl)⟩
        · have hsub : (Finset.univ.filter (fun u : V => G.Adj u (f' ⟨p, hpS⟩))) \
              (img.erase (f' ⟨p, hpS⟩)) ⊆
              (Finset.univ.filter (fun u : V => G.Adj u (f' ⟨p, hpS⟩))) \ img := by
            intro u hu
            simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_erase] at hu ⊢
            refine ⟨hu.1, fun huimg => hu.2 ⟨?_, huimg⟩⟩
            intro heq; exact hirr u (heq ▸ hu.1)
          have hc1 := Finset.card_le_card hsub
          have hc2 := Finset.le_card_sdiff (img.erase (f' ⟨p, hpS⟩))
            (Finset.univ.filter (fun u : V => G.Adj u (f' ⟨p, hpS⟩)))
          have hc3 : (img.erase (f' ⟨p, hpS⟩)).card = m' - 1 := by
            rw [Finset.card_erase_of_mem hfp_mem, himg_card]
          have hd_le := (hdeg (f' ⟨p, hpS⟩)).2
          obtain ⟨z, hz⟩ := Finset.card_pos.mp (by omega :
            0 < ((Finset.univ.filter (fun u : V => G.Adj u (f' ⟨p, hpS⟩))) \ img).card)
          simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and] at hz
          exact ⟨z, hz.2, fun h => absurd h ((hO.2 l p (hO.1 l p hDlp)).mp hDlp), fun _ => hz.1⟩
      obtain ⟨z, hz_not, hz_out, hz_in⟩ := hex_z
      let f : W → V := fun w => if hw : w = l then z else f' ⟨w, hw⟩
      refine ⟨⟨f, ?_⟩, ?_, ?_⟩
      · intro a b hab
        by_cases hal : a = l <;> by_cases hbl : b = l
        · exact absurd (hal.trans hbl.symm) (T.ne_of_adj (hO.1 a b hab))
        · subst hal; have hbp : b = p := hl_uniq b (hO.1 a b hab); subst hbp
          simp only [f, hbl, ↓reduceDIte]; exact hz_in hab
        · subst hbl; have hap : a = p := hl_uniq a (hO.1 a b hab).symm; subst hap
          simp only [f, hal, ↓reduceDIte]; exact hz_out hab
        · simp only [f, hal, hbl, ↓reduceDIte]; exact f'.map_adj' hab
      · intro a b hEq
        change f a = f b at hEq
        by_cases hal : a = l <;> by_cases hbl : b = l
        · exact hal.trans hbl.symm
        · simp only [f, hal, hbl, ↓reduceDIte] at hEq
          exact absurd (hEq ▸ Finset.mem_image_of_mem f' (Finset.mem_univ (⟨b, hbl⟩ : S))) hz_not
        · simp only [f, hal, hbl, ↓reduceDIte] at hEq
          exact absurd (hEq.symm ▸ Finset.mem_image_of_mem f' (Finset.mem_univ (⟨a, hal⟩ : S))) hz_not
        · simp only [f, hal, hbl, ↓reduceDIte] at hEq
          exact congrArg Subtype.val (hf'_inj hEq)
      · change f r = v0
        simp only [f, hlr.symm, ↓reduceDIte]; exact hf'_r

private theorem degree_ge_two {W : Type} [Fintype W] [DecidableEq W]
    (T : SimpleGraph W) [DecidableRel T.Adj] {x y z : W}
    (hxy : T.Adj x y) (hxz : T.Adj x z) (hyz : y ≠ z) : 2 ≤ T.degree x := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  exact (Finset.card_pair hyz).symm.trans_le (Finset.card_le_card (by
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff,
      SimpleGraph.mem_neighborFinset]
    exact ⟨hxy, hxz⟩))

private theorem unique_neighbor {W : Type} [Fintype W] [DecidableEq W]
    (T : SimpleGraph W) [DecidableRel T.Adj] {a b c : W} (ha : T.degree a = 1)
    (hab : T.Adj a b) (hac : T.Adj a c) : b = c := by
  by_contra hne
  have h := degree_ge_two T hab hac hne
  omega

private theorem path_stays_in_core {W : Type} [Fintype W] [DecidableEq W]
    (T : SimpleGraph W) [DecidableRel T.Adj] {x y : W} (p : T.Walk x y) :
    p.IsPath → x ∈ ({w : W | T.degree w ≠ 1} : Set W) → y ∈ ({w : W | T.degree w ≠ 1} : Set W) →
      ∀ z ∈ p.support, z ∈ ({w : W | T.degree w ≠ 1} : Set W) := by
  induction p with
  | nil =>
    intro _ hx _ z hz
    simpa [Walk.support_nil] using (List.mem_singleton.mp hz).symm ▸ hx
  | @cons a b c hab q ih =>
    intro hpath ha hc z hz
    have hb : b ∈ ({w : W | T.degree w ≠ 1} : Set W) := by
      cases q with
      | nil => exact hc
      | @cons _ d _ hbd rest =>
        have had : a ≠ d := by
          have hno := (Walk.cons_isPath_iff _ _).mp hpath |>.2
          intro h; apply hno; subst d
          exact List.mem_cons_of_mem b rest.start_mem_support
        have hdeg := degree_ge_two T hab.symm hbd had
        show T.degree b ≠ 1; omega
    rcases List.mem_cons.mp hz with rfl | hz'
    · exact ha
    · exact ih hpath.of_cons hb hc z hz'

private theorem core_isTree {W : Type} [Fintype W] [DecidableEq W]
    (T : SimpleGraph W) [DecidableRel T.Adj] (hT : T.IsTree)
    (hc : Nonempty ({w : W | T.degree w ≠ 1} : Set W)) :
    (T.induce ({w : W | T.degree w ≠ 1} : Set W)).IsTree := by
  have hpre : (T.induce ({w : W | T.degree w ≠ 1} : Set W)).Preconnected := by
    intro x y
    obtain ⟨p, hp⟩ := hT.connected.exists_isPath x.val y.val
    exact ⟨p.induce _ (path_stays_in_core T p hp x.property y.property)⟩
  exact ⟨@SimpleGraph.Connected.mk _ _ hpre hc, hT.isAcyclic.induce _⟩

private theorem path_of_adjacent_leaves {W : Type} [Fintype W] [DecidableEq W]
    (T : SimpleGraph W) [DecidableRel T.Adj] {a b z : W} (ha : T.degree a = 1) (hb : T.degree b = 1)
    (hab : T.Adj a b) (p : T.Walk a z) (hp : p.IsPath) : z = a ∨ z = b := by
  cases p with
  | nil => exact Or.inl rfl
  | @cons _ w _ haw q =>
    have e : w = b := unique_neighbor T ha haw hab
    subst w
    cases q with
    | nil => exact Or.inr rfl
    | @cons _ t _ hbt q' =>
      have e' : t = a := unique_neighbor T hb hbt hab.symm
      subst t
      have hno := (Walk.cons_isPath_iff _ _).mp hp |>.2
      exact (hno (List.mem_cons_of_mem _ q'.start_mem_support)).elim

private theorem no_adjacent_leaves {W : Type} [Fintype W] [DecidableEq W]
    (T : SimpleGraph W) [DecidableRel T.Adj] (hT : T.IsTree)
    (hc : Nonempty ({w : W | T.degree w ≠ 1} : Set W))
    {a b : ({w : W | T.degree w = 1} : Set W)} (hab : T.Adj a.val b.val) : False := by
  obtain ⟨c⟩ := hc
  obtain ⟨p, hp⟩ := hT.connected.exists_isPath a.val c.val
  rcases path_of_adjacent_leaves T a.property b.property hab p hp with h | h
  · exact c.property (h.symm ▸ a.property)
  · exact c.property (h.symm ▸ b.property)

private theorem leaf_parent_exists {W : Type} [Fintype W] [DecidableEq W]
    (T : SimpleGraph W) [DecidableRel T.Adj] (hT : T.IsTree)
    (hc : Nonempty ({w : W | T.degree w ≠ 1} : Set W))
    (a : ({w : W | T.degree w = 1} : Set W)) :
    ∃ p : ({w : W | T.degree w ≠ 1} : Set W), T.Adj a.val p.val := by
  have ha : 0 < T.degree a.val := by rw [a.property]; decide
  obtain ⟨p, hap⟩ := (T.degree_pos_iff_exists_adj a.val).mp ha
  have hp : p ∈ ({w : W | T.degree w ≠ 1} : Set W) :=
    fun e => no_adjacent_leaves T hT hc (a := a) (b := ⟨p, e⟩) hap
  exact ⟨⟨p, hp⟩, hap⟩

set_option maxHeartbeats 1600000 in
/-- **Master Core-Edge + Hall-Deficit Theorem**:
Given an oriented tree `D` on `n` vertices with leaf set `L` (`|L| = k`), core `C = W \ L`
(`|C| = n - k ≥ 2`), and a tournament `G` on `2n - 2` vertices with minimum semidegree
`δ⁰(G) ≥ n - 1 - a` (`1 ≤ a ≤ k`), suppose there is a core vertex `r0 ∈ C` and `signOut : Bool`
such that NO nonempty Hall-obstruction leaf set `S ⊆ L` can arise at the tree level:
specifically, for every `d` with `d < a` and `1 ≤ k - d`, there do NOT exist disjoint subsets
`Aplus, Aminus ⊆ C` with:
  1. `(signOut = true → r0 ∉ Aplus)` and `(signOut = false → r0 ∉ Aminus)`
  2. `k - d ≤ ∑ p ∈ Aplus, k+(p) + ∑ q ∈ Aminus, k-(q)`
  3. `∀ p ∈ Aplus, deg^-_{C}(p) ≤ a - d - 1` and
     `Aplus.card * (Aplus.card - 1) + 2 * #{(q, p) ∈ (C \ Aplus) × Aplus | D.Adj q p} ≤ 2 * Aplus.card * (a - d - 1)`
  4. `∀ q ∈ Aminus, deg^+_{C}(q) ≤ a - d - 1` and
     `Aminus.card * (Aminus.card - 1) + 2 * #{(q, p) ∈ Aminus × (C \ Aminus) | D.Adj q p} ≤ 2 * Aminus.card * (a - d - 1)`.
Then `Embeds D G` holds! -/
private lemma embeds_of_master_hall_criterion {n a : ℕ} (hn : 2 ≤ n) (ha1 : 1 ≤ a)
    {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj]
    (hW : Fintype.card W = n) (hD : IsOrientedTree D)
    {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]
    (hV : Fintype.card V = 2 * n - 2) (hG : G.IsTournament)
    (hSemi : ∀ v : V, n - 1 - a ≤ (Finset.univ.filter (G.Adj v)).card ∧
                      n - 1 - a ≤ (Finset.univ.filter (fun u => G.Adj u v)).card)
    (hak : a ≤ (Finset.univ.filter (fun w : W =>
      (Finset.univ.filter (fun z : W => D.Adj w z ∨ D.Adj z w)).card = 1)).card)
    (hcore2 : 2 ≤ n - (Finset.univ.filter (fun w : W =>
      (Finset.univ.filter (fun z : W => D.Adj w z ∨ D.Adj z w)).card = 1)).card)
    (r0 : W)
    (hr0_core : (Finset.univ.filter (fun z : W => D.Adj r0 z ∨ D.Adj z r0)).card ≠ 1)
    (signOut : Bool)
    (hNoObs :
      let Lset := Finset.univ.filter (fun w : W =>
        (Finset.univ.filter (fun z : W => D.Adj w z ∨ D.Adj z w)).card = 1)
      let Cset := Finset.univ.filter (fun w : W =>
        (Finset.univ.filter (fun z : W => D.Adj w z ∨ D.Adj z w)).card ≠ 1)
      ∀ d : ℕ, d < a → 1 ≤ Lset.card - d →
        ∀ Aplus Aminus : Finset W,
          Aplus ⊆ Cset → Aminus ⊆ Cset → Disjoint Aplus Aminus →
          (signOut = true → r0 ∉ Aplus) →
          (signOut = false → r0 ∉ Aminus) →
          (∀ p ∈ Aplus, (Cset.filter (fun q => D.Adj q p)).card ≤ a - d - 1) →
          (∀ q ∈ Aminus, (Cset.filter (fun p => D.Adj q p)).card ≤ a - d - 1) →
          Aplus.card * (Aplus.card - 1) +
            2 * (∑ p ∈ Aplus, ((Cset \ Aplus).filter (fun q => D.Adj q p)).card) ≤
            2 * Aplus.card * (a - d - 1) →
          Aminus.card * (Aminus.card - 1) +
            2 * (∑ q ∈ Aminus, ((Cset \ Aminus).filter (fun p => D.Adj q p)).card) ≤
            2 * Aminus.card * (a - d - 1) →
          (∑ p ∈ Aplus, (Lset.filter (fun l => D.Adj p l)).card) +
            (∑ q ∈ Aminus, (Lset.filter (fun l => D.Adj l q)).card) < Lset.card - d) :
    Embeds D G := by
  classical
  obtain ⟨T, hT, hO⟩ := hD
  have hdeg_eq : ∀ w : W, T.degree w =
      (Finset.univ.filter (fun z : W => D.Adj w z ∨ D.Adj z w)).card := by
    intro w
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1; ext z
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨adj_or_rev_orient hO, fun h => h.elim (hO.1 w z) (fun hz => (hO.1 z w hz).symm)⟩
  let Lset := Finset.univ.filter (fun w : W =>
    (Finset.univ.filter (fun z : W => D.Adj w z ∨ D.Adj z w)).card = 1)
  let Cset := Finset.univ.filter (fun w : W =>
    (Finset.univ.filter (fun z : W => D.Adj w z ∨ D.Adj z w)).card ≠ 1)
  let k := Lset.card
  let m := Cset.card
  have hL_iff : ∀ w : W, w ∈ Lset ↔ T.degree w = 1 := by
    intro w; simp [Lset, hdeg_eq w]
  have hC_iff : ∀ w : W, w ∈ Cset ↔ T.degree w ≠ 1 := by
    intro w; simp [Cset, hdeg_eq w]
  have hLC_sum : m + k = n := by
    have hdisj : Disjoint Cset Lset := Finset.disjoint_left.mpr fun w hwC hwL =>
      (hC_iff w).mp hwC ((hL_iff w).mp hwL)
    have hunion : Cset ∪ Lset = Finset.univ := by
      ext w; simp only [Finset.mem_union, hC_iff, hL_iff, Finset.mem_univ, iff_true]; tauto
    have hc := congrArg Finset.card hunion
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_univ, hW] at hc
    exact hc
  have hcore2' : 2 ≤ n - k := hcore2
  have hm_ge2 : 2 ≤ m := by omega
  have hk_ge_a : a ≤ k := hak
  have hr0_deg : T.degree r0 ≠ 1 := by rw [hdeg_eq]; exact hr0_core
  have hc_ne : Nonempty ({w : W | T.degree w ≠ 1} : Set W) := ⟨⟨r0, hr0_deg⟩⟩
  have hTc := core_isTree T hT hc_ne
  choose parent hparent using leaf_parent_exists T hT hc_ne
  let Dc : Digraph ({w : W | T.degree w ≠ 1} : Set W) := ⟨fun u v => D.Adj u.val v.val⟩
  have hDc : IsOrientedTree Dc :=
    ⟨T.induce ({w : W | T.degree w ≠ 1} : Set W), hTc,
     fun _ _ h => hO.1 _ _ h, fun _ _ h => hO.2 _ _ h⟩
  have hcard_core : Fintype.card ({w : W | T.degree w ≠ 1} : Set W) = m :=
    Fintype.card_of_subtype Cset (fun w => hC_iff w)
  -- Choose anchor vertex v0 in V with degree >= n - 1 in direction signOut
  have hex_v0 : ∃ v0 : V,
      (signOut = true → n - 1 ≤ (Finset.univ.filter (G.Adj v0)).card) ∧
      (signOut = false → n - 1 ≤ (Finset.univ.filter (fun u => G.Adj u v0)).card) := by
    by_cases hso : signOut = true
    · obtain ⟨v0, hv0⟩ := exists_outDeg_ge_n_sub_one hn G hV hG
      exact ⟨v0, fun _ => hv0, fun hf => by rw [hso] at hf; cases hf⟩
    · obtain ⟨v0, hv0⟩ := exists_inDeg_ge_n_sub_one hn G hV hG
      exact ⟨v0, fun ht => absurd ht hso, fun _ => hv0⟩
  obtain ⟨v0, hv0_out, hv0_in⟩ := hex_v0
  let r0_sub : ({w : W | T.degree w ≠ 1} : Set W) := ⟨r0, hr0_deg⟩
  obtain ⟨f, hf_inj, hf_r0⟩ := embeds_rooted_of_minDeg_ge m (by omega) Dc hcard_core hDc
    r0_sub G hG.1 (n - 1 - a) (by omega) hSemi v0
  let fc : ({w : W | T.degree w ≠ 1} : Set W) → V := fun w => f w
  have hfc_inj : Function.Injective fc := hf_inj
  let used : Finset V := Finset.univ.image fc
  have hused_card : used.card = m := by
    rw [Finset.card_image_of_injective _ hfc_inj, Finset.card_univ, hcard_core]
  let F : Finset V := Finset.univ \ used
  have hF_card : F.card = n + k - 2 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ used), Finset.card_univ, hV, hused_card]
    omega
  -- Leaf type and candidate choices in F
  let Lsub := ({w : W | T.degree w = 1} : Set W)
  have hLsub_card : Fintype.card Lsub = k :=
    Fintype.card_of_subtype Lset (fun w => hL_iff w)
  let isOut (l : Lsub) : Prop := D.Adj (parent l).val l.val
  let choices (l : Lsub) : Finset V :=
    if isOut l then F.filter (G.Adj (fc (parent l)))
    else F.filter (fun u => G.Adj u (fc (parent l)))
  -- Helper: split neighbors of any fc p into F and used.erase (fc p)
  have hsplit_out : ∀ p : ({w : W | T.degree w ≠ 1} : Set W),
      (F.filter (G.Adj (fc p))).card + (used.filter (G.Adj (fc p))).card =
        (Finset.univ.filter (G.Adj (fc p))).card := by
    intro p
    have hdisj : Disjoint (F.filter (G.Adj (fc p))) (used.filter (G.Adj (fc p))) :=
      Finset.disjoint_left.mpr fun u huF huU =>
        (Finset.mem_sdiff.mp (Finset.mem_filter.mp huF).1).2 (Finset.mem_filter.mp huU).1
    have hunion : F.filter (G.Adj (fc p)) ∪ used.filter (G.Adj (fc p)) =
        Finset.univ.filter (G.Adj (fc p)) := by
      ext u; simp only [Finset.mem_union, Finset.mem_filter, F, Finset.mem_sdiff, Finset.mem_univ, true_and]
      tauto
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hsplit_in : ∀ p : ({w : W | T.degree w ≠ 1} : Set W),
      (F.filter (fun u => G.Adj u (fc p))).card + (used.filter (fun u => G.Adj u (fc p))).card =
        (Finset.univ.filter (fun u => G.Adj u (fc p))).card := by
    intro p
    have hdisj : Disjoint (F.filter (fun u => G.Adj u (fc p))) (used.filter (fun u => G.Adj u (fc p))) :=
      Finset.disjoint_left.mpr fun u huF huU =>
        (Finset.mem_sdiff.mp (Finset.mem_filter.mp huF).1).2 (Finset.mem_filter.mp huU).1
    have hunion : F.filter (fun u => G.Adj u (fc p)) ∪ used.filter (fun u => G.Adj u (fc p)) =
        Finset.univ.filter (fun u => G.Adj u (fc p)) := by
      ext u; simp only [Finset.mem_union, Finset.mem_filter, F, Finset.mem_sdiff, Finset.mem_univ, true_and]
      tauto
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hused_deg : ∀ p : ({w : W | T.degree w ≠ 1} : Set W),
      (used.filter (G.Adj (fc p))).card + (used.filter (fun u => G.Adj u (fc p))).card = m - 1 := by
    intro p
    have hp_mem : fc p ∈ used := Finset.mem_image_of_mem fc (Finset.mem_univ p)
    have h := degree_sum_finset hG used (fc p) hp_mem
    rwa [hused_card] at h
  -- Verify Hall's Marriage Condition on Lsub!
  have hHall : ∀ S : Finset Lsub, S.card ≤ (S.biUnion choices).card := by
    intro S
    by_contra! hviol
    have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    have hScard_le_k : S.card ≤ k := by
      have := Finset.card_le_univ S; rwa [hLsub_card] at this
    obtain ⟨d, hd_eq⟩ : ∃ d, d = k - S.card := ⟨_, rfl⟩
    have hSkd : S.card = k - d := by omega
    have h1_le_kd : 1 ≤ k - d := by omega
    obtain ⟨U_S, hUS_eq⟩ : ∃ U, U = S.biUnion choices := ⟨_, rfl⟩
    have hUS_le : U_S.card ≤ k - d - 1 := by rw [hUS_eq]; omega
    -- 1. Every leaf l ∈ S has choices(l).card ≥ k - a, so d < a!
    obtain ⟨l0, hl0S⟩ := hSne
    have hchoices_lb : ∀ l : Lsub, k - a ≤ (choices l).card := by
      intro l
      have h1 := hused_deg (parent l)
      by_cases ho : isOut l
      · have h2 := hsplit_out (parent l)
        have h3 := (hSemi (fc (parent l))).1
        have hch : (choices l).card = (F.filter (G.Adj (fc (parent l)))).card := by
          simp only [choices, ho, ↓reduceIte]
        omega
      · have h2 := hsplit_in (parent l)
        have h3 := (hSemi (fc (parent l))).2
        have hch : (choices l).card = (F.filter (fun u => G.Adj u (fc (parent l)))).card := by
          simp only [choices, ho, ↓reduceIte]
        omega
    have hl0_le_US : (choices l0).card ≤ U_S.card := by
      rw [hUS_eq]; exact Finset.card_le_card (Finset.subset_biUnion_of_mem choices hl0S)
    have hd_lt_a : d < a := by
      have := hchoices_lb l0
      omega
    -- 2. Define Aplus and Aminus in Cset
    let Splus := S.filter (fun l => isOut l)
    let Sminus := S.filter (fun l => ¬ isOut l)
    have hS_split : Splus.card + Sminus.card = S.card := by
      have hdisjS : Disjoint Splus Sminus :=
        Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1)
      rw [← Finset.card_union_of_disjoint hdisjS]
      congr 1; ext l; simp only [Splus, Sminus, Finset.mem_union, Finset.mem_filter]; tauto
    let Csub := ({w : W | T.degree w ≠ 1} : Set W)
    let Aplus_sub : Finset Csub := Splus.image parent
    let Aminus_sub : Finset Csub := Sminus.image parent
    let embC : Csub ↪ W := ⟨Subtype.val, Subtype.val_injective⟩
    let Aplus : Finset W := Aplus_sub.map embC
    let Aminus : Finset W := Aminus_sub.map embC
    have hAp_sub : Aplus ⊆ Cset := by
      intro w hw
      obtain ⟨p, _, rfl⟩ := Finset.mem_map.mp hw
      exact (hC_iff p.val).mpr p.property
    have hAm_sub : Aminus ⊆ Cset := by
      intro w hw
      obtain ⟨p, _, rfl⟩ := Finset.mem_map.mp hw
      exact (hC_iff p.val).mpr p.property
    -- 3. Disjoint Aplus Aminus: if p ∈ both, choices(l+) ∪ choices(l-) = F, size n+k-2 ≥ k ≥ S.card!
    have hDisj_sub : Disjoint Aplus_sub Aminus_sub := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      obtain ⟨lp, hlpS, hlp_eq⟩ := Finset.mem_image.mp hp1
      obtain ⟨lm, hlmS, hlm_eq⟩ := Finset.mem_image.mp hp2
      have hlp_in : lp ∈ S := (Finset.mem_filter.mp hlpS).1
      have hlp_out : isOut lp := (Finset.mem_filter.mp hlpS).2
      have hlm_in : lm ∈ S := (Finset.mem_filter.mp hlmS).1
      have hlm_nout : ¬ isOut lm := (Finset.mem_filter.mp hlmS).2
      have hF_sub : F ⊆ U_S := by
        rw [hUS_eq]
        intro z hzF
        have hzne : z ≠ fc p := fun heq =>
          (Finset.mem_sdiff.mp hzF).2 (heq ▸ Finset.mem_image_of_mem fc (Finset.mem_univ p))
        rcases adj_or_rev_tourn hG hzne.symm with h1 | h2
        · apply Finset.subset_biUnion_of_mem choices hlp_in
          simp only [choices, hlp_out, ↓reduceIte, hlp_eq, Finset.mem_filter]
          exact ⟨hzF, h1⟩
        · apply Finset.subset_biUnion_of_mem choices hlm_in
          simp only [choices, hlm_nout, ↓reduceIte, hlm_eq, Finset.mem_filter]
          exact ⟨hzF, h2⟩
      have hF_le := Finset.card_le_card hF_sub
      omega
    have hDisj : Disjoint Aplus Aminus := Finset.disjoint_map embC |>.mpr hDisj_sub
    -- 4. Pinned r0 exclusion
    have hr0_not_Ap : signOut = true → r0 ∉ Aplus := by
      intro hso hr0mem
      obtain ⟨p, hp, hpeq⟩ := Finset.mem_map.mp hr0mem
      have hpr0 : p = r0_sub := Subtype.ext hpeq
      subst hpr0
      obtain ⟨lp, hlp, hlp_par⟩ := Finset.mem_image.mp hp
      have hlpS : lp ∈ S := (Finset.mem_filter.mp hlp).1
      have hlpOut : isOut lp := (Finset.mem_filter.mp hlp).2
      have hfc_r0 : fc r0_sub = v0 := hf_r0
      have hv0_deg := hv0_out hso
      have h1 := hsplit_out r0_sub
      have h2 := hused_deg r0_sub
      rw [hfc_r0] at h1 h2
      have hch_eq : (choices lp).card = (F.filter (G.Adj v0)).card := by
        simp only [choices, hlpOut, ↓reduceIte, hlp_par, hfc_r0]
      have hle_US : (choices lp).card ≤ U_S.card := by
        rw [hUS_eq]; exact Finset.card_le_card (Finset.subset_biUnion_of_mem choices hlpS)
      omega
    have hr0_not_Am : signOut = false → r0 ∉ Aminus := by
      intro hso hr0mem
      obtain ⟨p, hp, hpeq⟩ := Finset.mem_map.mp hr0mem
      have hpr0 : p = r0_sub := Subtype.ext hpeq
      subst hpr0
      obtain ⟨lm, hlm, hlm_par⟩ := Finset.mem_image.mp hp
      have hlmS : lm ∈ S := (Finset.mem_filter.mp hlm).1
      have hlmNout : ¬ isOut lm := (Finset.mem_filter.mp hlm).2
      have hfc_r0 : fc r0_sub = v0 := hf_r0
      have hv0_deg := hv0_in hso
      have h1 := hsplit_in r0_sub
      have h2 := hused_deg r0_sub
      rw [hfc_r0] at h1 h2
      have hch_eq : (choices lm).card = (F.filter (fun u => G.Adj u v0)).card := by
        simp only [choices, hlmNout, ↓reduceIte, hlm_par, hfc_r0]
      have hle_US : (choices lm).card ≤ U_S.card := by
        rw [hUS_eq]; exact Finset.card_le_card (Finset.subset_biUnion_of_mem choices hlmS)
      omega
    -- 5. Key bound: for every p ∈ Aplus_sub, |N^-_G(fc p) ∩ used| ≤ a - d - 1,
    --    and for every q ∈ Aminus_sub, |N^+_G(fc q) ∩ used| ≤ a - d - 1!
    have hin_used_le : ∀ p ∈ Aplus_sub,
        (used.filter (fun u => G.Adj u (fc p))).card ≤ a - d - 1 := by
      intro p hp
      obtain ⟨lp, hlp, hlp_par⟩ := Finset.mem_image.mp hp
      have hlpS : lp ∈ S := (Finset.mem_filter.mp hlp).1
      have hlpOut : isOut lp := (Finset.mem_filter.mp hlp).2
      have hle_US : (choices lp).card ≤ U_S.card := by
        rw [hUS_eq]; exact Finset.card_le_card (Finset.subset_biUnion_of_mem choices hlpS)
      have hch_eq : (choices lp).card = (F.filter (G.Adj (fc p))).card := by
        simp only [choices, hlpOut, ↓reduceIte, hlp_par]
      have h1 := hsplit_out p
      have h2 := hused_deg p
      have h3 := (hSemi (fc p)).1
      omega
    have hout_used_le : ∀ q ∈ Aminus_sub,
        (used.filter (G.Adj (fc q))).card ≤ a - d - 1 := by
      intro q hq
      obtain ⟨lm, hlm, hlm_par⟩ := Finset.mem_image.mp hq
      have hlmS : lm ∈ S := (Finset.mem_filter.mp hlm).1
      have hlmNout : ¬ isOut lm := (Finset.mem_filter.mp hlm).2
      have hle_US : (choices lm).card ≤ U_S.card := by
        rw [hUS_eq]; exact Finset.card_le_card (Finset.subset_biUnion_of_mem choices hlmS)
      have hch_eq : (choices lm).card = (F.filter (fun u => G.Adj u (fc q))).card := by
        simp only [choices, hlmNout, ↓reduceIte, hlm_par]
      have h1 := hsplit_in q
      have h2 := hused_deg q
      have h3 := (hSemi (fc q)).2
      omega
    -- 6. Helper injection map from Cset to V
    let fcW : W → V := fun q => if hq : T.degree q ≠ 1 then fc ⟨q, hq⟩ else v0
    have hfcW_eq : ∀ (q : W) (hq : T.degree q ≠ 1), fcW q = fc ⟨q, hq⟩ :=
      fun q hq => dif_pos hq
    have hfcW_inj : ∀ q1 ∈ Cset, ∀ q2 ∈ Cset, fcW q1 = fcW q2 → q1 = q2 := by
      intro q1 hq1 q2 hq2 heq
      have h1 : T.degree q1 ≠ 1 := (hC_iff q1).mp hq1
      have h2 : T.degree q2 ≠ 1 := (hC_iff q2).mp hq2
      rw [hfcW_eq q1 h1, hfcW_eq q2 h2] at heq
      exact congrArg Subtype.val (hfc_inj heq)
    -- Individual core degree bounds
    have hCoreIn_le : ∀ w ∈ Aplus, (Cset.filter (fun q => D.Adj q w)).card ≤ a - d - 1 := by
      intro w hw
      obtain ⟨p, hp, rfl⟩ := Finset.mem_map.mp hw
      have hle := hin_used_le p hp
      have hinj_map : (Cset.filter (fun q => D.Adj q p.val)).card ≤
          (used.filter (fun u => G.Adj u (fc p))).card := by
        refine Finset.card_le_card_of_injOn fcW ?_ ?_
        · intro q hq
          rw [Finset.mem_coe, Finset.mem_filter] at hq ⊢
          have hqC : T.degree q ≠ 1 := (hC_iff q).mp hq.1
          let q_sub : Csub := ⟨q, hqC⟩
          rw [hfcW_eq q hqC]
          exact ⟨Finset.mem_image_of_mem fc (Finset.mem_univ q_sub),
            f.map_adj' (u := q_sub) (v := p) hq.2⟩
        · intro q1 hq1 q2 hq2 heq
          rw [Finset.mem_coe, Finset.mem_filter] at hq1 hq2
          exact hfcW_inj q1 hq1.1 q2 hq2.1 heq
      exact hinj_map.trans hle
    have hCoreOut_le : ∀ w ∈ Aminus, (Cset.filter (fun p => D.Adj w p)).card ≤ a - d - 1 := by
      intro w hw
      obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp hw
      have hle := hout_used_le q hq
      have hinj_map : (Cset.filter (fun p => D.Adj q.val p)).card ≤
          (used.filter (G.Adj (fc q))).card := by
        refine Finset.card_le_card_of_injOn fcW ?_ ?_
        · intro p hp
          rw [Finset.mem_coe, Finset.mem_filter] at hp ⊢
          have hpC : T.degree p ≠ 1 := (hC_iff p).mp hp.1
          let p_sub : Csub := ⟨p, hpC⟩
          rw [hfcW_eq p hpC]
          exact ⟨Finset.mem_image_of_mem fc (Finset.mem_univ p_sub),
            f.map_adj' (u := q) (v := p_sub) hp.2⟩
        · intro p1 hp1 p2 hp2 heq
          rw [Finset.mem_coe, Finset.mem_filter] at hp1 hp2
          exact hfcW_inj p1 hp1.1 p2 hp2.1 heq
      exact hinj_map.trans hle
    -- 7. Master Tournament + Core-Edge Sum Inequality for Aplus
    have hMaster_Ap :
        Aplus.card * (Aplus.card - 1) +
          2 * (∑ p ∈ Aplus, ((Cset \ Aplus).filter (fun q => D.Adj q p)).card) ≤
          2 * Aplus.card * (a - d - 1) := by
      let Pplus : Finset V := Aplus_sub.image fc
      have hPp_card : Pplus.card = Aplus.card := by
        rw [Finset.card_image_of_injective _ hfc_inj, Finset.card_map]
      have hpt : ∀ p ∈ Aplus_sub,
          (Pplus.filter (fun u => G.Adj u (fc p))).card +
            ((Cset \ Aplus).filter (fun q => D.Adj q p.val)).card ≤
            (used.filter (fun u => G.Adj u (fc p))).card := by
        intro p hp
        have hPp_sub_used : Pplus ⊆ used :=
          Finset.image_subset_image (Finset.subset_univ Aplus_sub)
        have hdisj : Disjoint (Pplus.filter (fun u => G.Adj u (fc p)))
            ((used \ Pplus).filter (fun u => G.Adj u (fc p))) :=
          Finset.disjoint_left.mpr fun u hu1 hu2 =>
            (Finset.mem_sdiff.mp (Finset.mem_filter.mp hu2).1).2 (Finset.mem_filter.mp hu1).1
        have hunion : Pplus.filter (fun u => G.Adj u (fc p)) ∪
            (used \ Pplus).filter (fun u => G.Adj u (fc p)) =
            used.filter (fun u => G.Adj u (fc p)) := by
          ext u; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff]
          constructor
          · rintro (⟨h1, h2⟩ | ⟨⟨h1, _⟩, h2⟩)
            · exact ⟨hPp_sub_used h1, h2⟩
            · exact ⟨h1, h2⟩
          · rintro ⟨h1, h2⟩; by_cases hP : u ∈ Pplus <;> tauto
        have hcard_eq : (Pplus.filter (fun u => G.Adj u (fc p))).card +
            ((used \ Pplus).filter (fun u => G.Adj u (fc p))).card =
            (used.filter (fun u => G.Adj u (fc p))).card := by
          rw [← Finset.card_union_of_disjoint hdisj, hunion]
        have hext_le : ((Cset \ Aplus).filter (fun q => D.Adj q p.val)).card ≤
            ((used \ Pplus).filter (fun u => G.Adj u (fc p))).card := by
          refine Finset.card_le_card_of_injOn fcW ?_ ?_
          · intro q hq
            rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_sdiff] at hq
            rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_sdiff]
            have hqC : T.degree q ≠ 1 := (hC_iff q).mp hq.1.1
            let q_sub : Csub := ⟨q, hqC⟩
            rw [hfcW_eq q hqC]
            refine ⟨⟨Finset.mem_image_of_mem fc (Finset.mem_univ q_sub), ?_⟩,
              f.map_adj' (u := q_sub) (v := p) hq.2⟩
            intro hmemP
            obtain ⟨q', hq'Ap, hfc_eq⟩ := Finset.mem_image.mp hmemP
            have hqq' : q_sub = q' := hfc_inj hfc_eq.symm
            apply hq.1.2
            exact Finset.mem_map.mpr ⟨q', hq'Ap, (congrArg Subtype.val hqq').symm⟩
          · intro q1 hq1 q2 hq2 heq
            rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_sdiff] at hq1 hq2
            exact hfcW_inj q1 hq1.1.1 q2 hq2.1.1 heq
        omega
      have hsum1 : ∑ p ∈ Aplus_sub,
          ((Pplus.filter (fun u => G.Adj u (fc p))).card +
            ((Cset \ Aplus).filter (fun q => D.Adj q p.val)).card) ≤
          ∑ p ∈ Aplus_sub, (a - d - 1) :=
        Finset.sum_le_sum fun p hp => (hpt p hp).trans (hin_used_le p hp)
      rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul] at hsum1
      have hsumP : ∑ p ∈ Aplus_sub, (Pplus.filter (fun u => G.Adj u (fc p))).card =
          ∑ v ∈ Pplus, (Pplus.filter (fun u => G.Adj u v)).card :=
        (Finset.sum_image (f := fun v => (Pplus.filter (fun u => G.Adj u v)).card)
          (fun a _ b _ h => hfc_inj h)).symm
      have hsumExt : ∑ p ∈ Aplus_sub, ((Cset \ Aplus).filter (fun q => D.Adj q p.val)).card =
          ∑ w ∈ Aplus, ((Cset \ Aplus).filter (fun q => D.Adj q w)).card :=
        (Finset.sum_map Aplus_sub embC
          (fun w => ((Cset \ Aplus).filter (fun q => D.Adj q w)).card)).symm
      have h2P := two_mul_sum_inDeg_finset hG Pplus
      have hAp_cnt : Aplus_sub.card = Aplus.card := (Finset.card_map embC).symm
      rw [hsumP, hsumExt, hAp_cnt] at hsum1
      rw [hPp_card] at h2P
      have hmul_assoc1 : 2 * (Aplus.card * (a - d - 1)) = 2 * Aplus.card * (a - d - 1) := by ring
      omega
    -- 8. Master Tournament + Core-Edge Sum Inequality for Aminus
    have hMaster_Am :
        Aminus.card * (Aminus.card - 1) +
          2 * (∑ q ∈ Aminus, ((Cset \ Aminus).filter (fun p => D.Adj q p)).card) ≤
          2 * Aminus.card * (a - d - 1) := by
      let Pminus : Finset V := Aminus_sub.image fc
      have hPm_card : Pminus.card = Aminus.card := by
        rw [Finset.card_image_of_injective _ hfc_inj, Finset.card_map]
      have hqt : ∀ q ∈ Aminus_sub,
          (Pminus.filter (G.Adj (fc q))).card +
            ((Cset \ Aminus).filter (fun p => D.Adj q.val p)).card ≤
            (used.filter (G.Adj (fc q))).card := by
        intro q hq
        have hPm_sub_used : Pminus ⊆ used :=
          Finset.image_subset_image (Finset.subset_univ Aminus_sub)
        have hdisj : Disjoint (Pminus.filter (G.Adj (fc q)))
            ((used \ Pminus).filter (G.Adj (fc q))) :=
          Finset.disjoint_left.mpr fun u hu1 hu2 =>
            (Finset.mem_sdiff.mp (Finset.mem_filter.mp hu2).1).2 (Finset.mem_filter.mp hu1).1
        have hunion : Pminus.filter (G.Adj (fc q)) ∪
            (used \ Pminus).filter (G.Adj (fc q)) =
            used.filter (G.Adj (fc q)) := by
          ext u; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff]
          constructor
          · rintro (⟨h1, h2⟩ | ⟨⟨h1, _⟩, h2⟩)
            · exact ⟨hPm_sub_used h1, h2⟩
            · exact ⟨h1, h2⟩
          · rintro ⟨h1, h2⟩; by_cases hP : u ∈ Pminus <;> tauto
        have hcard_eq : (Pminus.filter (G.Adj (fc q))).card +
            ((used \ Pminus).filter (G.Adj (fc q))).card =
            (used.filter (G.Adj (fc q))).card := by
          rw [← Finset.card_union_of_disjoint hdisj, hunion]
        have hext_le : ((Cset \ Aminus).filter (fun p => D.Adj q.val p)).card ≤
            ((used \ Pminus).filter (G.Adj (fc q))).card := by
          refine Finset.card_le_card_of_injOn fcW ?_ ?_
          · intro p hp
            rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_sdiff] at hp
            rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_sdiff]
            have hpC : T.degree p ≠ 1 := (hC_iff p).mp hp.1.1
            let p_sub : Csub := ⟨p, hpC⟩
            rw [hfcW_eq p hpC]
            refine ⟨⟨Finset.mem_image_of_mem fc (Finset.mem_univ p_sub), ?_⟩,
              f.map_adj' (u := q) (v := p_sub) hp.2⟩
            intro hmemP
            obtain ⟨p', hp'Am, hfc_eq⟩ := Finset.mem_image.mp hmemP
            have hpp' : p_sub = p' := hfc_inj hfc_eq.symm
            apply hp.1.2
            exact Finset.mem_map.mpr ⟨p', hp'Am, (congrArg Subtype.val hpp').symm⟩
          · intro p1 hp1 p2 hp2 heq
            rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_sdiff] at hp1 hp2
            exact hfcW_inj p1 hp1.1.1 p2 hp2.1.1 heq
        omega
      have hsum1 : ∑ q ∈ Aminus_sub,
          ((Pminus.filter (G.Adj (fc q))).card +
            ((Cset \ Aminus).filter (fun p => D.Adj q.val p)).card) ≤
          ∑ q ∈ Aminus_sub, (a - d - 1) :=
        Finset.sum_le_sum fun q hq => (hqt q hq).trans (hout_used_le q hq)
      rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul] at hsum1
      have hsumP : ∑ q ∈ Aminus_sub, (Pminus.filter (G.Adj (fc q))).card =
          ∑ v ∈ Pminus, (Pminus.filter (G.Adj v)).card :=
        (Finset.sum_image (f := fun v => (Pminus.filter (G.Adj v)).card)
          (fun a _ b _ h => hfc_inj h)).symm
      have hsumExt : ∑ q ∈ Aminus_sub, ((Cset \ Aminus).filter (fun p => D.Adj q.val p)).card =
          ∑ w ∈ Aminus, ((Cset \ Aminus).filter (fun p => D.Adj w p)).card :=
        (Finset.sum_map Aminus_sub embC
          (fun w => ((Cset \ Aminus).filter (fun p => D.Adj w p)).card)).symm
      have h2P := two_mul_sum_outDeg_finset hG Pminus
      have hAm_cnt : Aminus_sub.card = Aminus.card := (Finset.card_map embC).symm
      rw [hsumP, hsumExt, hAm_cnt] at hsum1
      rw [hPm_card] at h2P
      have hmul_assoc2 : 2 * (Aminus.card * (a - d - 1)) = 2 * Aminus.card * (a - d - 1) := by ring
      omega
    -- 9. Bound Splus.card and Sminus.card by leaf counts of Aplus and Aminus!
    let embL : Lsub ↪ W := ⟨Subtype.val, Subtype.val_injective⟩
    have hSp_le : Splus.card ≤ ∑ p ∈ Aplus, (Lset.filter (fun l => D.Adj p l)).card := by
      rw [← Finset.card_map embL]
      have hsubL : Splus.map embL ⊆ Aplus.biUnion (fun p => Lset.filter (fun l => D.Adj p l)) := by
        intro w hw
        obtain ⟨l, hlSp, rfl⟩ := Finset.mem_map.mp hw
        have hlOut : isOut l := (Finset.mem_filter.mp hlSp).2
        refine Finset.mem_biUnion.mpr ⟨(parent l).val, ?_, ?_⟩
        · exact Finset.mem_map.mpr ⟨parent l, Finset.mem_image_of_mem parent hlSp, rfl⟩
        · exact Finset.mem_filter.mpr ⟨(hL_iff l.val).mpr l.property, hlOut⟩
      exact (Finset.card_le_card hsubL).trans Finset.card_biUnion_le
    have hSm_le : Sminus.card ≤ ∑ q ∈ Aminus, (Lset.filter (fun l => D.Adj l q)).card := by
      rw [← Finset.card_map embL]
      have hsubL : Sminus.map embL ⊆ Aminus.biUnion (fun q => Lset.filter (fun l => D.Adj l q)) := by
        intro w hw
        obtain ⟨l, hlSm, rfl⟩ := Finset.mem_map.mp hw
        have hlNout : ¬ isOut l := (Finset.mem_filter.mp hlSm).2
        have hlIn : D.Adj l.val (parent l).val := by
          rcases adj_or_rev_orient hO (hparent l) with h1 | h2
          · exact h1
          · exact absurd h2 hlNout
        refine Finset.mem_biUnion.mpr ⟨(parent l).val, ?_, ?_⟩
        · exact Finset.mem_map.mpr ⟨parent l, Finset.mem_image_of_mem parent hlSm, rfl⟩
        · exact Finset.mem_filter.mpr ⟨(hL_iff l.val).mpr l.property, hlIn⟩
      exact (Finset.card_le_card hsubL).trans Finset.card_biUnion_le
    -- 10. Contradict hNoObs!
    have hlt_obs := hNoObs d hd_lt_a h1_le_kd Aplus Aminus hAp_sub hAm_sub hDisj
      hr0_not_Ap hr0_not_Am hCoreIn_le hCoreOut_le hMaster_Ap hMaster_Am
    change (∑ p ∈ Aplus, (Lset.filter (fun l => D.Adj p l)).card) +
      (∑ q ∈ Aminus, (Lset.filter (fun l => D.Adj l q)).card) < k - d at hlt_obs
    omega
  -- Apply Hall's Marriage Theorem!
  obtain ⟨gL, hgL_inj, hgL_mem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_exists_injective choices).mp hHall
  have hgL_F : ∀ l : Lsub, gL l ∉ used := by
    intro l
    have h := hgL_mem l
    by_cases ho : isOut l
    · simp only [choices, ho, ↓reduceIte, Finset.mem_filter, F, Finset.mem_sdiff] at h
      exact h.1.2
    · simp only [choices, ho, ↓reduceIte, Finset.mem_filter, F, Finset.mem_sdiff] at h
      exact h.1.2
  have hgL_out : ∀ l : Lsub, isOut l → G.Adj (fc (parent l)) (gL l) := by
    intro l ho
    have h := hgL_mem l
    simp only [choices, ho, ↓reduceIte, Finset.mem_filter] at h
    exact h.2
  have hgL_in : ∀ l : Lsub, D.Adj l.val (parent l).val → G.Adj (gL l) (fc (parent l)) := by
    intro l hin
    have hno : ¬ isOut l := (hO.2 _ _ (hparent l)).mp hin
    have h := hgL_mem l
    simp only [choices, hno, ↓reduceIte, Finset.mem_filter] at h
    exact h.2
  -- Glue core embedding fc and leaf matching gL!
  let g : W → V := fun w => if hw : T.degree w = 1 then gL ⟨w, hw⟩ else fc ⟨w, hw⟩
  refine ⟨⟨g, ?_⟩, ?_⟩
  · intro x y hxy
    by_cases hx : T.degree x = 1 <;> by_cases hy : T.degree y = 1
    · exact (no_adjacent_leaves T hT hc_ne (a := ⟨x, hx⟩) (b := ⟨y, hy⟩) (hO.1 _ _ hxy)).elim
    · let l : Lsub := ⟨x, hx⟩
      have e : y = (parent l).val := unique_neighbor T hx (hO.1 _ _ hxy) (hparent l)
      have e' : (⟨y, hy⟩ : ({w : W | T.degree w ≠ 1} : Set W)) = parent l := Subtype.ext e
      have h' : D.Adj l.val (parent l).val := e ▸ hxy
      simp only [g, hx, hy, ↓reduceDIte, e']
      exact hgL_in l h'
    · let l : Lsub := ⟨y, hy⟩
      have e : x = (parent l).val := unique_neighbor T hy (hO.1 _ _ hxy).symm (hparent l)
      have e' : (⟨x, hx⟩ : ({w : W | T.degree w ≠ 1} : Set W)) = parent l := Subtype.ext e
      have h' : isOut l := by change D.Adj (parent l).val y; rwa [← e]
      simp only [g, hx, hy, ↓reduceDIte, e']
      exact hgL_out l h'
    · simp only [g, hx, hy, ↓reduceDIte]
      exact f.map_adj' (u := ⟨x, hx⟩) (v := ⟨y, hy⟩) hxy
  · intro x y hEq
    change g x = g y at hEq
    by_cases hx : T.degree x = 1 <;> by_cases hy : T.degree y = 1
    · simp only [g, hx, hy, ↓reduceDIte] at hEq
      exact congrArg Subtype.val (hgL_inj hEq)
    · simp only [g, hx, hy, ↓reduceDIte] at hEq
      let y_sub : ({w : W | T.degree w ≠ 1} : Set W) := ⟨y, hy⟩
      exact (hgL_F ⟨x, hx⟩ (hEq ▸ Finset.mem_image_of_mem fc (Finset.mem_univ y_sub))).elim
    · simp only [g, hx, hy, ↓reduceDIte] at hEq
      let x_sub : ({w : W | T.degree w ≠ 1} : Set W) := ⟨x, hx⟩
      exact (hgL_F ⟨y, hy⟩ (hEq.symm ▸ Finset.mem_image_of_mem fc (Finset.mem_univ x_sub))).elim
    · simp only [g, hx, hy, ↓reduceDIte] at hEq
      exact congrArg Subtype.val (hfc_inj hEq)


-- ============================================================================
-- SECTION 2: Unconditional Theorems on the `[n - 4, n + 1]` Band (`α = 3`)
-- ============================================================================

private lemma leaf_partition_sum {n : ℕ}
    {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj]
    (hW : Fintype.card W = n) (hD : IsOrientedTree D)
    (hcore2 : 2 ≤ n - (Finset.univ.filter (fun w : W =>
      (Finset.univ.filter (fun z : W => D.Adj w z ∨ D.Adj z w)).card = 1)).card) :
    let Lset := Finset.univ.filter (fun w : W =>
      (Finset.univ.filter (fun z : W => D.Adj w z ∨ D.Adj z w)).card = 1)
    let Cset := Finset.univ.filter (fun w : W =>
      (Finset.univ.filter (fun z : W => D.Adj w z ∨ D.Adj z w)).card ≠ 1)
    Lset.card = ∑ p ∈ Cset, ((Lset.filter (fun l => D.Adj p l)).card +
                             (Lset.filter (fun l => D.Adj l p)).card) := by
  classical
  dsimp only
  obtain ⟨T, hT, hO⟩ := hD
  have hdeg_eq : ∀ w : W, T.degree w =
      (Finset.univ.filter (fun z : W => D.Adj w z ∨ D.Adj z w)).card := by
    intro w
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1; ext z
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨adj_or_rev_orient hO, fun h => h.elim (hO.1 w z) (fun hz => (hO.1 z w hz).symm)⟩
  let Lset := Finset.univ.filter (fun w : W =>
    (Finset.univ.filter (fun z : W => D.Adj w z ∨ D.Adj z w)).card = 1)
  let Cset := Finset.univ.filter (fun w : W =>
    (Finset.univ.filter (fun z : W => D.Adj w z ∨ D.Adj z w)).card ≠ 1)
  have hL_iff : ∀ w : W, w ∈ Lset ↔ T.degree w = 1 := fun w => by simp [Lset, hdeg_eq w]
  have hC_iff : ∀ w : W, w ∈ Cset ↔ T.degree w ≠ 1 := fun w => by simp [Cset, hdeg_eq w]
  have hLC_sum : Cset.card + Lset.card = n := by
    have hdisj : Disjoint Cset Lset := Finset.disjoint_left.mpr fun w hwC hwL =>
      (hC_iff w).mp hwC ((hL_iff w).mp hwL)
    have hunion : Cset ∪ Lset = Finset.univ := by
      ext w; simp only [Finset.mem_union, hC_iff, hL_iff, Finset.mem_univ, iff_true]; tauto
    have hc := congrArg Finset.card hunion
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_univ, hW] at hc
    exact hc
  have hC_pos : 0 < Cset.card := by change 2 ≤ n - Lset.card at hcore2; omega
  obtain ⟨c0, hc0⟩ := Finset.card_pos.mp hC_pos
  have hc_ne : Nonempty ({w : W | T.degree w ≠ 1} : Set W) := ⟨⟨c0, (hC_iff c0).mp hc0⟩⟩
  have hbiU : Lset = Cset.biUnion (fun p => Lset.filter (fun l => D.Adj p l ∨ D.Adj l p)) := by
    ext l
    simp only [Finset.mem_biUnion, Finset.mem_filter]
    constructor
    · intro hlL
      have hldeg : T.degree l = 1 := (hL_iff l).mp hlL
      obtain ⟨p, hp⟩ := leaf_parent_exists T hT hc_ne ⟨l, hldeg⟩
      refine ⟨p.val, (hC_iff p.val).mpr p.property, hlL, ?_⟩
      rcases adj_or_rev_orient hO hp with h1 | h2
      · exact Or.inr h1
      · exact Or.inl h2
    · rintro ⟨_, _, hlL, _⟩; exact hlL
  have hpw : (Cset : Set W).PairwiseDisjoint
      (fun p => Lset.filter (fun l => D.Adj p l ∨ D.Adj l p)) := by
    intro p1 _ p2 _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro l hl1 hl2
    simp only [Finset.mem_filter] at hl1 hl2
    have hldeg : T.degree l = 1 := (hL_iff l).mp hl1.1
    have hT1 : T.Adj l p1 := hl1.2.elim (fun h => (hO.1 p1 l h).symm) (hO.1 l p1)
    have hT2 : T.Adj l p2 := hl2.2.elim (fun h => (hO.1 p2 l h).symm) (hO.1 l p2)
    exact hne (unique_neighbor T hldeg hT1 hT2)
  have hcard_biU := congrArg Finset.card hbiU
  rw [Finset.card_biUnion hpw] at hcard_biU
  rw [hcard_biU]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hdisj_dir : Disjoint (Lset.filter (fun l => D.Adj p l))
      (Lset.filter (fun l => D.Adj l p)) :=
    Finset.disjoint_left.mpr fun l h1 h2 => by
      have hpl := (Finset.mem_filter.mp h1).2
      have hlp := (Finset.mem_filter.mp h2).2
      exact ((hO.2 p l (hO.1 p l hpl)).mp hpl) hlp
  have hun_dir : Lset.filter (fun l => D.Adj p l ∨ D.Adj l p) =
      Lset.filter (fun l => D.Adj p l) ∪ Lset.filter (fun l => D.Adj l p) := by
    ext l; simp only [Finset.mem_union, Finset.mem_filter]; tauto
  rw [hun_dir, Finset.card_union_of_disjoint hdisj_dir]

private lemma disjoint_omission_out {α : Type*} [DecidableEq α]
    (C Aplus Aminus : Finset α) (kp km : α → ℕ)
    (hAp : Aplus ⊆ C) (hAm : Aminus ⊆ C) (hDisj : Disjoint Aplus Aminus)
    {r0 : α} (hr0C : r0 ∈ C) (hr0_not : r0 ∉ Aplus) :
    (∑ p ∈ Aplus, kp p) + (∑ q ∈ Aminus, km q) + kp r0 +
      (∑ p ∈ C.erase r0, min (kp p) (km p)) ≤ ∑ p ∈ C, (kp p + km p) := by
  have hAp_sum : ∑ p ∈ Aplus, kp p = ∑ p ∈ C, (if p ∈ Aplus then kp p else 0) := by
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hAp]
  have hAm_sum : ∑ q ∈ Aminus, km q = ∑ p ∈ C, (if p ∈ Aminus then km p else 0) := by
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hAm]
  rw [hAp_sum, hAm_sum, ← Finset.sum_add_distrib]
  rw [← Finset.add_sum_erase _ _ hr0C]
  rw [← Finset.add_sum_erase C (fun p => kp p + km p) hr0C]
  have hr0_term : (if r0 ∈ Aplus then kp r0 else 0) + (if r0 ∈ Aminus then km r0 else 0) + kp r0 ≤
      kp r0 + km r0 := by
    simp only [hr0_not, ↓reduceIte, zero_add]
    split_ifs <;> omega
  have her_le : ∑ p ∈ C.erase r0,
      ((if p ∈ Aplus then kp p else 0) + (if p ∈ Aminus then km p else 0) + min (kp p) (km p)) ≤
      ∑ p ∈ C.erase r0, (kp p + km p) := by
    refine Finset.sum_le_sum fun p _ => ?_
    have hnotboth : ¬ (p ∈ Aplus ∧ p ∈ Aminus) :=
      fun ⟨h1, h2⟩ => Finset.disjoint_left.mp hDisj h1 h2
    by_cases h1 : p ∈ Aplus <;> by_cases h2 : p ∈ Aminus
    · exact absurd ⟨h1, h2⟩ hnotboth
    · simp only [h1, h2, ↓reduceIte]; omega
    · simp only [h1, h2, ↓reduceIte]; omega
    · simp only [h1, h2, ↓reduceIte]; omega
  rw [Finset.sum_add_distrib] at her_le
  omega

private lemma disjoint_omission_in {α : Type*} [DecidableEq α]
    (C Aplus Aminus : Finset α) (kp km : α → ℕ)
    (hAp : Aplus ⊆ C) (hAm : Aminus ⊆ C) (hDisj : Disjoint Aplus Aminus)
    {r0 : α} (hr0C : r0 ∈ C) (hr0_not : r0 ∉ Aminus) :
    (∑ p ∈ Aplus, kp p) + (∑ q ∈ Aminus, km q) + km r0 +
      (∑ p ∈ C.erase r0, min (kp p) (km p)) ≤ ∑ p ∈ C, (kp p + km p) := by
  have h := disjoint_omission_out C Aminus Aplus km kp hAm hAp hDisj.symm hr0C hr0_not
  have hmin_comm : ∑ p ∈ C.erase r0, min (km p) (kp p) = ∑ p ∈ C.erase r0, min (kp p) (km p) :=
    Finset.sum_congr rfl fun p _ => Nat.min_comm _ _
  have hadd_comm : ∑ p ∈ C, (km p + kp p) = ∑ p ∈ C, (kp p + km p) :=
    Finset.sum_congr rfl fun p _ => Nat.add_comm _ _
  rw [hmin_comm, hadd_comm] at h
  omega

private lemma card_le_one_of_master_zero {m e : ℕ} (h : m * (m - 1) + 2 * e ≤ 2 * m * (3 - 2 - 1)) : m ≤ 1 := by
  by_contra hgt
  have h2 : 2 ≤ m := by omega
  have hmul : 2 ≤ m * (m - 1) :=
    Nat.le_trans (by decide : 2 ≤ 2 * 1) (Nat.mul_le_mul h2 (by omega))
  omega

private lemma card_le_three_of_master_one {m e : ℕ}
    (h : m * (m - 1) + 2 * e ≤ 2 * m * (3 - 1 - 1)) : m ≤ 3 := by
  by_contra hgt
  have h4 : 4 ≤ m := by omega
  have hmul : 3 * m ≤ m * (m - 1) := by
    calc 3 * m = m * 3 := Nat.mul_comm 3 m
      _ ≤ m * (m - 1) := Nat.mul_le_mul_left m (by omega)
  omega

private lemma card_le_one_of_all_eq {α : Type*} [DecidableEq α] (s : Finset α)
    (h : ∀ a ∈ s, ∀ b ∈ s, a = b) : s.card ≤ 1 := by
  by_contra hgt
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
  have her : 0 < (s.erase a).card := by rw [Finset.card_erase_of_mem ha]; omega
  obtain ⟨b, hb⟩ := Finset.card_pos.mp her
  exact Finset.ne_of_mem_erase hb (h b (Finset.mem_of_mem_erase hb) a ha)

private lemma eq_of_subset_of_card_ge {α : Type*} [DecidableEq α] {s t : Finset α}
    (hsub : s ⊆ t) (hcard : t.card ≤ s.card) : s = t := by
  ext x
  refine ⟨fun hx => hsub hx, fun hx => ?_⟩
  by_contra hxns
  have hpos : 0 < (t \ s).card := Finset.card_pos.mpr ⟨x, Finset.mem_sdiff.mpr ⟨hx, hxns⟩⟩
  rw [Finset.card_sdiff_of_subset hsub] at hpos
  omega

private lemma exists_ne_of_two_le_card {α : Type*} [DecidableEq α] {s : Finset α}
    (h : 2 ≤ s.card) : ∃ a ∈ s, ∃ b ∈ s, a ≠ b := by
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
  have her : 0 < (s.erase a).card := by rw [Finset.card_erase_of_mem ha]; omega
  obtain ⟨b, hb⟩ := Finset.card_pos.mp her
  exact ⟨a, ha, b, Finset.mem_of_mem_erase hb, (Finset.ne_of_mem_erase hb).symm⟩

private lemma leaf_ext_candidates_ge_two {m' d : ℕ} (hm' : 1 ≤ m') (hmd : m' + 1 ≤ d)
    {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]
    (hirr : ∀ v : V, ¬ G.Adj v v)
    (hdeg : ∀ v : V, d ≤ (Finset.univ.filter (fun u : V => G.Adj v u)).card ∧
                     d ≤ (Finset.univ.filter (fun u : V => G.Adj u v)).card)
    (img : Finset V) (himg : img.card = m') (vp : V) (hvp : vp ∈ img) (isOut : Bool) :
    ∃ cand : Finset V, 2 ≤ cand.card ∧
      ∀ z ∈ cand, z ∉ img ∧
        (isOut = true → G.Adj vp z) ∧ (isOut = false → G.Adj z vp) := by
  by_cases ho : isOut = true
  · refine ⟨(Finset.univ.filter (fun u : V => G.Adj vp u)) \ img, ?_, ?_⟩
    · have hsub : (Finset.univ.filter (fun u : V => G.Adj vp u)) \ (img.erase vp) ⊆
          (Finset.univ.filter (fun u : V => G.Adj vp u)) \ img := by
        intro u hu
        simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_erase] at hu ⊢
        refine ⟨hu.1, fun huimg => hu.2 ⟨?_, huimg⟩⟩
        intro heq; exact hirr u (heq ▸ hu.1)
      have hc1 := Finset.card_le_card hsub
      have hc2 := Finset.le_card_sdiff (img.erase vp)
        (Finset.univ.filter (fun u : V => G.Adj vp u))
      have hc3 : (img.erase vp).card = m' - 1 := by
        rw [Finset.card_erase_of_mem hvp, himg]
      have hd_le := (hdeg vp).1
      omega
    · intro z hz
      simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and] at hz
      exact ⟨hz.2, fun _ => hz.1, fun hf => by rw [ho] at hf; cases hf⟩
  · refine ⟨(Finset.univ.filter (fun u : V => G.Adj u vp)) \ img, ?_, ?_⟩
    · have hsub : (Finset.univ.filter (fun u : V => G.Adj u vp)) \ (img.erase vp) ⊆
          (Finset.univ.filter (fun u : V => G.Adj u vp)) \ img := by
        intro u hu
        simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_erase] at hu ⊢
        refine ⟨hu.1, fun huimg => hu.2 ⟨?_, huimg⟩⟩
        intro heq; exact hirr u (heq ▸ hu.1)
      have hc1 := Finset.card_le_card hsub
      have hc2 := Finset.le_card_sdiff (img.erase vp)
        (Finset.univ.filter (fun u : V => G.Adj u vp))
      have hc3 : (img.erase vp).card = m' - 1 := by
        rw [Finset.card_erase_of_mem hvp, himg]
      have hd_le := (hdeg vp).2
      omega
    · intro z hz
      simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and] at hz
      exact ⟨hz.2, fun ht => absurd ht ho, fun _ => hz.1⟩

private lemma leaf_ext_digraph_cand_ge_two {W : Type} {D : Digraph W} {T : SimpleGraph W}
    (hO : D.IsOrientation T) {l p : W} (hTlp : T.Adj l p)
    {m' d : ℕ} (hm' : 1 ≤ m') (hmd : m' + 1 ≤ d)
    {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]
    (hirr : ∀ v : V, ¬ G.Adj v v)
    (hdeg : ∀ v : V, d ≤ (Finset.univ.filter (fun u : V => G.Adj v u)).card ∧
                     d ≤ (Finset.univ.filter (fun u : V => G.Adj u v)).card)
    (img : Finset V) (himg : img.card = m') (vp : V) (hvp : vp ∈ img) :
    ∃ cand : Finset V, 2 ≤ cand.card ∧
      ∀ z ∈ cand, z ∉ img ∧
        (D.Adj p l → G.Adj vp z) ∧ (D.Adj l p → G.Adj z vp) := by
  rcases adj_or_rev_orient hO hTlp.symm with hDpl | hDlp
  · obtain ⟨cand, hc2, hcmem⟩ :=
      leaf_ext_candidates_ge_two hm' hmd G hirr hdeg img himg vp hvp true
    refine ⟨cand, hc2, fun z hz => ?_⟩
    obtain ⟨hni, hout, _⟩ := hcmem z hz
    exact ⟨hni, fun _ => hout rfl, fun h => absurd h ((hO.2 p l (hO.1 p l hDpl)).mp hDpl)⟩
  · obtain ⟨cand, hc2, hcmem⟩ :=
      leaf_ext_candidates_ge_two hm' hmd G hirr hdeg img himg vp hvp false
    refine ⟨cand, hc2, fun z hz => ?_⟩
    obtain ⟨hni, _, hin⟩ := hcmem z hz
    exact ⟨hni, fun h => absurd h ((hO.2 l p (hO.1 l p hDlp)).mp hDlp), fun _ => hin rfl⟩

private lemma pick_from_cand_avoid_one {V : Type} [DecidableEq V]
    {cand bad : Finset V} (hc : 2 ≤ cand.card) (hb : bad.card ≤ 1) :
    ∃ z ∈ cand, z ∉ bad := by
  have hpos : 0 < (cand \ bad).card := by
    have := Finset.le_card_sdiff bad cand
    omega
  obtain ⟨z, hz⟩ := Finset.card_pos.mp hpos
  exact ⟨z, (Finset.mem_sdiff.mp hz).1, (Finset.mem_sdiff.mp hz).2⟩


private lemma card_le_five_of_master_two {m e : ℕ}
    (h : m * (m - 1) + 2 * e ≤ 2 * m * (4 - 1 - 1)) : m ≤ 5 := by
  by_contra hgt
  have h6 : 6 ≤ m := by omega
  have hmul : 5 * m ≤ m * (m - 1) := by
    calc 5 * m = m * 5 := Nat.mul_comm 5 m
      _ ≤ m * (m - 1) := Nat.mul_le_mul_left m (by omega)
  omega

private lemma card_le_three_of_master_four_two {m e : ℕ}
    (h : m * (m - 1) + 2 * e ≤ 2 * m * (4 - 2 - 1)) : m ≤ 3 := by
  by_contra hgt
  have h4 : 4 ≤ m := by omega
  have hmul : 3 * m ≤ m * (m - 1) := by
    calc 3 * m = m * 3 := Nat.mul_comm 3 m
      _ ≤ m * (m - 1) := Nat.mul_le_mul_left m (by omega)
  omega

private lemma card_le_one_of_master_four_three {m e : ℕ}
    (h : m * (m - 1) + 2 * e ≤ 2 * m * (4 - 3 - 1)) : m ≤ 1 := by
  by_contra hgt
  have h2 : 2 ≤ m := by omega
  have hmul : 2 ≤ m * (m - 1) :=
    Nat.le_trans (by decide : 2 ≤ 2 * 1) (Nat.mul_le_mul h2 (by omega))
  omega

private def BadFive {V : Type} [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj] (S : Finset V) : Prop :=
  S.card = 5 ∧
  (∀ x ∈ S, (S.filter (fun u => G.Adj u x)).card = 2) ∧
  (∀ w : V, w ∉ S → ∀ x ∈ S, ∀ y ∈ S, G.Adj x w ↔ G.Adj y w)

private lemma badFive_unique_ext {V : Type} [DecidableEq V] {G : Digraph V} [DecidableRel G.Adj]
    (hirr : ∀ v : V, ¬ G.Adj v v) {S₀ : Finset V} (hS₀ : S₀.card = 4)
    {z₁ z₂ : V} (hz₁ : z₁ ∉ S₀) (hz₂ : z₂ ∉ S₀)
    (h₁ : BadFive G (insert z₁ S₀)) (h₂ : BadFive G (insert z₂ S₀)) : z₁ = z₂ := by
  by_contra hne
  have hz₂_not : z₂ ∉ insert z₁ S₀ := by
    simp only [Finset.mem_insert, not_or]
    exact ⟨Ne.symm hne, hz₂⟩
  obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp (by omega : 0 < S₀.card)
  have hx₀_ins : x₀ ∈ insert z₁ S₀ := Finset.mem_insert_of_mem hx₀
  have hdeg2 : ((insert z₂ S₀).filter (fun u => G.Adj u z₂)).card = 2 :=
    h₂.2.1 z₂ (Finset.mem_insert_self z₂ S₀)
  by_cases hadj : G.Adj x₀ z₂
  · have hsub : S₀ ⊆ (insert z₂ S₀).filter (fun u => G.Adj u z₂) := by
      intro x hx
      refine Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem hx, ?_⟩
      exact (h₁.2.2 z₂ hz₂_not x (Finset.mem_insert_of_mem hx) x₀ hx₀_ins).mpr hadj
    have hc := Finset.card_le_card hsub
    omega
  · have hempty : (insert z₂ S₀).filter (fun u => G.Adj u z₂) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro x hx
      obtain ⟨hx_ins, hxz₂⟩ := Finset.mem_filter.mp hx
      rcases Finset.mem_insert.mp hx_ins with rfl | hxS
      · exact hirr x hxz₂
      · exact hadj ((h₁.2.2 z₂ hz₂_not x (Finset.mem_insert_of_mem hxS) x₀ hx₀_ins).mp hxz₂)
    rw [hempty, Finset.card_empty] at hdeg2
    omega

private lemma exists_core_embedding_pinned_avoid_five :
    ∀ (m : ℕ), 1 ≤ m →
      ∀ {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj],
        Fintype.card W = m → IsOrientedTree D →
        ∀ (r : W) (U : Finset W), U.card = 5 → r ∉ U →
        ∀ {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj],
          (∀ v : V, ¬ G.Adj v v) →
          ∀ (d : ℕ), m ≤ d →
          (∀ v : V, d ≤ (Finset.univ.filter (fun u : V => G.Adj v u)).card ∧
                    d ≤ (Finset.univ.filter (fun u : V => G.Adj u v)).card) →
          ∀ (v0 : V), ∃ f : D →g G, Function.Injective f ∧ f r = v0 ∧
            ¬ BadFive G (U.image f) := by
  intro m
  induction m with
  | zero => intro h0; omega
  | succ m' ih =>
    intro _ W _ _ D _ hW hD r U hU hrU V _ _ G _ hirr d hmd hdeg v0
    classical
    by_cases hm' : m' = 0
    · subst hm'
      have hsub : U ⊆ Finset.univ := Finset.subset_univ U
      have hc := Finset.card_le_card hsub
      rw [Finset.card_univ, hW, hU] at hc
      omega
    · obtain ⟨T, hT, hO⟩ := hD
      have : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      obtain ⟨l1, l2, hl12, hl1deg, hl2deg⟩ := hT.exists_ne_and_degree_eq_one
      have hex_leaf : ∃ l : W, l ≠ r ∧ T.degree l = 1 := by
        by_cases h1 : l1 = r
        · exact ⟨l2, fun h => hl12 (h1.trans h.symm), hl2deg⟩
        · exact ⟨l1, h1, hl1deg⟩
      obtain ⟨l, hlr, hldeg⟩ := hex_leaf
      have hnb_card : (T.neighborFinset l).card = 1 := by
        rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hldeg
      obtain ⟨p, hp_eq⟩ := Finset.card_eq_one.mp hnb_card
      have hTlp : T.Adj l p := by
        have : p ∈ T.neighborFinset l := hp_eq.symm ▸ Finset.mem_singleton_self p
        exact (SimpleGraph.mem_neighborFinset T l p).mp this
      have hpl_ne : p ≠ l := (T.ne_of_adj hTlp).symm
      have hl_uniq : ∀ z : W, T.Adj l z → z = p := by
        intro z hz
        have : z ∈ ({p} : Finset W) := hp_eq ▸ (SimpleGraph.mem_neighborFinset T l z).mpr hz
        exact Finset.mem_singleton.mp this
      let S : Set W := ({l} : Set W)ᶜ
      have hT' : (T.induce S).IsTree :=
        ⟨hT.connected.induce_compl_singleton_of_degree_eq_one hldeg, hT.isAcyclic.induce S⟩
      let D' : Digraph S := ⟨fun a b => D.Adj a.1 b.1⟩
      have hO' : D'.IsOrientation (T.induce S) :=
        ⟨fun a b h => hO.1 a.1 b.1 h, fun a b h => hO.2 a.1 b.1 h⟩
      have hcardS : Fintype.card S = m' := by
        have h1 : Fintype.card S = Fintype.card ↥(Finset.univ.erase l) := by
          refine Fintype.card_of_bijective
            (f := fun x : S => (⟨x.1, Finset.mem_erase.mpr ⟨x.2, Finset.mem_univ _⟩⟩ : Finset.univ.erase l))
            ⟨?_, ?_⟩
          · intro a b h; exact Subtype.ext (congrArg (fun z : ↥(Finset.univ.erase l) => z.1) h)
          · rintro ⟨w, hw⟩; exact ⟨⟨w, (Finset.mem_erase.mp hw).1⟩, rfl⟩
        rw [h1, Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ l), Finset.card_univ, hW]; omega
      have hrS : r ∈ S := fun h => hlr (Set.mem_singleton_iff.mp h).symm
      have hpS : p ∈ S := fun h => hpl_ne (Set.mem_singleton_iff.mp h)
      let embS : S ↪ W := ⟨Subtype.val, Subtype.val_injective⟩
      by_cases hlU : l ∈ U
      · let U₀ : Finset S := Finset.univ.filter (fun x : S => x.val ∈ U.erase l)
        have hU₀_map : U₀.map embS = U.erase l := by
          ext w
          simp only [Finset.mem_map, embS, Function.Embedding.coeFn_mk]
          constructor
          · rintro ⟨x, hx, rfl⟩
            exact (Finset.mem_filter.mp hx).2
          · intro hw
            have hwl : w ≠ l := (Finset.mem_erase.mp hw).1
            exact ⟨⟨w, hwl⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩, rfl⟩
        have hU₀_card : U₀.card = 4 := by
          have := Finset.card_map embS (s := U₀)
          rw [hU₀_map, Finset.card_erase_of_mem hlU, hU] at this
          omega
        obtain ⟨f', hf'_inj, hf'_r⟩ := embeds_rooted_of_minDeg_ge m' (by omega) D' hcardS
          ⟨T.induce S, hT', hO'⟩ ⟨r, hrS⟩ G hirr d (by omega) hdeg v0
        let img : Finset V := Finset.univ.image f'
        have himg : img.card = m' := by
          rw [Finset.card_image_of_injective _ hf'_inj, Finset.card_univ, hcardS]
        have hvp : f' ⟨p, hpS⟩ ∈ img := Finset.mem_image_of_mem f' (Finset.mem_univ _)
        obtain ⟨cand, hc2, hcmem⟩ :=
          leaf_ext_digraph_cand_ge_two hO hTlp (by omega) (by omega) G hirr hdeg img himg _ hvp
        let S₀ : Finset V := U₀.image f'
        have hS₀_card : S₀.card = 4 := by
          rw [Finset.card_image_of_injective _ hf'_inj, hU₀_card]
        have hS₀_sub : S₀ ⊆ img := Finset.image_subset_image (Finset.subset_univ U₀)
        let bad : Finset V := cand.filter (fun u : V => BadFive G (insert u S₀))
        have hbad : bad.card ≤ 1 := card_le_one_of_all_eq bad fun a ha b hb => by
          have ha_c := (Finset.mem_filter.mp ha).1
          have hb_c := (Finset.mem_filter.mp hb).1
          have ha_not : a ∉ S₀ := fun h => (hcmem a ha_c).1 (hS₀_sub h)
          have hb_not : b ∉ S₀ := fun h => (hcmem b hb_c).1 (hS₀_sub h)
          exact badFive_unique_ext hirr hS₀_card ha_not hb_not
            (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
        obtain ⟨z, hzc, hznb⟩ := pick_from_cand_avoid_one hc2 hbad
        obtain ⟨hzni, hz_out, hz_in⟩ := hcmem z hzc
        let f : W → V := fun w => if hw : w = l then z else f' ⟨w, hw⟩
        have hf_img : U.image f = insert z S₀ := by
          ext v
          simp only [Finset.mem_image, Finset.mem_insert]
          constructor
          · rintro ⟨w, hwU, rfl⟩
            by_cases hwl : w = l
            · left; simp [f, hwl]
            · right
              refine Finset.mem_image.mpr ⟨⟨w, hwl⟩, ?_, ?_⟩
              · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_erase.mpr ⟨hwl, hwU⟩⟩
              · simp [f, hwl]
          · rintro (rfl | hv)
            · exact ⟨l, hlU, by simp [f]⟩
            · obtain ⟨x, hxU₀, rfl⟩ := Finset.mem_image.mp hv
              have hxU : x.val ∈ U := Finset.erase_subset l U (Finset.mem_filter.mp hxU₀).2
              have hxl : x.val ≠ l := x.property
              exact ⟨x.val, hxU, by simp [f, hxl]⟩
        refine ⟨⟨f, ?_⟩, ?_, ?_, ?_⟩
        · intro a b hab
          by_cases hal : a = l <;> by_cases hbl : b = l
          · exact absurd (hal.trans hbl.symm) (T.ne_of_adj (hO.1 a b hab))
          · subst hal; have hbp : b = p := hl_uniq b (hO.1 a b hab); subst hbp
            simp only [f, hbl, ↓reduceDIte]; exact hz_in hab
          · subst hbl; have hap : a = p := hl_uniq a (hO.1 a b hab).symm; subst hap
            simp only [f, hal, ↓reduceDIte]; exact hz_out hab
          · simp only [f, hal, hbl, ↓reduceDIte]; exact f'.map_adj' hab
        · intro a b hEq
          change f a = f b at hEq
          by_cases hal : a = l <;> by_cases hbl : b = l
          · exact hal.trans hbl.symm
          · simp only [f, hal, hbl, ↓reduceDIte] at hEq
            exact absurd (hEq ▸ Finset.mem_image_of_mem f' (Finset.mem_univ (⟨b, hbl⟩ : S))) hzni
          · simp only [f, hal, hbl, ↓reduceDIte] at hEq
            exact absurd (hEq.symm ▸ Finset.mem_image_of_mem f' (Finset.mem_univ (⟨a, hal⟩ : S))) hzni
          · simp only [f, hal, hbl, ↓reduceDIte] at hEq
            exact congrArg Subtype.val (hf'_inj hEq)
        · change f r = v0
          simp only [f, hlr.symm, ↓reduceDIte]; exact hf'_r
        · rw [hf_img]
          exact fun hbad_z => hznb (Finset.mem_filter.mpr ⟨hzc, hbad_z⟩)
      · let U' : Finset S := Finset.univ.filter (fun x : S => x.val ∈ U)
        have hU'_map : U'.map embS = U := by
          ext w
          simp only [Finset.mem_map, embS, Function.Embedding.coeFn_mk]
          constructor
          · rintro ⟨x, hx, rfl⟩
            exact (Finset.mem_filter.mp hx).2
          · intro hwU
            have hwl : w ≠ l := fun h => hlU (h ▸ hwU)
            exact ⟨⟨w, hwl⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwU⟩, rfl⟩
        have hU'_card : U'.card = 5 := by
          have := Finset.card_map embS (s := U')
          rw [hU'_map, hU] at this
          exact this.symm
        have hrU' : (⟨r, hrS⟩ : S) ∉ U' := by
          intro hmem
          exact hrU (Finset.mem_filter.mp hmem).2
        obtain ⟨f', hf'_inj, hf'_r, hf'_nbad⟩ := ih (by omega) D' hcardS
          ⟨T.induce S, hT', hO'⟩ ⟨r, hrS⟩ U' hU'_card hrU' G hirr d (by omega) hdeg v0
        let img : Finset V := Finset.univ.image f'
        have himg : img.card = m' := by
          rw [Finset.card_image_of_injective _ hf'_inj, Finset.card_univ, hcardS]
        have hvp : f' ⟨p, hpS⟩ ∈ img := Finset.mem_image_of_mem f' (Finset.mem_univ _)
        obtain ⟨cand, hc2, hcmem⟩ :=
          leaf_ext_digraph_cand_ge_two hO hTlp (by omega) (by omega) G hirr hdeg img himg _ hvp
        obtain ⟨z, hzc⟩ := Finset.card_pos.mp (by omega : 0 < cand.card)
        obtain ⟨hzni, hz_out, hz_in⟩ := hcmem z hzc
        let f : W → V := fun w => if hw : w = l then z else f' ⟨w, hw⟩
        have hf_img : U.image f = U'.image f' := by
          ext v
          simp only [Finset.mem_image]
          constructor
          · rintro ⟨w, hwU, rfl⟩
            have hwl : w ≠ l := fun h => hlU (h ▸ hwU)
            refine ⟨⟨w, hwl⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwU⟩, ?_⟩
            simp [f, hwl]
          · rintro ⟨x, hxU', rfl⟩
            have hxU : x.val ∈ U := (Finset.mem_filter.mp hxU').2
            have hxl : x.val ≠ l := x.property
            exact ⟨x.val, hxU, by simp [f, hxl]⟩
        refine ⟨⟨f, ?_⟩, ?_, ?_, ?_⟩
        · intro a b hab
          by_cases hal : a = l <;> by_cases hbl : b = l
          · exact absurd (hal.trans hbl.symm) (T.ne_of_adj (hO.1 a b hab))
          · subst hal; have hbp : b = p := hl_uniq b (hO.1 a b hab); subst hbp
            simp only [f, hbl, ↓reduceDIte]; exact hz_in hab
          · subst hbl; have hap : a = p := hl_uniq a (hO.1 a b hab).symm; subst hap
            simp only [f, hal, ↓reduceDIte]; exact hz_out hab
          · simp only [f, hal, hbl, ↓reduceDIte]; exact f'.map_adj' hab
        · intro a b hEq
          change f a = f b at hEq
          by_cases hal : a = l <;> by_cases hbl : b = l
          · exact hal.trans hbl.symm
          · simp only [f, hal, hbl, ↓reduceDIte] at hEq
            exact absurd (hEq ▸ Finset.mem_image_of_mem f' (Finset.mem_univ (⟨b, hbl⟩ : S))) hzni
          · simp only [f, hal, hbl, ↓reduceDIte] at hEq
            exact absurd (hEq.symm ▸ Finset.mem_image_of_mem f' (Finset.mem_univ (⟨a, hal⟩ : S))) hzni
          · simp only [f, hal, hbl, ↓reduceDIte] at hEq
            exact congrArg Subtype.val (hf'_inj hEq)
        · change f r = v0
          simp only [f, hlr.symm, ↓reduceDIte]; exact hf'_r
        · rw [hf_img]
          exact hf'_nbad

private lemma embeds_alpha_four_k10_five_five {n : ℕ} (hn : 12 ≤ n)
    {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj]
    (hW : Fintype.card W = n) (hD : IsOrientedTree D)
    {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]
    (hV : Fintype.card V = 2 * n - 2) (hG : G.IsTournament)
    (hSemi : ∀ v : V, n - 5 ≤ (Finset.univ.filter (G.Adj v)).card ∧
                      n - 5 ≤ (Finset.univ.filter (fun u => G.Adj u v)).card)
    (hk10 :
      let Lset := Finset.univ.filter (fun w : W =>
        (Finset.univ.filter (fun z : W => D.Adj w z ∨ D.Adj z w)).card = 1)
      Lset.card = 10)
    (hPureSing :
      let Lset := Finset.univ.filter (fun w : W =>
        (Finset.univ.filter (fun z : W => D.Adj w z ∨ D.Adj z w)).card = 1)
      let Cset := Finset.univ.filter (fun w : W =>
        (Finset.univ.filter (fun z : W => D.Adj w z ∨ D.Adj z w)).card ≠ 1)
      ∀ p ∈ Cset, (Lset.filter (fun l => D.Adj p l)).card +
                  (Lset.filter (fun l => D.Adj l p)).card ≤ 1)
    (hKp5 :
      let Lset := Finset.univ.filter (fun w : W =>
        (Finset.univ.filter (fun z : W => D.Adj w z ∨ D.Adj z w)).card = 1)
      let Cset := Finset.univ.filter (fun w : W =>
        (Finset.univ.filter (fun z : W => D.Adj w z ∨ D.Adj z w)).card ≠ 1)
      (∑ p ∈ Cset, (Lset.filter (fun l => D.Adj p l)).card) = 5) :
    Embeds D G := by
  classical
  let Lset := Finset.univ.filter (fun w : W =>
    (Finset.univ.filter (fun z : W => D.Adj w z ∨ D.Adj z w)).card = 1)
  let Cset := Finset.univ.filter (fun w : W =>
    (Finset.univ.filter (fun z : W => D.Adj w z ∨ D.Adj z w)).card ≠ 1)
  let kp := fun p : W => (Lset.filter (fun l => D.Adj p l)).card
  let km := fun q : W => (Lset.filter (fun l => D.Adj l q)).card
  change Lset.card = 10 at hk10
  have hcore2 : 2 ≤ n - Lset.card := by omega
  have hpart : Lset.card = ∑ p ∈ Cset, (kp p + km p) := leaf_partition_sum D hW hD hcore2
  have hsum_split : Lset.card = (∑ p ∈ Cset, kp p) + (∑ q ∈ Cset, km q) := by
    rw [hpart, Finset.sum_add_distrib]
  change ∀ p ∈ Cset, kp p + km p ≤ 1 at hPureSing
  change (∑ p ∈ Cset, kp p) = 5 at hKp5
  have hKm5 : (∑ q ∈ Cset, km q) = 5 := by omega
  obtain ⟨r0, hr0C, hr0_p1⟩ : ∃ r0 ∈ Cset, 1 ≤ kp r0 := by
    by_contra! h0
    have hs0 : ∑ p ∈ Cset, kp p = 0 := Finset.sum_eq_zero fun p hp => by have := h0 p hp; omega
    omega
  have hr0_m0 : km r0 = 0 := by have := hPureSing r0 hr0C; omega
  let Cminus := Cset.filter (fun q => 1 ≤ km q)
  have hCminus_card : Cminus.card = 5 := by
    rw [Finset.card_filter]
    have hcongr : (∑ q ∈ Cset, if 1 ≤ km q then 1 else 0) = ∑ q ∈ Cset, km q :=
      Finset.sum_congr rfl fun q hq => by have := hPureSing q hq; split_ifs <;> omega
    rw [hcongr, hKm5]
  let Cplus := Cset.filter (fun p => 1 ≤ kp p)
  have hCplus_card : Cplus.card = 5 := by
    rw [Finset.card_filter]
    have hcongr : (∑ p ∈ Cset, if 1 ≤ kp p then 1 else 0) = ∑ p ∈ Cset, kp p :=
      Finset.sum_congr rfl fun p hp => by have := hPureSing p hp; split_ifs <;> omega
    rw [hcongr, hKp5]
  obtain ⟨T, hT, hO⟩ := hD
  have hdeg_eq : ∀ w : W, T.degree w =
      (Finset.univ.filter (fun z : W => D.Adj w z ∨ D.Adj z w)).card := by
    intro w
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1; ext z
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨adj_or_rev_orient hO, fun h => h.elim (hO.1 w z) (fun hz => (hO.1 z w hz).symm)⟩
  have hL_iff : ∀ w : W, w ∈ Lset ↔ T.degree w = 1 := fun w => by simp [Lset, hdeg_eq w]
  have hC_iff : ∀ w : W, w ∈ Cset ↔ T.degree w ≠ 1 := fun w => by simp [Cset, hdeg_eq w]
  let Csub := ({w : W | T.degree w ≠ 1} : Set W)
  let m := Cset.card
  have hLC_sum : m + 10 = n := by
    have hdisj : Disjoint Cset Lset := Finset.disjoint_left.mpr fun w hwC hwL =>
      (hC_iff w).mp hwC ((hL_iff w).mp hwL)
    have hunion : Cset ∪ Lset = Finset.univ := by
      ext w; simp only [Finset.mem_union, hC_iff, hL_iff, Finset.mem_univ, iff_true]; tauto
    have hc := congrArg Finset.card hunion
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_univ, hW, hk10] at hc
    exact hc
  have hcard_core : Fintype.card Csub = m := Fintype.card_of_subtype Cset (fun w => hC_iff w)
  let r0_sub : Csub := ⟨r0, (hC_iff r0).mp hr0C⟩
  have hc_ne : Nonempty Csub := ⟨r0_sub⟩
  have hTc := core_isTree T hT hc_ne
  choose parent hparent using leaf_parent_exists T hT hc_ne
  let Dc : Digraph Csub := ⟨fun u v => D.Adj u.val v.val⟩
  have hDc : IsOrientedTree Dc :=
    ⟨T.induce Csub, hTc, fun _ _ h => hO.1 _ _ h, fun _ _ h => hO.2 _ _ h⟩
  let embC : Csub ↪ W := ⟨Subtype.val, Subtype.val_injective⟩
  let U_sub : Finset Csub := Finset.univ.filter (fun q : Csub => q.val ∈ Cminus)
  have hU_map : U_sub.map embC = Cminus := by
    ext q
    simp only [Finset.mem_map, embC, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (Finset.mem_filter.mp hx).2
    · intro hq
      exact ⟨⟨q, (hC_iff q).mp (Finset.mem_filter.mp hq).1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩, rfl⟩
  have hU_card : U_sub.card = 5 := by
    have := Finset.card_map embC (s := U_sub)
    rw [hU_map, hCminus_card] at this
    exact this.symm
  have hr0_not_U : r0_sub ∉ U_sub := by
    intro hmem
    have hkm : 1 ≤ km r0 := (Finset.mem_filter.mp (Finset.mem_filter.mp hmem).2).2
    omega
  obtain ⟨v0, hv0_out⟩ := exists_outDeg_ge_n_sub_one (by omega) G hV hG
  obtain ⟨f, hf_inj, hf_r0, hNotBad⟩ := exists_core_embedding_pinned_avoid_five
    m (by omega) Dc hcard_core hDc r0_sub U_sub hU_card hr0_not_U G hG.1 (n - 5) (by omega) hSemi v0
  let fc : Csub → V := fun w => f w
  have hfc_inj : Function.Injective fc := hf_inj
  let used : Finset V := Finset.univ.image fc
  have hused_card : used.card = m := by
    rw [Finset.card_image_of_injective _ hfc_inj, Finset.card_univ, hcard_core]
  let F : Finset V := Finset.univ \ used
  have hF_card : F.card = n + 8 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ used), Finset.card_univ, hV, hused_card]
    omega
  let Lsub := ({w : W | T.degree w = 1} : Set W)
  have hLsub_card : Fintype.card Lsub = 10 :=
    (Fintype.card_of_subtype Lset (fun w => hL_iff w)).trans hk10
  let isOut (l : Lsub) : Prop := D.Adj (parent l).val l.val
  let choices (l : Lsub) : Finset V :=
    if isOut l then F.filter (G.Adj (fc (parent l)))
    else F.filter (fun u => G.Adj u (fc (parent l)))
  have hsplit_out : ∀ p : Csub,
      (F.filter (G.Adj (fc p))).card + (used.filter (G.Adj (fc p))).card =
        (Finset.univ.filter (G.Adj (fc p))).card := by
    intro p
    have hdisj : Disjoint (F.filter (G.Adj (fc p))) (used.filter (G.Adj (fc p))) :=
      Finset.disjoint_left.mpr fun u huF huU =>
        (Finset.mem_sdiff.mp (Finset.mem_filter.mp huF).1).2 (Finset.mem_filter.mp huU).1
    have hunion : F.filter (G.Adj (fc p)) ∪ used.filter (G.Adj (fc p)) =
        Finset.univ.filter (G.Adj (fc p)) := by
      ext u; simp only [Finset.mem_union, Finset.mem_filter, F, Finset.mem_sdiff, Finset.mem_univ, true_and]
      tauto
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hsplit_in : ∀ p : Csub,
      (F.filter (fun u => G.Adj u (fc p))).card + (used.filter (fun u => G.Adj u (fc p))).card =
        (Finset.univ.filter (fun u => G.Adj u (fc p))).card := by
    intro p
    have hdisj : Disjoint (F.filter (fun u => G.Adj u (fc p))) (used.filter (fun u => G.Adj u (fc p))) :=
      Finset.disjoint_left.mpr fun u huF huU =>
        (Finset.mem_sdiff.mp (Finset.mem_filter.mp huF).1).2 (Finset.mem_filter.mp huU).1
    have hunion : F.filter (fun u => G.Adj u (fc p)) ∪ used.filter (fun u => G.Adj u (fc p)) =
        Finset.univ.filter (fun u => G.Adj u (fc p)) := by
      ext u; simp only [Finset.mem_union, Finset.mem_filter, F, Finset.mem_sdiff, Finset.mem_univ, true_and]
      tauto
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hused_deg : ∀ p : Csub,
      (used.filter (G.Adj (fc p))).card + (used.filter (fun u => G.Adj u (fc p))).card = m - 1 := by
    intro p
    have hp_mem : fc p ∈ used := Finset.mem_image_of_mem fc (Finset.mem_univ p)
    have h := degree_sum_finset hG used (fc p) hp_mem
    rwa [hused_card] at h
  have hHall : ∀ S : Finset Lsub, S.card ≤ (S.biUnion choices).card := by
    intro S
    by_contra! hviol
    have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    have hScard_le : S.card ≤ 10 := by
      have := Finset.card_le_univ S; rwa [hLsub_card] at this
    obtain ⟨d, hd_eq⟩ : ∃ d, d = 10 - S.card := ⟨_, rfl⟩
    have hSkd : S.card = 10 - d := by omega
    obtain ⟨U_S, hUS_eq⟩ : ∃ U, U = S.biUnion choices := ⟨_, rfl⟩
    have hUS_le : U_S.card ≤ 10 - d - 1 := by rw [hUS_eq]; omega
    have hchoices_lb : ∀ l : Lsub, 6 ≤ (choices l).card := by
      intro l
      have h1 := hused_deg (parent l)
      by_cases ho : isOut l
      · have h2 := hsplit_out (parent l)
        have h3 := (hSemi (fc (parent l))).1
        have hch : (choices l).card = (F.filter (G.Adj (fc (parent l)))).card := by
          simp only [choices, ho, ↓reduceIte]
        omega
      · have h2 := hsplit_in (parent l)
        have h3 := (hSemi (fc (parent l))).2
        have hch : (choices l).card = (F.filter (fun u => G.Adj u (fc (parent l)))).card := by
          simp only [choices, ho, ↓reduceIte]
        omega
    obtain ⟨l0, hl0S⟩ := hSne
    have hl0_le_US : (choices l0).card ≤ U_S.card := by
      rw [hUS_eq]; exact Finset.card_le_card (Finset.subset_biUnion_of_mem choices hl0S)
    have hd_lt4 : d < 4 := by have := hchoices_lb l0; omega
    let Splus := S.filter (fun l => isOut l)
    let Sminus := S.filter (fun l => ¬ isOut l)
    have hS_split : Splus.card + Sminus.card = S.card := by
      have hdisjS : Disjoint Splus Sminus :=
        Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1)
      rw [← Finset.card_union_of_disjoint hdisjS]
      congr 1; ext l; simp only [Splus, Sminus, Finset.mem_union, Finset.mem_filter]; tauto
    let Aplus_sub : Finset Csub := Splus.image parent
    let Aminus_sub : Finset Csub := Sminus.image parent
    let Aplus : Finset W := Aplus_sub.map embC
    let Aminus : Finset W := Aminus_sub.map embC
    have hAp_sub : Aplus ⊆ Cplus := by
      intro w hw
      obtain ⟨p, hp, rfl⟩ := Finset.mem_map.mp hw
      obtain ⟨lp, hlp, hlp_par⟩ := Finset.mem_image.mp hp
      have hlp_out : isOut lp := (Finset.mem_filter.mp hlp).2
      have hkp1 : 1 ≤ kp p.val := Finset.card_pos.mpr ⟨lp.val, Finset.mem_filter.mpr
        ⟨(hL_iff lp.val).mpr lp.property, hlp_par ▸ hlp_out⟩⟩
      exact Finset.mem_filter.mpr ⟨(hC_iff p.val).mpr p.property, hkp1⟩
    have hAm_sub : Aminus ⊆ Cminus := by
      intro w hw
      obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp hw
      obtain ⟨lm, hlm, hlm_par⟩ := Finset.mem_image.mp hq
      have hlm_nout : ¬ isOut lm := (Finset.mem_filter.mp hlm).2
      have hlIn : D.Adj lm.val (parent lm).val := by
        rcases adj_or_rev_orient hO (hparent lm) with h1 | h2
        · exact h1
        · exact absurd h2 hlm_nout
      have hkm1 : 1 ≤ km q.val := Finset.card_pos.mpr ⟨lm.val, Finset.mem_filter.mpr
        ⟨(hL_iff lm.val).mpr lm.property, hlm_par ▸ hlIn⟩⟩
      exact Finset.mem_filter.mpr ⟨(hC_iff q.val).mpr q.property, hkm1⟩
    have hAp_C : Aplus ⊆ Cset := fun w hw => (Finset.mem_filter.mp (hAp_sub hw)).1
    have hAm_C : Aminus ⊆ Cset := fun w hw => (Finset.mem_filter.mp (hAm_sub hw)).1
    have hDisj : Disjoint Aplus Aminus := Finset.disjoint_left.mpr fun w hw1 hw2 => by
      have h1 := (Finset.mem_filter.mp (hAp_sub hw1)).2
      have h2 := (Finset.mem_filter.mp (hAm_sub hw2)).2
      have := hPureSing w (hAp_C hw1)
      omega
    have hr0_not_Ap : r0 ∉ Aplus := by
      intro hr0mem
      obtain ⟨p, hp, hpeq⟩ := Finset.mem_map.mp hr0mem
      have hpr0 : p = r0_sub := Subtype.ext hpeq
      subst hpr0
      obtain ⟨lp, hlp, hlp_par⟩ := Finset.mem_image.mp hp
      have hlpS : lp ∈ S := (Finset.mem_filter.mp hlp).1
      have hlpOut : isOut lp := (Finset.mem_filter.mp hlp).2
      have hfc_r0 : fc r0_sub = v0 := hf_r0
      have h1 := hsplit_out r0_sub
      have h2 := hused_deg r0_sub
      rw [hfc_r0] at h1 h2
      have hch_eq : (choices lp).card = (F.filter (G.Adj v0)).card := by
        simp only [choices, hlpOut, ↓reduceIte, hlp_par, hfc_r0]
      have hle_US : (choices lp).card ≤ U_S.card := by
        rw [hUS_eq]; exact Finset.card_le_card (Finset.subset_biUnion_of_mem choices hlpS)
      omega
    -- Bound Splus.card ≤ Aplus.card and Sminus.card ≤ Aminus.card
    let embL : Lsub ↪ W := ⟨Subtype.val, Subtype.val_injective⟩
    have hSp_le : Splus.card ≤ ∑ p ∈ Aplus, kp p := by
      rw [← Finset.card_map embL]
      have hsubL : Splus.map embL ⊆ Aplus.biUnion (fun p => Lset.filter (fun l => D.Adj p l)) := by
        intro w hw
        obtain ⟨l, hlSp, rfl⟩ := Finset.mem_map.mp hw
        refine Finset.mem_biUnion.mpr ⟨(parent l).val, ?_, ?_⟩
        · exact Finset.mem_map.mpr ⟨parent l, Finset.mem_image_of_mem parent hlSp, rfl⟩
        · exact Finset.mem_filter.mpr ⟨(hL_iff l.val).mpr l.property, (Finset.mem_filter.mp hlSp).2⟩
      exact (Finset.card_le_card hsubL).trans Finset.card_biUnion_le
    have hSm_le : Sminus.card ≤ ∑ q ∈ Aminus, km q := by
      rw [← Finset.card_map embL]
      have hsubL : Sminus.map embL ⊆ Aminus.biUnion (fun q => Lset.filter (fun l => D.Adj l q)) := by
        intro w hw
        obtain ⟨l, hlSm, rfl⟩ := Finset.mem_map.mp hw
        have hlNout : ¬ isOut l := (Finset.mem_filter.mp hlSm).2
        have hlIn : D.Adj l.val (parent l).val := by
          rcases adj_or_rev_orient hO (hparent l) with h1 | h2
          · exact h1
          · exact absurd h2 hlNout
        refine Finset.mem_biUnion.mpr ⟨(parent l).val, ?_, ?_⟩
        · exact Finset.mem_map.mpr ⟨parent l, Finset.mem_image_of_mem parent hlSm, rfl⟩
        · exact Finset.mem_filter.mpr ⟨(hL_iff l.val).mpr l.property, hlIn⟩
      exact (Finset.card_le_card hsubL).trans Finset.card_biUnion_le
    have hSp_card_le : Splus.card ≤ Aplus.card := by
      calc Splus.card ≤ ∑ p ∈ Aplus, kp p := hSp_le
        _ ≤ ∑ _p ∈ Aplus, 1 := Finset.sum_le_sum fun p hp => by have := hPureSing p (hAp_C hp); omega
        _ = Aplus.card := by simp
    have hSm_card_le : Sminus.card ≤ Aminus.card := by
      calc Sminus.card ≤ ∑ q ∈ Aminus, km q := hSm_le
        _ ≤ ∑ _q ∈ Aminus, 1 := Finset.sum_le_sum fun q hq => by have := hPureSing q (hAm_C hq); omega
        _ = Aminus.card := by simp
    -- Master bounds for Aplus and Aminus (a = 4)
    have hin_used_le : ∀ p ∈ Aplus_sub,
        (used.filter (fun u => G.Adj u (fc p))).card ≤ 4 - d - 1 := by
      intro p hp
      obtain ⟨lp, hlp, hlp_par⟩ := Finset.mem_image.mp hp
      have hlpS : lp ∈ S := (Finset.mem_filter.mp hlp).1
      have hlpOut : isOut lp := (Finset.mem_filter.mp hlp).2
      have h1 := hsplit_out p
      have h2 := hused_deg p
      have h3 := (hSemi (fc p)).1
      have hch_eq : (choices lp).card = (F.filter (G.Adj (fc p))).card := by
        simp only [choices, hlpOut, ↓reduceIte, hlp_par]
      have hle_US : (choices lp).card ≤ U_S.card := by
        rw [hUS_eq]; exact Finset.card_le_card (Finset.subset_biUnion_of_mem choices hlpS)
      omega
    have hout_used_le : ∀ q ∈ Aminus_sub,
        (used.filter (G.Adj (fc q))).card ≤ 4 - d - 1 := by
      intro q hq
      obtain ⟨lm, hlm, hlm_par⟩ := Finset.mem_image.mp hq
      have hlmS : lm ∈ S := (Finset.mem_filter.mp hlm).1
      have hlmNout : ¬ isOut lm := (Finset.mem_filter.mp hlm).2
      have h1 := hsplit_in q
      have h2 := hused_deg q
      have h3 := (hSemi (fc q)).2
      have hch_eq : (choices lm).card = (F.filter (fun u => G.Adj u (fc q))).card := by
        simp only [choices, hlmNout, ↓reduceIte, hlm_par]
      have hle_US : (choices lm).card ≤ U_S.card := by
        rw [hUS_eq]; exact Finset.card_le_card (Finset.subset_biUnion_of_mem choices hlmS)
      omega
    have hMaster_Ap : Aplus.card * (Aplus.card - 1) + 2 * 0 ≤ 2 * Aplus.card * (4 - d - 1) := by
      let Pplus : Finset V := Aplus_sub.image fc
      have hPp_card : Pplus.card = Aplus.card := by
        rw [Finset.card_image_of_injective _ hfc_inj, Finset.card_map]
      have hsum1 : ∑ p ∈ Aplus_sub, (Pplus.filter (fun u => G.Adj u (fc p))).card ≤
          ∑ p ∈ Aplus_sub, (4 - d - 1) := by
        refine Finset.sum_le_sum fun p hp => ?_
        have hsub : Pplus.filter (fun u => G.Adj u (fc p)) ⊆ used.filter (fun u => G.Adj u (fc p)) :=
          Finset.filter_subset_filter _ (Finset.image_subset_image (Finset.subset_univ Aplus_sub))
        exact (Finset.card_le_card hsub).trans (hin_used_le p hp)
      rw [Finset.sum_const, smul_eq_mul] at hsum1
      have hsumP : ∑ p ∈ Aplus_sub, (Pplus.filter (fun u => G.Adj u (fc p))).card =
          ∑ v ∈ Pplus, (Pplus.filter (fun u => G.Adj u v)).card :=
        (Finset.sum_image (f := fun v => (Pplus.filter (fun u => G.Adj u v)).card)
          (fun a _ b _ h => hfc_inj h)).symm
      have h2P := two_mul_sum_inDeg_finset hG Pplus
      have hAp_cnt : Aplus_sub.card = Aplus.card := (Finset.card_map embC).symm
      rw [hsumP] at hsum1
      rw [hAp_cnt] at hsum1
      rw [hPp_card] at h2P
      calc Aplus.card * (Aplus.card - 1) + 2 * 0
          = 2 * ∑ v ∈ Pplus, (Pplus.filter (fun u => G.Adj u v)).card := by omega
        _ ≤ 2 * (Aplus.card * (4 - d - 1)) := Nat.mul_le_mul_left 2 hsum1
        _ = 2 * Aplus.card * (4 - d - 1) := (Nat.mul_assoc 2 Aplus.card (4 - d - 1)).symm
    have hMaster_Am : Aminus.card * (Aminus.card - 1) + 2 * 0 ≤ 2 * Aminus.card * (4 - d - 1) := by
      let Pminus : Finset V := Aminus_sub.image fc
      have hPm_card : Pminus.card = Aminus.card := by
        rw [Finset.card_image_of_injective _ hfc_inj, Finset.card_map]
      have hsum1 : ∑ q ∈ Aminus_sub, (Pminus.filter (G.Adj (fc q))).card ≤
          ∑ q ∈ Aminus_sub, (4 - d - 1) := by
        refine Finset.sum_le_sum fun q hq => ?_
        have hsub : Pminus.filter (G.Adj (fc q)) ⊆ used.filter (G.Adj (fc q)) :=
          Finset.filter_subset_filter _ (Finset.image_subset_image (Finset.subset_univ Aminus_sub))
        exact (Finset.card_le_card hsub).trans (hout_used_le q hq)
      rw [Finset.sum_const, smul_eq_mul] at hsum1
      have hsumP : ∑ q ∈ Aminus_sub, (Pminus.filter (G.Adj (fc q))).card =
          ∑ v ∈ Pminus, (Pminus.filter (G.Adj v)).card :=
        (Finset.sum_image (f := fun v => (Pminus.filter (G.Adj v)).card)
          (fun a _ b _ h => hfc_inj h)).symm
      have h2P := two_mul_sum_outDeg_finset hG Pminus
      have hAm_cnt : Aminus_sub.card = Aminus.card := (Finset.card_map embC).symm
      rw [hsumP] at hsum1
      rw [hAm_cnt] at hsum1
      rw [hPm_card] at h2P
      calc Aminus.card * (Aminus.card - 1) + 2 * 0
          = 2 * ∑ v ∈ Pminus, (Pminus.filter (G.Adj v)).card := by omega
        _ ≤ 2 * (Aminus.card * (4 - d - 1)) := Nat.mul_le_mul_left 2 hsum1
        _ = 2 * Aminus.card * (4 - d - 1) := (Nat.mul_assoc 2 Aminus.card (4 - d - 1)).symm
    by_cases hd0 : d = 0
    · subst hd0
      have hom := disjoint_omission_out Cset Aplus Aminus kp km hAp_C hAm_C hDisj hr0C hr0_not_Ap
      omega
    by_cases hd2 : d = 2
    · subst hd2
      have := card_le_three_of_master_four_two hMaster_Ap
      have := card_le_three_of_master_four_two hMaster_Am
      omega
    by_cases hd3 : d = 3
    · subst hd3
      have := card_le_one_of_master_four_three hMaster_Ap
      have := card_le_one_of_master_four_three hMaster_Am
      omega
    have hd1 : d = 1 := by omega
    subst hd1
    have hAp_er : Aplus ⊆ Cplus.erase r0 := fun x hx =>
      Finset.mem_erase.mpr ⟨fun heq => hr0_not_Ap (heq ▸ hx), hAp_sub hx⟩
    have hAp_le4 : Aplus.card ≤ 4 := by
      have hc := Finset.card_le_card hAp_er
      rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hr0C, hr0_p1⟩), hCplus_card] at hc
      exact hc
    have hAm_le5 : Aminus.card ≤ 5 := by
      have hc := Finset.card_le_card hAm_sub
      rwa [hCminus_card] at hc
    have hAm_eq5 : Aminus.card = 5 := by omega
    have hAm_eq_Cm : Aminus = Cminus := Finset.eq_of_subset_of_card_le hAm_sub (by omega)
    have hAm_sub_eq_U : Aminus_sub = U_sub := by
      ext q
      have h1 : q ∈ Aminus_sub ↔ q.val ∈ Aminus := by
        constructor
        · intro hq; exact Finset.mem_map.mpr ⟨q, hq, rfl⟩
        · intro hq
          obtain ⟨q', hq', heq⟩ := Finset.mem_map.mp hq
          exact (Subtype.ext heq) ▸ hq'
      rw [h1, hAm_eq_Cm]
      simp [U_sub]
    -- Now prove BadFive G (U_sub.image f), contradicting hNotBad!
    let Pminus : Finset V := U_sub.image f
    have hP_eq : Pminus = Aminus_sub.image fc := by rw [hAm_sub_eq_U]
    have hP_card : Pminus.card = 5 := by
      rw [Finset.card_image_of_injective _ hf_inj, hU_card]
    have hP_sub_used : Pminus ⊆ used := by
      rw [hP_eq]; exact Finset.image_subset_image (Finset.subset_univ Aminus_sub)
    let Z : Finset V := F \ U_S
    have hUS_sub_F : U_S ⊆ F := by
      rw [hUS_eq]
      intro z hz
      obtain ⟨l, _, hzl⟩ := Finset.mem_biUnion.mp hz
      by_cases ho : isOut l
      · simp only [choices, ho, ↓reduceIte, Finset.mem_filter] at hzl; exact hzl.1
      · simp only [choices, ho, ↓reduceIte, Finset.mem_filter] at hzl; exact hzl.1
    have hZ_card : n ≤ Z.card := by
      rw [Finset.card_sdiff_of_subset hUS_sub_F, hF_card]
      omega
    have hZ_no_in : ∀ z ∈ Z, ∀ x ∈ Pminus, ¬ G.Adj z x := by
      intro z hz x hx hadj
      obtain ⟨q, hqU, rfl⟩ := Finset.mem_image.mp hx
      have hqAm : q ∈ Aminus_sub := hAm_sub_eq_U ▸ hqU
      obtain ⟨lm, hlm, hlm_par⟩ := Finset.mem_image.mp hqAm
      have hlmS : lm ∈ S := (Finset.mem_filter.mp hlm).1
      have hlmNout : ¬ isOut lm := (Finset.mem_filter.mp hlm).2
      have hzF : z ∈ F := (Finset.mem_sdiff.mp hz).1
      have hz_ch : z ∈ choices lm := by
        simp only [choices, hlmNout, ↓reduceIte, Finset.mem_filter, hlm_par]
        exact ⟨hzF, hadj⟩
      exact (Finset.mem_sdiff.mp hz).2 (hUS_eq ▸ Finset.subset_biUnion_of_mem choices hlmS hz_ch)
    let R : Finset V := Finset.univ \ (Z ∪ Pminus)
    have hZP_disj : Disjoint Z Pminus := Finset.disjoint_left.mpr fun z hzZ hzP =>
      (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hzZ).1).2 (hP_sub_used hzP)
    have hR_card : R.card ≤ n - 7 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_union_of_disjoint hZP_disj,
        Finset.card_univ, hV, hP_card]
      omega
    have hP_in_ge2 : ∀ x ∈ Pminus, 2 ≤ (Pminus.filter (fun u => G.Adj u x)).card := by
      intro x hx
      have hsub : Finset.univ.filter (fun u : V => G.Adj u x) ⊆
          R.filter (fun u => G.Adj u x) ∪ Pminus.filter (fun u => G.Adj u x) := by
        intro u hu
        have hux : G.Adj u x := (Finset.mem_filter.mp hu).2
        by_cases huP : u ∈ Pminus
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨huP, hux⟩)
        · refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩, hux⟩)
          intro huZP
          rcases Finset.mem_union.mp huZP with huZ | huP'
          · exact hZ_no_in u huZ x hx hux
          · exact huP huP'
      have hc := Finset.card_le_card hsub
      have hcu := hc.trans (Finset.card_union_le _ _)
      have hR_le : (R.filter (fun u => G.Adj u x)).card ≤ R.card := Finset.card_filter_le _ _
      have hdeg := (hSemi x).2
      omega
    have hP_sum10 : ∑ x ∈ Pminus, (Pminus.filter (fun u => G.Adj u x)).card = 10 := by
      have h2 := two_mul_sum_inDeg_finset hG Pminus
      rw [hP_card] at h2
      omega
    have hP_in_eq2 : ∀ x ∈ Pminus, (Pminus.filter (fun u => G.Adj u x)).card = 2 := by
      intro x hx
      have her := Finset.add_sum_erase Pminus (fun y => (Pminus.filter (fun u => G.Adj u y)).card) hx
      have hrest : ∑ y ∈ Pminus.erase x, (Pminus.filter (fun u => G.Adj u y)).card ≥
          ∑ _y ∈ Pminus.erase x, 2 :=
        Finset.sum_le_sum fun y hy => hP_in_ge2 y (Finset.mem_of_mem_erase hy)
      rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem hx, hP_card] at hrest
      have hx2 := hP_in_ge2 x hx
      omega
    have hR_all_adj : ∀ w ∈ R, ∀ x ∈ Pminus, G.Adj w x := by
      intro w hw x hx
      have hsub : Finset.univ.filter (fun u : V => G.Adj u x) ⊆
          R.filter (fun u => G.Adj u x) ∪ Pminus.filter (fun u => G.Adj u x) := by
        intro u hu
        have hux : G.Adj u x := (Finset.mem_filter.mp hu).2
        by_cases huP : u ∈ Pminus
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨huP, hux⟩)
        · refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩, hux⟩)
          intro huZP
          rcases Finset.mem_union.mp huZP with huZ | huP'
          · exact hZ_no_in u huZ x hx hux
          · exact huP huP'
      have hcu := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have hdeg := (hSemi x).2
      have hx2 := hP_in_eq2 x hx
      have hR_ge : R.card ≤ (R.filter (fun u => G.Adj u x)).card := by omega
      have hR_eq : R.filter (fun u => G.Adj u x) = R :=
        eq_of_subset_of_card_ge (Finset.filter_subset _ _) hR_ge
      have hw' : w ∈ R.filter (fun u => G.Adj u x) := hR_eq.symm ▸ hw
      exact (Finset.mem_filter.mp hw').2
    apply hNotBad
    refine ⟨hP_card, hP_in_eq2, fun w hw x hx y hy => ?_⟩
    by_cases hwZ : w ∈ Z
    · have hxw : G.Adj x w := by
        have hne' : x ≠ w := fun heq => hw (heq ▸ hx)
        rcases adj_or_rev_tourn hG hne' with h | h
        · exact h
        · exact absurd h (hZ_no_in w hwZ x hx)
      have hyw : G.Adj y w := by
        have hne' : y ≠ w := fun heq => hw (heq ▸ hy)
        rcases adj_or_rev_tourn hG hne' with h | h
        · exact h
        · exact absurd h (hZ_no_in w hwZ y hy)
      exact ⟨fun _ => hyw, fun _ => hxw⟩
    · have hwR : w ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => by
        rcases Finset.mem_union.mp h with h1 | h2
        · exact hwZ h1
        · exact hw h2⟩
      have hwx := hR_all_adj w hwR x hx
      have hwy := hR_all_adj w hwR y hy
      exact ⟨fun h => absurd h (not_adj_rev_tourn hG hwx),
             fun h => absurd h (not_adj_rev_tourn hG hwy)⟩
  -- Apply Hall's Marriage Theorem!
  obtain ⟨gL, hgL_inj, hgL_mem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_exists_injective choices).mp hHall
  have hgL_F : ∀ l : Lsub, gL l ∉ used := by
    intro l
    have h := hgL_mem l
    by_cases ho : isOut l
    · simp only [choices, ho, ↓reduceIte, Finset.mem_filter, F, Finset.mem_sdiff] at h
      exact h.1.2
    · simp only [choices, ho, ↓reduceIte, Finset.mem_filter, F, Finset.mem_sdiff] at h
      exact h.1.2
  have hgL_out : ∀ l : Lsub, isOut l → G.Adj (fc (parent l)) (gL l) := by
    intro l ho
    have h := hgL_mem l
    simp only [choices, ho, ↓reduceIte, Finset.mem_filter] at h
    exact h.2
  have hgL_in : ∀ l : Lsub, D.Adj l.val (parent l).val → G.Adj (gL l) (fc (parent l)) := by
    intro l hin
    have hno : ¬ isOut l := (hO.2 _ _ (hparent l)).mp hin
    have h := hgL_mem l
    simp only [choices, hno, ↓reduceIte, Finset.mem_filter] at h
    exact h.2
  let g : W → V := fun w => if hw : T.degree w = 1 then gL ⟨w, hw⟩ else fc ⟨w, hw⟩
  refine ⟨⟨g, ?_⟩, ?_⟩
  · intro x y hxy
    by_cases hx : T.degree x = 1 <;> by_cases hy : T.degree y = 1
    · exact (no_adjacent_leaves T hT hc_ne (a := ⟨x, hx⟩) (b := ⟨y, hy⟩) (hO.1 _ _ hxy)).elim
    · let l : Lsub := ⟨x, hx⟩
      have e : y = (parent l).val := unique_neighbor T hx (hO.1 _ _ hxy) (hparent l)
      have e' : (⟨y, hy⟩ : Csub) = parent l := Subtype.ext e
      have h' : D.Adj l.val (parent l).val := e ▸ hxy
      simp only [g, hx, hy, ↓reduceDIte, e']
      exact hgL_in l h'
    · let l : Lsub := ⟨y, hy⟩
      have e : x = (parent l).val := unique_neighbor T hy (hO.1 _ _ hxy).symm (hparent l)
      have e' : (⟨x, hx⟩ : Csub) = parent l := Subtype.ext e
      have h' : isOut l := by change D.Adj (parent l).val y; rwa [← e]
      simp only [g, hx, hy, ↓reduceDIte, e']
      exact hgL_out l h'
    · simp only [g, hx, hy, ↓reduceDIte]
      exact f.map_adj' (u := ⟨x, hx⟩) (v := ⟨y, hy⟩) hxy
  · intro x y hEq
    change g x = g y at hEq
    by_cases hx : T.degree x = 1 <;> by_cases hy : T.degree y = 1
    · simp only [g, hx, hy, ↓reduceDIte] at hEq
      exact congrArg Subtype.val (hgL_inj hEq)
    · simp only [g, hx, hy, ↓reduceDIte] at hEq
      let y_sub : Csub := ⟨y, hy⟩
      exact (hgL_F ⟨x, hx⟩ (hEq ▸ Finset.mem_image_of_mem fc (Finset.mem_univ y_sub))).elim
    · simp only [g, hx, hy, ↓reduceDIte] at hEq
      let x_sub : Csub := ⟨x, hx⟩
      exact (hgL_F ⟨y, hy⟩ (hEq.symm ▸ Finset.mem_image_of_mem fc (Finset.mem_univ x_sub))).elim
    · simp only [g, hx, hy, ↓reduceDIte] at hEq
      exact congrArg Subtype.val (hfc_inj hEq)

private lemma embeds_alpha_four_singleton_half {n : ℕ} (hn : 12 ≤ n)
    {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W) [DecidableRel D.Adj]
    (hW : Fintype.card W = n) (hD : IsOrientedTree D)
    {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]
    (hV : Fintype.card V = 2 * n - 2) (hG : G.IsTournament)
    (hSemi : ∀ v : V, n - 5 ≤ (Finset.univ.filter (G.Adj v)).card ∧
                      n - 5 ≤ (Finset.univ.filter (fun u => G.Adj u v)).card)
    (hk10 :
      let Lset := Finset.univ.filter (fun w : W =>
        (Finset.univ.filter (fun z : W => D.Adj w z ∨ D.Adj z w)).card = 1)
      10 ≤ Lset.card)
    (hcore2 :
      let Lset := Finset.univ.filter (fun w : W =>
        (Finset.univ.filter (fun z : W => D.Adj w z ∨ D.Adj z w)).card = 1)
      2 ≤ n - Lset.card)
    (hPureSing :
      let Lset := Finset.univ.filter (fun w : W =>
        (Finset.univ.filter (fun z : W => D.Adj w z ∨ D.Adj z w)).card = 1)
      let Cset := Finset.univ.filter (fun w : W =>
        (Finset.univ.filter (fun z : W => D.Adj w z ∨ D.Adj z w)).card ≠ 1)
      ∀ p ∈ Cset, (Lset.filter (fun l => D.Adj p l)).card +
                  (Lset.filter (fun l => D.Adj l p)).card ≤ 1)
    (hKp_le :
      let Lset := Finset.univ.filter (fun w : W =>
        (Finset.univ.filter (fun z : W => D.Adj w z ∨ D.Adj z w)).card = 1)
      let Cset := Finset.univ.filter (fun w : W =>
        (Finset.univ.filter (fun z : W => D.Adj w z ∨ D.Adj z w)).card ≠ 1)
      (∑ p ∈ Cset, (Lset.filter (fun l => D.Adj p l)).card) ≤
      (∑ q ∈ Cset, (Lset.filter (fun l => D.Adj l q)).card)) :
    Embeds D G := by
  classical
  let Lset := Finset.univ.filter (fun w : W =>
    (Finset.univ.filter (fun z : W => D.Adj w z ∨ D.Adj z w)).card = 1)
  let Cset := Finset.univ.filter (fun w : W =>
    (Finset.univ.filter (fun z : W => D.Adj w z ∨ D.Adj z w)).card ≠ 1)
  let kp := fun p : W => (Lset.filter (fun l => D.Adj p l)).card
  let km := fun q : W => (Lset.filter (fun l => D.Adj l q)).card
  have hpart : Lset.card = ∑ p ∈ Cset, (kp p + km p) := leaf_partition_sum D hW hD hcore2
  have hsum_split : Lset.card = (∑ p ∈ Cset, kp p) + (∑ q ∈ Cset, km q) := by
    rw [hpart, Finset.sum_add_distrib]
  change 10 ≤ Lset.card at hk10
  change ∀ p ∈ Cset, kp p + km p ≤ 1 at hPureSing
  change (∑ p ∈ Cset, kp p) ≤ (∑ q ∈ Cset, km q) at hKp_le
  have hSemi4 : ∀ v : V, n - 1 - 4 ≤ (Finset.univ.filter (G.Adj v)).card ∧
                          n - 1 - 4 ≤ (Finset.univ.filter (fun u => G.Adj u v)).card := by
    intro v; simpa [Nat.sub_sub] using hSemi v
  by_cases hKp0 : (∑ p ∈ Cset, kp p) = 0
  · obtain ⟨r0, hr0C, hr0_1⟩ : ∃ r0 ∈ Cset, 1 ≤ km r0 := by
      by_contra! h0
      have hs0 : ∑ q ∈ Cset, km q = 0 := Finset.sum_eq_zero fun q hq => by have := h0 q hq; omega
      omega
    refine embeds_of_master_hall_criterion (a := 4) (by omega) (by decide) D hW hD
      G hV hG hSemi4 (by exact le_trans (by decide) hk10) hcore2 r0 (Finset.mem_filter.mp hr0C).2 false ?_
    dsimp only
    intro d hd _ Aplus Aminus hAp hAm hDisj _ hr0_not _ _ hMAp hMAm
    show (∑ p ∈ Aplus, kp p) + (∑ q ∈ Aminus, km q) < Lset.card - d
    by_cases hd0 : d = 0
    · subst hd0
      have hom := disjoint_omission_in Cset Aplus Aminus kp km hAp hAm hDisj hr0C (hr0_not rfl)
      have hlt : (∑ p ∈ Aplus, kp p) + (∑ q ∈ Aminus, km q) < Lset.card := by
        have := hr0_1; omega
      simpa using hlt
    · have hs1 : ∑ p ∈ Aplus, kp p = 0 := by
        have hle : ∑ p ∈ Aplus, kp p ≤ ∑ p ∈ Cset, kp p := Finset.sum_le_sum_of_subset hAp
        omega
      have hs2 : ∑ q ∈ Aminus, km q ≤ Aminus.card := by
        calc ∑ q ∈ Aminus, km q ≤ ∑ _q ∈ Aminus, 1 := Finset.sum_le_sum fun q hq => by
              have := hPureSing q (hAm hq); omega
          _ = Aminus.card := by simp
      by_cases hd1 : d = 1
      · subst hd1; have := card_le_five_of_master_two hMAm; omega
      by_cases hd2 : d = 2
      · subst hd2; have := card_le_three_of_master_four_two hMAm; omega
      · have hd3 : d = 3 := by omega
        subst hd3; have := card_le_one_of_master_four_three hMAm; omega
  · by_cases hSpec : Lset.card = 10 ∧ (∑ p ∈ Cset, kp p) = 5
    · exact embeds_alpha_four_k10_five_five hn D hW hD G hV hG hSemi hSpec.1 hPureSing hSpec.2
    · obtain ⟨r0, hr0C, hr0_1⟩ : ∃ r0 ∈ Cset, 1 ≤ kp r0 := by
        by_contra! h0
        have hs0 : ∑ p ∈ Cset, kp p = 0 := Finset.sum_eq_zero fun p hp => by have := h0 p hp; omega
        exact hKp0 hs0
      refine embeds_of_master_hall_criterion (a := 4) (by omega) (by decide) D hW hD
        G hV hG hSemi4 (by exact le_trans (by decide) hk10) hcore2 r0 (Finset.mem_filter.mp hr0C).2 true ?_
      dsimp only
      intro d hd _ Aplus Aminus hAp hAm hDisj hr0_not _ _ _ hMAp hMAm
      show (∑ p ∈ Aplus, kp p) + (∑ q ∈ Aminus, km q) < Lset.card - d
      by_cases hd0 : d = 0
      · subst hd0
        have hom := disjoint_omission_out Cset Aplus Aminus kp km hAp hAm hDisj hr0C (hr0_not rfl)
        have hlt : (∑ p ∈ Aplus, kp p) + (∑ q ∈ Aminus, km q) < Lset.card := by
          have := hr0_1; omega
        simpa using hlt
      · have hs1_c : ∑ p ∈ Aplus, kp p ≤ Aplus.card := by
          calc ∑ p ∈ Aplus, kp p ≤ ∑ _p ∈ Aplus, 1 := Finset.sum_le_sum fun p hp => by
                have := hPureSing p (hAp hp); omega
            _ = Aplus.card := by simp
        have hs2_c : ∑ q ∈ Aminus, km q ≤ Aminus.card := by
          calc ∑ q ∈ Aminus, km q ≤ ∑ _q ∈ Aminus, 1 := Finset.sum_le_sum fun q hq => by
                have := hPureSing q (hAm hq); omega
            _ = Aminus.card := by simp
        by_cases hd1 : d = 1
        · subst hd1
          have hAp5 := card_le_five_of_master_two hMAp
          have hAm5 := card_le_five_of_master_two hMAm
          have hAp_er : Aplus ⊆ Cset.erase r0 := fun x hx =>
            Finset.mem_erase.mpr ⟨fun heq => hr0_not rfl (heq ▸ hx), hAp hx⟩
          have hs1_rem : ∑ p ∈ Aplus, kp p ≤ ∑ p ∈ Cset.erase r0, kp p :=
            Finset.sum_le_sum_of_subset hAp_er
          have her_eq := Finset.add_sum_erase Cset kp hr0C
          have hs2_all : ∑ q ∈ Aminus, km q ≤ ∑ q ∈ Cset, km q :=
            Finset.sum_le_sum_of_subset hAm
          omega
        by_cases hd2 : d = 2
        · subst hd2
          have := card_le_three_of_master_four_two hMAp
          have := card_le_three_of_master_four_two hMAm
          omega
        · have hd3 : d = 3 := by omega
          subst hd3
          have := card_le_one_of_master_four_three hMAp
          have := card_le_one_of_master_four_three hMAm
          omega

end SumnerAlphaFour

section

open SimpleGraph Digraph SumnerUniversalTournamentConjecture Finset

theorem OMA.solution :
    OMA.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R1_H3_R1_H3_R1_H2_R1_H2_R1.H1 := by
  classical
  intro n _ W _ _ D _ hW hD L hcore2 V _ _ G _ hV hG ⟨hk10, hSing, hSemi⟩
  have hn12 : 12 ≤ n := by dsimp [L] at hk10 hcore2; omega
  let Lset := Finset.univ.filter (fun w : W =>
    (Finset.univ.filter (fun z : W => D.Adj w z ∨ D.Adj z w)).card = 1)
  let Cset := Finset.univ.filter (fun w : W =>
    (Finset.univ.filter (fun z : W => D.Adj w z ∨ D.Adj z w)).card ≠ 1)
  let kp := fun p : W => (Lset.filter (fun l => D.Adj p l)).card
  let km := fun q : W => (Lset.filter (fun l => D.Adj l q)).card
  have hPureSing : ∀ p ∈ Cset, kp p + km p ≤ 1 := fun p hp => by
    have hp' := hSing p (by simpa [Cset] using hp)
    simpa [kp, km, Lset] using hp'
  by_cases hKp_le : (∑ p ∈ Cset, kp p) ≤ (∑ q ∈ Cset, km q)
  · exact embeds_alpha_four_singleton_half hn12 D hW hD G hV hG hSemi hk10 hcore2 hPureSing hKp_le
  · let Drev : Digraph W := ⟨fun x y => D.Adj y x⟩
    let Grev : Digraph V := ⟨fun x y => G.Adj y x⟩
    have hDrev : IsOrientedTree Drev := by
      obtain ⟨T, hT, hO⟩ := hD
      exact ⟨T, hT, fun u v h => (hO.1 v u h).symm, fun u v h => hO.2 v u h.symm⟩
    have hGrev : Grev.IsTournament := ⟨fun v => hG.1 v, fun u v huv => hG.2 v u huv.symm⟩
    have hSemi_rev : ∀ v : V, n - 5 ≤ (Finset.univ.filter (Grev.Adj v)).card ∧
                              n - 5 ≤ (Finset.univ.filter (fun u => Grev.Adj u v)).card := by
      intro v
      have h1 : Finset.univ.filter (Grev.Adj v) = Finset.univ.filter (fun u => G.Adj u v) := by
        ext u; simp [Grev]
      have h2 : Finset.univ.filter (fun u => Grev.Adj u v) = Finset.univ.filter (G.Adj v) := by
        ext u; simp [Grev]
      rw [h1, h2]
      exact ⟨(hSemi v).2, (hSemi v).1⟩
    have hLrev_eq : Finset.univ.filter (fun w : W =>
        (Finset.univ.filter (fun z : W => Drev.Adj w z ∨ Drev.Adj z w)).card = 1) = Lset := by
      ext w
      simp only [Lset, Finset.mem_filter, Finset.mem_univ, true_and]
      have hcongr : Finset.univ.filter (fun z : W => Drev.Adj w z ∨ Drev.Adj z w) =
          Finset.univ.filter (fun z : W => D.Adj w z ∨ D.Adj z w) := by
        ext z; simp [Drev, or_comm]
      rw [hcongr]
    have hCrev_eq : Finset.univ.filter (fun w : W =>
        (Finset.univ.filter (fun z : W => Drev.Adj w z ∨ Drev.Adj z w)).card ≠ 1) = Cset := by
      ext w
      simp only [Cset, Finset.mem_filter, Finset.mem_univ, true_and]
      have hcongr : Finset.univ.filter (fun z : W => Drev.Adj w z ∨ Drev.Adj z w) =
          Finset.univ.filter (fun z : W => D.Adj w z ∨ D.Adj z w) := by
        ext z; simp [Drev, or_comm]
      rw [hcongr]
    have hEmbeds_of_rev : Embeds Drev Grev → Embeds D G := by
      rintro ⟨f, hf⟩
      exact ⟨⟨f, fun {a b} hab => f.map_adj' (u := b) (v := a) hab⟩, hf⟩
    apply hEmbeds_of_rev
    refine embeds_alpha_four_singleton_half hn12 Drev hW hDrev Grev hV hGrev hSemi_rev
      (by rw [hLrev_eq]; exact hk10) (by rw [hLrev_eq]; exact hcore2) ?_ ?_
    · dsimp only
      rw [hLrev_eq, hCrev_eq]
      intro p hp
      change km p + kp p ≤ 1
      have := hPureSing p hp
      omega
    · dsimp only
      rw [hLrev_eq, hCrev_eq]
      have h1 : (∑ p ∈ Cset, (Lset.filter (fun l => Drev.Adj p l)).card) = ∑ p ∈ Cset, km p := rfl
      have h2 : (∑ q ∈ Cset, (Lset.filter (fun l => Drev.Adj l q)).card) = ∑ q ∈ Cset, kp q := rfl
      rw [h1, h2]
      omega

end
