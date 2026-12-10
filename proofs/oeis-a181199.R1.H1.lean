import OMAReductions.R_oeis_a181199_R1
import Mathlib

/-!
The three-row count is split just before the last cell of the middle row.
The prefix is a straight shifted tableau and the suffix is a chain.
The two consecutive sums of shifted hook products telescope.

The prefix and shifted hook arguments are adapted from oeis-a181198.
-/

namespace A181199

open scoped BigOperators

abbrev Row (r : Nat) := Fin r → Nat

def Legal {r : Nat} (n : Nat) (x : Row r) : Prop :=
  (∀ i, x i ≤ n) ∧ ∀ i j, i < j →
    x j < x i ∨ (x j = 0 ∧ x i = 0) ∨ (x j = n ∧ x i = n)
abbrev Cell (r n : ℕ) := Fin r × Fin n

inductive CellEdge {r n : ℕ} : Cell r n → Cell r n → Prop
  | right (i : Fin r) (j k : Fin n) (h : j.val + 1 = k.val) : CellEdge (i,j) (i,k)
  | down (i l : Fin r) (j : Fin n) (h : i.val + 1 = l.val) : CellEdge (i,j) (l,j)
  | downRight (i l : Fin r) (j k : Fin n) (h : i.val + 1 = l.val)
      (v : j.val + 1 = k.val) : CellEdge (i,j) (l,k)
  | downLeft (i l : Fin r) (j k : Fin n) (h : i.val + 1 = l.val)
      (v : j.val + 1 = k.val) : CellEdge (i,k) (l,j)

def ClosedPrefix {r n : ℕ} (S : Cell r n → Prop) :=
  ∀ ⦃p q⦄, CellEdge p q → S q → S p

def RowCells {r : ℕ} (n : ℕ) (x : Row r) (p : Cell r n) := p.2.val < x p.1

private theorem from_adjacent {k : ℕ} {R : Fin k → Fin k → Prop}
    (trans : ∀ a b c, R a b → R b c → R a c)
    (adj : ∀ a b, a.val + 1 = b.val → R a b)
    (a b : Fin k) (h : a.val < b.val) : R a b := by
  obtain ⟨b,hb⟩ := b
  induction b with
  | zero => exact (Nat.not_lt_zero _ h).elim
  | succ b ih =>
    change a.val < b+1 at h
    by_cases e : a.val = b
    · exact adj _ _ (by simp [e])
    · exact trans _ ⟨b,by omega⟩ _ (ih (by omega) (show a.val < b by omega))
        (adj _ _ rfl)

private theorem width_exists {r n : ℕ} (S : Cell r n → Prop) (i : Fin r) :
    ∃ b : ℕ, ∀ j : Fin n, b ≤ j.val → ¬S (i,j) :=
  ⟨n, fun j hj => (Nat.not_le_of_gt j.isLt hj).elim⟩

noncomputable def prefixWidth {r n : ℕ} (S : Cell r n → Prop) (i : Fin r) : ℕ := by
  classical
  exact Nat.find (width_exists S i)

theorem prefixWidth_le {r n : ℕ} (S : Cell r n → Prop) (i : Fin r) :
    prefixWidth S i ≤ n := by
  classical
  exact Nat.find_min' (width_exists S i) (fun j hj => (Nat.not_le_of_gt j.isLt hj).elim)

theorem mem_iff_width {r n : ℕ} {S : Cell r n → Prop} (hs : ClosedPrefix S)
    (i : Fin r) (j : Fin n) : S (i,j) ↔ j.val < prefixWidth S i := by
  classical
  constructor
  · intro hit
    apply Nat.lt_of_not_ge
    intro h
    exact Nat.find_spec (width_exists S i) j h hit
  · intro hj
    by_contra miss
    have cap : ∀ k : Fin n, j.val ≤ k.val → ¬S (i,k) := by
      intro k le hit
      rcases Nat.eq_or_lt_of_le le with eq | lt
      · exact miss ((show j = k from Fin.ext eq) ▸ hit)
      · apply miss
        exact from_adjacent (R := fun a b => S (i,b) → S (i,a))
          (fun _ _ _ f g v => f (g v)) (fun a b h => hs (.right i a b h)) j k lt hit
    exact (Nat.not_le_of_gt hj) (Nat.find_min' (width_exists S i) cap)

theorem rowCells_closed {r n : ℕ} {x : Row r} (h : Legal n x) :
    ClosedPrefix (RowCells n x) := by
  intro p q edge hit
  cases edge with
  | right i j k hk => change k.val < x i at hit; change j.val < x i; omega
  | down i l j hi =>
    change j.val < x l at hit
    change j.val < x i
    rcases h.2 i l (show i.val < l.val by omega) with a | a | a <;> omega
  | downRight i l j k hi hk =>
    change k.val < x l at hit
    change j.val < x i
    rcases h.2 i l (show i.val < l.val by omega) with a | a | a <;> omega
  | downLeft i l j k hi hk =>
    change j.val < x l at hit
    change k.val < x i
    have kb := k.isLt
    rcases h.2 i l (show i.val < l.val by omega) with a | a | a <;> omega

theorem width_legal {r n : ℕ} {S : Cell r n → Prop} (h : ClosedPrefix S) :
    Legal n (prefixWidth S) := by
  let x := prefixWidth S
  have bound (i : Fin r) : x i ≤ n := prefixWidth_le S i
  let R := fun i l : Fin r => x l < x i ∨ (x l = 0 ∧ x i = 0) ∨ (x l = n ∧ x i = n)
  have adj (i l : Fin r) (hi : i.val+1 = l.val) : R i l := by
    change x l < x i ∨ (x l = 0 ∧ x i = 0) ∨ (x l = n ∧ x i = n)
    have bi := bound i
    have bl := bound l
    by_cases zero : x l = 0
    · omega
    let j : Fin n := ⟨x l-1, by omega⟩
    have yes := (mem_iff_width h l j).2 (show j.val < x l by dsimp [j]; omega)
    have above : j.val < x i := (mem_iff_width h i j).1 (h (.down i l j hi) yes)
    by_cases full : x l = n
    · dsimp [j] at above; omega
    · let k : Fin n := ⟨x l,by omega⟩
      have v : j.val+1=k.val := by dsimp [j,k]; omega
      exact Or.inl ((mem_iff_width h i k).1 (h (.downLeft i l j k hi v) yes))
  refine ⟨bound, fun i l lt => from_adjacent (R := R) ?_ adj i l lt⟩
  intro a b c ab bc
  dsimp [R] at ab bc ⊢
  omega

structure IsFilling {r n : ℕ} (M : Cell r n → ℕ) : Prop where
  bounds : ∀ p, 1 ≤ M p ∧ M p ≤ r*n
  inj : Function.Injective M
  increasing : ∀ ⦃p q⦄, CellEdge p q → M p < M q

private noncomputable def labelEquiv {r n : ℕ} (M : Cell r n → ℕ) (h : IsFilling M) :
    Cell r n ≃ Fin (r*n) := by
  let f (p : Cell r n) : Fin (r*n) := ⟨M p-1, by have := h.bounds p; omega⟩
  apply Equiv.ofBijective f
  apply (Fintype.bijective_iff_injective_and_card f).2
  refine ⟨?_, by simp [Cell]⟩
  intro p q eq
  have ep := h.bounds p
  have eq' := h.bounds q
  have e : M p-1 = M q-1 := congrArg Fin.val eq
  exact h.inj (by omega)

private theorem labelEquiv_val {r n : ℕ} {M : Cell r n → ℕ} (h : IsFilling M) (p : Cell r n) :
    (labelEquiv M h p).val = M p-1 := rfl

theorem label_exists {r n : ℕ} {M : Cell r n → ℕ} (h : IsFilling M) (t : ℕ) (ht : t < r*n) :
    ∃ p, M p = t+1 := by
  obtain ⟨p,hp⟩ := (labelEquiv M h).surjective ⟨t,ht⟩
  have eq := congrArg Fin.val hp
  rw [labelEquiv_val] at eq
  change M p - 1 = t at eq
  have := (h.bounds p).1
  exact ⟨p, by omega⟩

def below {r n : ℕ} (M : Cell r n → ℕ) (t : ℕ) (p : Cell r n) := M p ≤ t

theorem below_closed {r n : ℕ} {M : Cell r n → ℕ} (h : IsFilling M) (t : ℕ) :
    ClosedPrefix (below M t) := fun _ _ edge hit => Nat.le_trans (Nat.le_of_lt (h.increasing edge)) hit

noncomputable def widths {r n : ℕ} (M : Cell r n → ℕ) (t : ℕ) := prefixWidth (below M t)

theorem below_widths {r n : ℕ} {M : Cell r n → ℕ} (h : IsFilling M) (t : ℕ) (p : Cell r n) :
    M p ≤ t ↔ RowCells n (widths M t) p := mem_iff_width (below_closed h t) p.1 p.2

structure OnCells {r n : ℕ} (S : Cell r n → Prop) (k : ℕ) (L : Subtype S → ℕ) : Prop where
  bounds : ∀ p, 1 ≤ L p ∧ L p ≤ k
  inj : Function.Injective L
  inc : ∀ p q, CellEdge p.val q.val → L p < L q

def Remainder {r n : ℕ} (S : Cell r n → Prop) (v p : Cell r n) := ¬S p ∧ p ≠ v

structure AtCut {r n : ℕ} (S : Cell r n → Prop) (v : Cell r n) (k : ℕ)
    (M : Cell r n → ℕ) : Prop extends IsFilling M where
  rank : M v=k+1
  before : ∀ p, S p ↔ M p < M v

private theorem past_rank {r n k : ℕ} {S : Cell r n → Prop} {v : Cell r n}
    {M : Cell r n → ℕ} (h : AtCut S v k M) (p : Subtype (Remainder S v)) : k+1 < M p := by
  have ge := mt (h.before p).2 p.property.1
  have ne : M p ≠ M v := fun eq => p.property.2 (h.inj eq)
  have := h.rank
  omega

private theorem left_restriction {r n k : ℕ} {S : Cell r n → Prop} {v : Cell r n}
    {M : Cell r n → ℕ} (h : AtCut S v k M) : OnCells S k (fun p => M p) := by
  refine ⟨fun p => ⟨(h.bounds p).1,?_⟩, fun _ _ e => Subtype.ext (h.inj e),
    fun _ _ e => h.increasing e⟩
  have := (h.before p).1 p.property
  have := h.rank
  omega

private theorem right_restriction {r n k : ℕ} {S : Cell r n → Prop} {v : Cell r n}
    {M : Cell r n → ℕ} (h : AtCut S v k M) :
    OnCells (Remainder S v) (r*n-(k+1)) (fun p => M p-(k+1)) := by
  refine ⟨?_,?_,?_⟩
  · intro p
    have := past_rank h p
    have := (h.bounds p).2
    omega
  · intro p q eq
    apply Subtype.ext
    apply h.inj
    have := past_rank h p
    have := past_rank h q
    dsimp at eq
    omega
  · intro p q e
    have := past_rank h p
    have := h.increasing e
    omega

private noncomputable def glue {r n : ℕ} {S : Cell r n → Prop} {v : Cell r n} (k : ℕ)
    (L : Subtype S → ℕ) (R : Subtype (Remainder S v) → ℕ) (p : Cell r n) : ℕ := by
  classical
  exact if sp : S p then L ⟨p,sp⟩ else if eq : p=v then k+1 else k+1+R ⟨p,sp,eq⟩

private theorem glue_valid {r n k : ℕ} {S : Cell r n → Prop} {v : Cell r n} (hk : k < r*n)
    (hS : ClosedPrefix S) (miss : ¬S v) (ready : ClosedPrefix (fun p => S p ∨ p=v))
    {L : Subtype S → ℕ} {R : Subtype (Remainder S v) → ℕ}
    (hL : OnCells S k L) (hR : OnCells (Remainder S v) (r*n-(k+1)) R) :
    AtCut S v k (glue k L R) := by
  classical
  have pre (p) (h : S p) : glue k L R p=L ⟨p,h⟩ := by simp [glue,h]
  have mid : glue k L R v=k+1 := by simp [glue,miss]
  have post (p) (h : Remainder S v p) : glue k L R p=k+1+R ⟨p,h⟩ := by simp [glue,h.1,h.2]
  have splitAt (p : Cell r n) : S p ∨ p=v ∨ Remainder S v p := by unfold Remainder; tauto
  refine ⟨⟨?_,?_,?_⟩,mid,?_⟩
  · intro p
    rcases splitAt p with h | rfl | h
    · rw [pre p h]; have := hL.bounds ⟨p,h⟩; omega
    · rw [mid]; omega
    · rw [post p h]; have := hR.bounds ⟨p,h⟩; omega
  · intro p q eq
    rcases splitAt p with a | rfl | a <;> rcases splitAt q with b | rfl | b
    all_goals first | rfl | skip
    all_goals first | rw [pre _ a] at eq | rw [post _ a] at eq | rw [mid] at eq
    all_goals first | rw [pre _ b] at eq | rw [post _ b] at eq | try rw [mid] at eq
    all_goals first | exact congrArg Subtype.val (hL.inj eq) | exact congrArg Subtype.val (hR.inj (Nat.add_left_cancel eq)) | skip
    all_goals first | have := hL.bounds ⟨_,a⟩ | have := hR.bounds ⟨_,a⟩ | skip
    all_goals first | have := hL.bounds ⟨_,b⟩ | have := hR.bounds ⟨_,b⟩ | skip
    all_goals omega
  · intro p q edge
    rcases splitAt q with b | rfl | b
    · have a := hS edge b
      rw [pre _ a,pre _ b]
      exact hL.inc _ _ edge
    · have a := ready edge (Or.inr rfl)
      rcases a with a | eq
      · rw [pre _ a,mid]; have := hL.bounds ⟨_,a⟩; omega
      · subst p; cases edge <;> simp_all
    · rw [post _ b]
      rcases splitAt p with a | rfl | a
      · rw [pre _ a]; have := hL.bounds ⟨_,a⟩; omega
      · rw [mid]; have := hR.bounds ⟨_,b⟩; omega
      · rw [post _ a]; exact Nat.add_lt_add_left (hR.inc _ _ edge) _
  · intro p
    rw [mid]
    rcases splitAt p with a | rfl | a
    · rw [pre _ a]; have := hL.bounds ⟨_,a⟩; exact iff_of_true a (by omega)
    · simp [miss,mid]
    · rw [post _ a]; exact iff_of_false a.1 (by omega)

noncomputable def cutProductEquiv {r n k : ℕ} {S : Cell r n → Prop} {v : Cell r n}
    (hk : k < r*n) (hS : ClosedPrefix S) (miss : ¬S v)
    (ready : ClosedPrefix (fun p => S p ∨ p=v)) :
    {M // AtCut S v k M} ≃
      {L // OnCells S k L} × {R // OnCells (Remainder S v) (r*n-(k+1)) R} where
  toFun M := (⟨fun p => M.val p,left_restriction M.property⟩,
              ⟨fun p => M.val p-(k+1),right_restriction M.property⟩)
  invFun z := ⟨glue k z.1.val z.2.val,glue_valid hk hS miss ready z.1.property z.2.property⟩
  left_inv M := by
    apply Subtype.ext
    funext p
    change glue k _ _ p=M.val p
    by_cases a : S p
    · simp [glue,a]
    · by_cases eq : p=v
      · subst p; simp [glue,miss,M.property.rank]
      · simp only [glue,dif_neg a,dif_neg eq]
        have pos : k+1 < M.val p := past_rank M.property ⟨p,a,eq⟩
        omega
  right_inv z := by
    apply Prod.ext <;> apply Subtype.ext <;> funext p
    · change glue k z.1.val z.2.val p.val=z.1.val p
      simp [glue,p.property]
    · change glue k z.1.val z.2.val p.val-(k+1)=z.2.val p
      simp [glue,p.property.1,p.property.2]

theorem before_card {r n : ℕ} {M : Cell r n → ℕ} (h : IsFilling M) (v : Cell r n) :
    Fintype.card {p : Cell r n // M p < M v} = M v-1 := by
  let f (p : {p : Cell r n // M p < M v}) : Fin (M v-1) :=
    ⟨M p-1, by have := h.bounds p; have := p.property; omega⟩
  have bij : Function.Bijective f := by
    constructor
    · intro p q eq
      have val := congrArg Fin.val eq
      change M p.val-1 = M q.val-1 at val
      have := h.bounds p
      have := h.bounds q
      exact Subtype.ext (h.inj (by omega))
    · intro y
      have hy := y.isLt
      have hv := h.bounds v
      obtain ⟨p,hp⟩ := label_exists h y.val (by omega)
      exact ⟨⟨p,by omega⟩,Fin.ext (by change M p-1=y.val; omega)⟩
  rw [Fintype.card_congr (Equiv.ofBijective f bij), Fintype.card_fin]

/-- Cells of a shifted diagram in actual row and column coordinates. -/
def ShiftCell {r : ℕ} (x : Row r) := {p : Fin r × ℕ // p.1.val ≤ p.2 ∧ p.2 < p.1.val+x p.1}

def shiftCells {r n : ℕ} {x : Row r} (bound : ∀ i, x i ≤ n) :
    Subtype (RowCells n x) ≃ ShiftCell x where
  toFun p := ⟨(p.val.1,p.val.1.val+p.val.2.val),by
    have hp := p.property
    unfold RowCells at hp
    simp only [Nat.le_add_right, Nat.add_lt_add_iff_left, true_and]
    exact hp⟩
  invFun p := ⟨(p.val.1,⟨p.val.2-p.val.1.val,by have := p.property; have := bound p.val.1; omega⟩),
    by have := p.property; change p.val.2-p.val.1.val < x p.val.1; omega⟩
  left_inv p := by apply Subtype.ext; refine Prod.ext (by rfl) ?_; apply Fin.ext; simp
  right_inv p := by apply Subtype.ext; refine Prod.ext (by rfl) ?_; dsimp; have := p.property; omega

def ShiftEdge {r : ℕ} {x : Row r} (p q : ShiftCell x) : Prop :=
  (p.val.1=q.val.1 ∧ p.val.2+1=q.val.2) ∨ (p.val.1.val+1=q.val.1.val ∧ p.val.2=q.val.2)

structure ShiftLabels {r : ℕ} (x : Row r) (k : ℕ) (M : ShiftCell x → ℕ) : Prop where
  bounds : ∀ p, 1 ≤ M p ∧ M p ≤ k
  inj : Function.Injective M
  inc : ∀ p q, ShiftEdge p q → M p < M q

/-- A positive lower row ends strictly earlier in unshifted column coordinates. -/
def StrictRows {r : ℕ} (x : Row r) : Prop :=
  ∀ i l : Fin r, i.val+1=l.val → 0 < x l → x l < x i

private theorem shifted_to_source {r n : ℕ} {x : Row r} (b : ∀ i, x i ≤ n)
    {p q : Subtype (RowCells n x)} (e : ShiftEdge (shiftCells b p) (shiftCells b q)) :
    CellEdge p.val q.val := by
  obtain ⟨⟨i,j⟩,hp⟩ := p
  obtain ⟨⟨l,k⟩,hq⟩ := q
  rcases e with ⟨eq,h⟩ | ⟨u,v⟩
  · change i=l at eq
    subst l
    exact .right i j k (by change i.val+j.val+1=i.val+k.val at h; omega)
  · change i.val+1=l.val at u
    exact .downLeft i l k j u (by change i.val+j.val=l.val+k.val at v; omega)

private theorem source_to_shifted {r n : ℕ} {x : Row r} (b : ∀ i, x i ≤ n)
    (strict : StrictRows x) {M : ShiftCell x → ℕ}
    (inc : ∀ p q, ShiftEdge p q → M p < M q)
    (p q : Subtype (RowCells n x)) (e : CellEdge p.val q.val) :
    M (shiftCells b p) < M (shiftCells b q) := by
  have right (i : Fin r) (j k : Fin n) (v : j.val+1=k.val) (a : j.val < x i) (d : k.val < x i) :
      M (shiftCells b ⟨(i,j),a⟩) < M (shiftCells b ⟨(i,k),d⟩) :=
    inc _ _ (Or.inl ⟨rfl,by change i.val+j.val+1=i.val+k.val; omega⟩)
  have left (i l : Fin r) (j k : Fin n) (u : i.val+1=l.val) (v : j.val+1=k.val)
      (a : k.val < x i) (d : j.val < x l) :
      M (shiftCells b ⟨(i,k),a⟩) < M (shiftCells b ⟨(l,j),d⟩) :=
    inc _ _ (Or.inr ⟨u,by change i.val+k.val=l.val+j.val; omega⟩)
  have down (i l : Fin r) (j : Fin n) (u : i.val+1=l.val) (a : j.val < x i) (d : j.val < x l) :
      M (shiftCells b ⟨(i,j),a⟩) < M (shiftCells b ⟨(l,j),d⟩) := by
    have lt := strict i l u (by omega)
    let k : Fin n := ⟨j.val+1,by have := b i; omega⟩
    have ak : k.val < x i := by dsimp [k]; omega
    exact (right i j k rfl a ak).trans (left i l j k u rfl ak d)
  obtain ⟨p,hp⟩ := p
  obtain ⟨q,hq⟩ := q
  cases e with
  | right i j k v => exact right i j k v hp hq
  | downLeft i l j k u v => exact left i l j k u v hp hq
  | down i l j u => exact down i l j u hp hq
  | downRight i l j k u v =>
    have d : j.val < x l := by change k.val < x l at hq; omega
    exact (down i l j u hp d).trans (right l j k v d hq)

noncomputable def shiftedLabelsEquiv {r n k : ℕ} {x : Row r} (b : ∀ i, x i ≤ n)
    (strict : StrictRows x) :
    {L // OnCells (RowCells n x) k L} ≃ {M // ShiftLabels x k M} where
  toFun L := ⟨fun p => L.val ((shiftCells b).symm p),
    functor L⟩
  invFun M := ⟨fun p => M.val (shiftCells b p),
    ⟨fun p => M.property.bounds _, M.property.inj.comp (shiftCells b).injective,
      source_to_shifted b strict M.property.inc⟩⟩
  left_inv L := by apply Subtype.ext; funext p; simp
  right_inv M := by apply Subtype.ext; funext p; simp
where
  functor (L : {L // OnCells (RowCells n x) k L}) :
      ShiftLabels x k (fun p => L.val ((shiftCells b).symm p)) := by
    refine ⟨fun _ => L.property.bounds _, L.property.inj.comp (shiftCells b).symm.injective, ?_⟩
    intro p q e
    apply L.property.inc
    apply shifted_to_source b
    simpa only [Equiv.apply_symm_apply] using e

def rowsSigma {r n : ℕ} {x : Row r} (b : ∀ i, x i ≤ n) :
    Subtype (RowCells n x) ≃ (i : Fin r) × Fin (x i) where
  toFun p := ⟨p.val.1,⟨p.val.2.val,p.property⟩⟩
  invFun p := ⟨(p.1,⟨p.2.val,lt_of_lt_of_le p.2.isLt (b p.1)⟩),p.2.isLt⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem rowSize {r n : ℕ} {x : Row r} (b : ∀ i, x i ≤ n) [Fintype (Subtype (RowCells n x))] :
    Fintype.card (Subtype (RowCells n x)) = ∑ i, x i := by
  rw [Fintype.card_congr (rowsSigma b), Fintype.card_sigma]
  simp

abbrev ShiftTableaux {r : ℕ} (x : Row r) (k : ℕ) := {L // ShiftLabels x k L}

private instance shiftCellFinite {r : ℕ} (x : Row r) : Finite (ShiftCell x) := by
  let f (p : ShiftCell x) : (i : Fin r) × Fin (x i) :=
    ⟨p.val.1,⟨p.val.2-p.val.1.val,by have := p.property; omega⟩⟩
  apply Finite.of_injective f
  rintro ⟨⟨i,j⟩,a⟩ ⟨⟨l,k⟩,b⟩ eq
  have il : i=l := congrArg Sigma.fst eq
  subst l
  have jk := congrArg (fun s : (i : Fin r) × Fin (x i) => s.2.val) eq
  apply Subtype.ext
  apply Prod.ext (by rfl)
  change j-i.val=k-i.val at jk
  have aj : i.val ≤ j := a.1
  have bk : i.val ≤ k := b.1
  change j=k
  omega

private instance labelsFinite {r : ℕ} (x : Row r) (k : ℕ) : Finite (ShiftTableaux x k) := by
  let f (L : ShiftTableaux x k) (p : ShiftCell x) : Fin (k+1) := ⟨L.val p,by have := L.property.bounds p; omega⟩
  apply Finite.of_injective f
  intro L M eq
  apply Subtype.ext
  funext p
  exact congrArg Fin.val (congrFun eq p)

noncomputable def shiftedCount {r : ℕ} (x : Row r) (k : ℕ) := Nat.card (ShiftTableaux x k)


end A181199

namespace A181199.HookBranch

/-- Oriented denominator for a pair of strict positive row lengths. -/
def pair (x y : ℚ) := (x-y)*(x+y-1)
def upper (x y : ℚ) := (x-y-1)*(x+y)/pair x y
def lower (x y : ℚ) := (x-y+1)*(x+y)/pair x y

private theorem pair_ne {x y : ℚ} (h : y < x) (pos : 1 ≤ y) : pair x y ≠ 0 := by
  unfold pair
  exact mul_ne_zero (by linarith) (by linarith)

theorem two {a b : ℚ} (ab : b < a) (hb : 1 ≤ b) :
    a*upper a b+b*lower a b=a+b := by
  unfold upper lower
  field_simp [pair_ne ab hb]
  unfold pair
  ring

theorem three {a b c : ℚ} (ab : b < a) (bc : c < b) (hc : 1 ≤ c) :
    a*upper a b*upper a c + b*lower a b*upper b c + c*lower a c*lower b c=a+b+c := by
  unfold upper lower
  field_simp [pair_ne ab (hc.trans bc.le),pair_ne (bc.trans ab) hc,pair_ne bc hc]
  unfold pair
  ring

def skew (a b : ℚ) : ℚ := (a-b)/(a+b)

def normalized : List ℕ → ℚ
  | [] => 1
  | a::tail => ((a.factorial : ℚ)⁻¹ * (tail.map (fun b : ℕ => skew a b)).prod) * normalized tail

def hookValue (rows : List ℕ) : ℚ := (rows.sum.factorial : ℚ) * normalized rows

private theorem decrement_upper {x y : ℚ} (h : y < x) (hy : 1 ≤ y) :
    skew (x-1) y=skew x y * upper x y := by
  unfold skew upper pair
  field_simp [show x-y≠0 by linarith,show x+y≠0 by linarith,
    show x+y-1≠0 by linarith,show x-1+y≠0 by linarith]
  ring

private theorem decrement_lower {x y : ℚ} (h : y < x) (hy : 1 ≤ y) :
    skew x (y-1)=skew x y * lower x y := by
  unfold skew lower pair
  field_simp [show x-y≠0 by linarith,show x+y≠0 by linarith,
    show x+y-1≠0 by linarith,show x+(y-1)≠0 by linarith]
  ring

private theorem upper_prod (a : ℕ) (ys : List ℕ) (h : ∀ y∈ys, 1 ≤ y ∧ y < a+1) :
    (ys.map (fun y : ℕ => skew a y)).prod =
    (ys.map (fun y : ℕ => skew (a+1 : ℕ) y)).prod *
    (ys.map (fun y : ℕ => upper (a+1 : ℕ) y)).prod := by
  induction ys with
  | nil => simp
  | cons y ys ih =>
    have bounds := h y (by simp)
    have e := decrement_upper (x := ((a+1 : ℕ) : ℚ)) (y := (y:ℚ))
      (by exact_mod_cast bounds.2) (by exact_mod_cast bounds.1)
    simp only [Nat.cast_add_one,add_sub_cancel_right] at e
    simp only [List.map_cons,List.prod_cons,Nat.cast_add_one]
    rw [e,ih (fun y hy => h y (by simp [hy]))]
    push_cast
    ring

private theorem normalized_ratio (xs : List ℕ) (a : ℕ) (ys : List ℕ)
    (leftBig : ∀ x∈xs, a+1 < x) (rightSmall : ∀ y∈ys, 1 ≤ y ∧ y < a+1) :
    normalized (xs ++ a :: ys) =
      normalized (xs ++ (a+1) :: ys) * (a+1 : ℕ) *
      (xs.map (fun x : ℕ => lower x (a+1 : ℕ))).prod * (ys.map (fun y : ℕ => upper (a+1 : ℕ) y)).prod := by
  induction xs with
  | nil =>
    simp only [List.nil_append,List.map_nil,List.prod_nil,mul_one,normalized]
    rw [upper_prod a ys rightSmall, Nat.factorial_succ]
    push_cast
    field_simp
  | cons x xs ih =>
    have lt := leftBig x (by simp)
    have e := decrement_lower (x := (x:ℚ)) (y := ((a+1:ℕ) : ℚ))
      (by exact_mod_cast lt) (by exact_mod_cast (show 1 ≤ a+1 by omega))
    simp only [Nat.cast_add_one,add_sub_cancel_right] at e
    simp only [List.cons_append,normalized,List.map_append,List.prod_append,
      List.map_cons,List.prod_cons,Nat.cast_add_one]
    rw [e,ih (fun y hy => leftBig y (by simp [hy]))]
    push_cast
    ring

/-- A single row deletion in the shifted hook product, retaining a final zero row. -/
theorem hook_ratio (xs : List ℕ) (a : ℕ) (ys : List ℕ)
    (leftBig : ∀ x∈xs, a+1 < x) (rightSmall : ∀ y∈ys, 1 ≤ y ∧ y < a+1) :
    hookValue (xs ++ a :: ys) * ((xs ++ (a+1) :: ys).sum : ℚ) =
      hookValue (xs ++ (a+1) :: ys) * (a+1 : ℕ) *
      (xs.map (fun x : ℕ => lower x (a+1 : ℕ))).prod * (ys.map (fun y : ℕ => upper (a+1 : ℕ) y)).prod := by
  have sum : (xs ++ (a+1) :: ys).sum=(xs ++ a :: ys).sum+1 := by
    simp only [List.sum_append,List.sum_cons]; omega
  unfold hookValue
  rw [sum,Nat.factorial_succ,normalized_ratio xs a ys leftBig rightSmall]
  push_cast
  ring

theorem hook_trailing_zero (xs : List ℕ) (pos : ∀ x∈xs, 0 < x) :
    hookValue (xs++[0])=hookValue xs := by
  have z : normalized (xs++[0])=normalized xs := by
    induction xs with
    | nil => simp [normalized]
    | cons x xs ih =>
      have h : (x:ℚ)≠0 := by exact_mod_cast (Nat.ne_of_gt (pos x (by simp)))
      simp [normalized,List.map_append,skew,h,ih (fun y hy => pos y (by simp [hy]))]
  simp [hookValue,z]

theorem branch1 (a : ℕ) :
    hookValue [a+1] = hookValue [a] := by
  have e1 := hook_ratio [] a []
    (by simp)
    (by simp)
  have positive : 0 < ((a : ℚ)+1) := by positivity
  apply (mul_left_inj' (ne_of_gt positive)).1
  simp only [List.nil_append,List.sum_cons,List.sum_nil,List.map_nil,
    List.prod_nil,Nat.cast_add,Nat.cast_one,add_zero,mul_one] at *
  linear_combination (norm := ring) -e1

theorem branch2 (a b : ℕ) (hab : b < a) :
    hookValue [a+1,b+1] = hookValue [a,b+1] + hookValue [a+1,b] := by
  have e1 := hook_ratio [] a [b+1]
    (by simp)
    (by intro t ht; simp at ht; omega)
  have e2 := hook_ratio [a+1] b []
    (by intro t ht; simp at ht; omega)
    (by simp)
  have positive : 0 < ((a : ℚ)+1) + ((b : ℚ)+1) := by positivity
  apply (mul_left_inj' (ne_of_gt positive)).1
  have total := two (by exact_mod_cast (show b+1 < a+1 by omega) : ((b:ℚ)+1) < ((a:ℚ)+1)) (by have h := Nat.cast_nonneg (α := ℚ) b; linarith : (1:ℚ) ≤ (b:ℚ)+1)
  simp only [List.nil_append,List.cons_append,List.sum_cons,List.sum_nil,List.map_cons,List.map_nil,
    List.prod_cons,List.prod_nil,Nat.cast_add,Nat.cast_one,add_zero,mul_one] at *
  linear_combination (norm := ring) -e1 - e2 - hookValue [a+1,b+1] * total

theorem branch3 (a b c : ℕ) (hab : b < a) (hbc : c < b) :
    hookValue [a+1,b+1,c+1] = hookValue [a,b+1,c+1] + hookValue [a+1,b,c+1] + hookValue [a+1,b+1,c] := by
  have e1 := hook_ratio [] a [b+1,c+1]
    (by simp)
    (by intro t ht; simp at ht; omega)
  have e2 := hook_ratio [a+1] b [c+1]
    (by intro t ht; simp at ht; omega)
    (by intro t ht; simp at ht; omega)
  have e3 := hook_ratio [a+1,b+1] c []
    (by intro t ht; simp at ht; omega)
    (by simp)
  have positive : 0 < ((a : ℚ)+1) + ((b : ℚ)+1) + ((c : ℚ)+1) := by positivity
  apply (mul_left_inj' (ne_of_gt positive)).1
  have total := three (by exact_mod_cast (show b+1 < a+1 by omega) : ((b:ℚ)+1) < ((a:ℚ)+1)) (by exact_mod_cast (show c+1 < b+1 by omega) : ((c:ℚ)+1) < ((b:ℚ)+1)) (by have h := Nat.cast_nonneg (α := ℚ) c; linarith : (1:ℚ) ≤ (c:ℚ)+1)
  simp only [List.nil_append,List.cons_append,List.sum_cons,List.sum_nil,List.map_cons,List.map_nil,
    List.prod_cons,List.prod_nil,Nat.cast_add,Nat.cast_one,add_zero,mul_one] at *
  linear_combination (norm := ring) -e1 - e2 - e3 - hookValue [a+1,b+1,c+1] * total

end A181199.HookBranch
namespace A181199

/-- A removable end has neither a right neighbor nor a cell immediately below it. -/
def IsCorner {r : ℕ} (x : Row r) (i : Fin r) : Prop :=
  0 < x i ∧ ∀ j : Fin r, i.val+1 = j.val → x i = 1 ∨ x j + 1 < x i

def shorten {r : ℕ} (x : Row r) (i : Fin r) : Row r :=
  fun j => if j = i then x j - 1 else x j

/-- In a strict shape, the allowed deletions are exactly the positive row decrements
that leave a strict shape, including removal of a trailing singleton. -/
theorem corner_iff_strict_shorten {r : ℕ} {x : Row r} (strict : StrictRows x)
    (i : Fin r) (pos : 0 < x i) : IsCorner x i ↔ StrictRows (shorten x i) := by
  constructor
  · intro corner a b adj hb
    by_cases ai : a=i
    · subst a
      have bi : b≠i := by intro e; subst b; omega
      simp only [shorten,if_neg bi] at hb
      simp [shorten,bi]
      have h := strict i b adj hb
      obtain h1|h1 := corner.2 b adj <;> omega
    · by_cases bi : b=i
      · subst b
        simp [shorten,ai]
        have h := strict a i adj pos
        omega
      · simpa [shorten,ai,bi] using strict a b adj (by simpa [shorten,bi] using hb)
  · intro child
    refine ⟨pos,?_⟩
    intro j adj
    have ji : j≠i := by intro e; subst j; omega
    by_cases zero : x j=0
    · omega
    · have h := child i j adj (by simp [shorten,ji]; omega)
      simp [shorten,ji] at h
      omega

private def endCell {r : ℕ} (x : Row r) (i : Fin r) (hi : 0 < x i) : ShiftCell x :=
  ⟨(i,i.val+x i-1),by constructor <;> dsimp <;> omega⟩

private theorem sink_iff {r : ℕ} {x : Row r} (p : ShiftCell x) :
    (∀ q, ¬ShiftEdge p q) ↔
    p.val.2+1 = p.val.1.val+x p.val.1 ∧ IsCorner x p.val.1 := by
  rcases p with ⟨⟨i,b⟩,lo,hi⟩
  change i.val ≤ b at lo
  change b < i.val+x i at hi
  change _ ↔ b+1=i.val+x i ∧ IsCorner x i
  constructor
  · intro sink
    have last : b+1=i.val+x i := by
      by_contra hn
      let q : ShiftCell x := ⟨(i,b+1),by constructor <;> dsimp <;> omega⟩
      exact sink q (Or.inl ⟨rfl,rfl⟩)
    refine ⟨last,by omega,?_⟩
    intro j ij
    by_contra! h
    let q : ShiftCell x := ⟨(j,b),by constructor <;> dsimp <;> omega⟩
    exact sink q (Or.inr ⟨ij,rfl⟩)
  · rintro ⟨last,_,below⟩ ⟨⟨j,c⟩,ql,qh⟩ e
    change j.val ≤ c at ql
    change c < j.val+x j at qh
    rcases e with ⟨u,v⟩ | ⟨u,v⟩
    · change i=j at u
      change b+1=c at v
      subst j
      omega
    · change i.val+1=j.val at u
      change b=c at v
      obtain h|h := below j u <;> omega

private def includeCell {r : ℕ} (x : Row r) (i : Fin r) (p : ShiftCell (shorten x i)) : ShiftCell x :=
  ⟨p.val,p.property.1,by
    have hp := p.property.2
    change p.val.2 < p.val.1.val + shorten x i p.val.1 at hp
    unfold shorten at hp
    split at hp <;> omega⟩

private theorem in_shorter {r : ℕ} (x : Row r) (i : Fin r) (hi : 0 < x i) (p : ShiftCell x) :
    p.val.2 < p.val.1.val + shorten x i p.val.1 ↔ p ≠ endCell x i hi := by
  rcases p with ⟨⟨j,b⟩,lo,ub⟩
  change b < j.val+shorten x i j ↔ _
  change b < j.val+x j at ub
  by_cases eq : j=i
  · subst j
    simp [shorten]
    constructor
    · intro h e
      have v := congrArg (fun p : ShiftCell x => p.val.2) e
      change b=i.val+x i-1 at v
      omega
    · intro ne
      by_contra! h
      apply ne
      apply Subtype.ext
      refine Prod.ext (by rfl) ?_
      change b=i.val+x i-1
      omega
  · simp only [shorten,if_neg eq,ub,true_iff]
    exact fun e => eq (congrArg (fun p : ShiftCell x => p.val.1) e)

private theorem top_exists {r k : ℕ} {x : Row r} (size : ∑ i, x i = k+1)
    (L : ShiftTableaux x (k+1)) : ∃ p, L.val p=k+1 := by
  classical
  have b (i : Fin r) : x i ≤ ∑ j, x j := Finset.single_le_sum (fun j _ => Nat.zero_le (x j)) (Finset.mem_univ i)
  let _ : Fintype (ShiftCell x) := Fintype.ofEquiv _ (shiftCells b)
  have sz : Fintype.card (ShiftCell x) = k+1 := (Fintype.card_congr (shiftCells b).symm).trans ((rowSize b).trans size)
  let f (p : ShiftCell x) : Fin (k+1) := ⟨L.val p-1,by have := L.property.bounds p; omega⟩
  have inj : Function.Injective f := by
    intro p q e
    have v := congrArg Fin.val e
    change L.val p-1 = L.val q-1 at v
    have := L.property.bounds p
    have := L.property.bounds q
    exact L.property.inj (by omega)
  obtain ⟨p,e⟩ := ((Fintype.bijective_iff_injective_and_card f).2 ⟨inj,by simpa using sz⟩).2 ⟨k,by omega⟩
  have v := congrArg Fin.val e
  change L.val p-1=k at v
  have := L.property.bounds p
  exact ⟨p,by omega⟩

/-- Deleting a specified removable end carrying the greatest entry is a bijection. -/
private noncomputable def removeAt {r k : ℕ} (x : Row r) (i : Fin r) (hi : IsCorner x i) :
    {L : ShiftTableaux x (k+1) // L.val (endCell x i hi.1)=k+1} ≃ ShiftTableaux (shorten x i) k := by
  classical
  let v := endCell x i hi.1
  let incl := includeCell x i
  have exclude (p : ShiftCell (shorten x i)) : incl p ≠ v := (in_shorter x i hi.1 (incl p)).1 p.property.2
  let back (p : ShiftCell x) (h : p≠v) : ShiftCell (shorten x i) := ⟨p.val,p.property.1,(in_shorter x i hi.1 p).2 h⟩
  let ext (M : ShiftCell (shorten x i) → ℕ) (p : ShiftCell x) := if h : p=v then k+1 else M (back p h)
  have sink := (sink_iff v).2 ⟨by change i.val+x i-1+1=i.val+x i; have := hi.1; omega,hi⟩
  refine ⟨fun L => ⟨fun p => L.val.val (incl p),?_⟩,fun M => ⟨⟨ext M.val,?_⟩,by simp [ext,v]⟩,?_,?_⟩
  · refine ⟨fun p => ⟨(L.val.property.bounds _).1,?_⟩,?_,fun p q e => L.val.property.inc (incl p) (incl q) e⟩
    · have le := (L.val.property.bounds (incl p)).2
      have ne : L.val.val (incl p) ≠ L.val.val v := fun e => exclude p (L.val.property.inj e)
      have eq : L.val.val v=k+1 := L.property
      omega
    · intro p q e
      exact Subtype.ext (congrArg (fun z : ShiftCell x => z.val) (L.val.property.inj e))
  · refine ⟨?_,?_,?_⟩
    · intro p
      by_cases h : p=v
      · simp [ext,h]
      · simp only [ext,dif_neg h]
        have := M.property.bounds (back p h)
        omega
    · intro p q e
      by_cases pv : p=v <;> by_cases qv : q=v
      · exact pv.trans qv.symm
      · simp only [ext,dif_pos pv,dif_neg qv] at e
        have := M.property.bounds (back q qv)
        omega
      · simp only [ext,dif_pos qv,dif_neg pv] at e
        have := M.property.bounds (back p pv)
        omega
      · simp only [ext,dif_neg pv,dif_neg qv] at e
        exact Subtype.ext (congrArg (fun z : ShiftCell (shorten x i) => z.val) (M.property.inj e))
    · intro p q edge
      have pv : p≠v := fun e => sink q (e ▸ edge)
      by_cases qv : q=v
      · simp only [ext,dif_neg pv,dif_pos qv]
        have := M.property.bounds (back p pv)
        omega
      · simp only [ext,dif_neg pv,dif_neg qv]
        exact M.property.inc _ _ edge
  · intro L
    apply Subtype.ext
    apply Subtype.ext
    funext p
    change ext _ p=L.val.val p
    by_cases pv : p=v
    · subst p; simpa [ext] using L.property.symm
    · simp only [ext,dif_neg pv]; rfl
  · intro M
    apply Subtype.ext
    funext p
    change ext M.val (incl p)=M.val p
    simp only [ext,dif_neg (exclude p)]
    rfl

noncomputable def tableauBranchEquiv {r k : ℕ} (x : Row r) (size : ∑ i, x i=k+1) :
    ShiftTableaux x (k+1) ≃ (i : {j // IsCorner x j}) × ShiftTableaux (shorten x i.val) k := by
  classical
  let top (L : ShiftTableaux x (k+1)) := (top_exists size L).choose
  have greatest (L : ShiftTableaux x (k+1)) : L.val (top L) = k+1 := (top_exists size L).choose_spec
  have sink (L) : ∀ q, ¬ShiftEdge (top L) q := by
    intro q e
    have := L.property.inc _ _ e
    have := L.property.bounds q
    have := greatest L
    omega
  let row (L) : {j // IsCorner x j} := ⟨(top L).val.1,((sink_iff _).1 (sink L)).2⟩
  have last (L) : top L = endCell x (row L).val (row L).property.1 := by
    apply Subtype.ext
    refine Prod.ext (by rfl) ?_
    change (top L).val.2 = (top L).val.1.val + x (top L).val.1 - 1
    have := ((sink_iff _).1 (sink L)).1
    omega
  refine (Equiv.sigmaFiberEquiv row).symm.trans (Equiv.sigmaCongrRight (fun i => ?_))
  refine Equiv.trans ?_ (removeAt x i.val i.property)
  apply Equiv.subtypeEquivRight
  intro L
  constructor
  · intro eq
    have h := last L
    rw [eq] at h
    exact h ▸ greatest L
  · intro h
    have e := L.property.inj ((greatest L).trans h.symm)
    exact Subtype.ext (congrArg (fun p : ShiftCell x => p.val.1) e)

open Classical in
theorem tableau_branch {r k : ℕ} (x : Row r) (size : ∑ i, x i=k+1) :
    shiftedCount x (k+1) = ∑ i : {j // IsCorner x j}, shiftedCount (shorten x i.val) k := by
  classical
  unfold shiftedCount
  rw [Nat.card_congr (tableauBranchEquiv x size),Nat.card_sigma]

open HookBranch

/-- Evaluate the strict shifted hook product after dropping trailing empty rows.
The empty diagram is represented by [0], whose hook value is one. -/
def hookThree (a b c : ℕ) : ℚ :=
  if c ≠ 0 then hookValue [a,b,c] else
  if b ≠ 0 then hookValue [a,b] else hookValue [a]

def rowHook (x : Row 3) : ℚ := hookThree (x 0) (x 1) (x 2)

theorem hookThree_pair {a : ℕ} (ha : 0 < a) (b : ℕ) : hookThree a b 0 = hookValue [a,b] := by
  cases b with
  | zero => exact (hook_trailing_zero [a] (by simpa using ha)).symm
  | succ b => rfl

theorem hookThree_triple {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (c : ℕ) :
    hookThree a b c = hookValue [a,b,c] := by
  cases c with
  | zero =>
    rw [hookThree_pair ha]
    exact (hook_trailing_zero [a,b] (by simp [ha,hb])).symm
  | succ c => rfl

private theorem numeric_branch (a b c : ℕ) (nonempty : 0 < a)
    (ab : 0 < b → b < a) (bc : 0 < c → c < b) :
    hookThree a b c =
      (if 0 < a then hookThree (a-1) b c else 0) +
      (if 0 < b then hookThree a (b-1) c else 0) +
      (if 0 < c then hookThree a b (c-1) else 0) := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
  cases b with
  | zero =>
    have hc : c=0 := by omega
    subst c
    simpa [hookThree] using branch1 a
  | succ b =>
    cases c with
    | zero =>
      simp only [Nat.zero_lt_succ, ↓reduceIte, lt_self_iff_false, Nat.add_one_sub_one, add_zero]
      rw [hookThree_pair (by omega) b]
      exact branch2 a b (by omega)
    | succ c =>
      simp only [Nat.zero_lt_succ, ↓reduceIte, Nat.add_one_sub_one]
      rw [hookThree_triple (by omega) (by omega) c]
      exact branch3 a b c (by omega) (by omega)

/-- A forbidden positive decrement in a strict shape hits the next positive row. -/
theorem forbidden_tie {r : ℕ} {x : Row r} (hs : StrictRows x) (i : Fin r)
    (hp : 0 < x i) (bad : ¬IsCorner x i) :
    ∃ j : Fin r, i.val+1=j.val ∧ 0 < x j ∧ x i=x j+1 := by
  by_contra! absent
  apply bad
  refine ⟨hp,?_⟩
  intro j adj
  by_cases p : 0 < x j
  · have neq := absent j adj p
    have lt := hs i j adj p
    omega
  · omega

private theorem tie_top (t c : ℕ) (ht : 0 < t) : hookThree t t c=0 := by
  simp [hookThree,hookValue,normalized,skew,if_neg (Nat.ne_of_gt ht)]
private theorem tie_middle (a t : ℕ) (ht : 0 < t) : hookThree a t t=0 := by
  simp [hookThree,hookValue,normalized,skew,if_neg (Nat.ne_of_gt ht)]
theorem forbidden_hook_zero {x : Row 3} (hs : StrictRows x) (i : Fin 3)
    (hp : 0 < x i) (bad : ¬IsCorner x i) : rowHook (shorten x i)=0 := by
  obtain ⟨j,adj,hj,eq⟩ := forbidden_tie hs i hp bad
  fin_cases i <;> fin_cases j <;> norm_num at adj
  · change x 0=x 1+1 at eq
    simpa [rowHook,shorten,eq] using tie_top (x 1) (x 2) hj
  · change x 1=x 2+1 at eq
    simpa [rowHook,shorten,eq] using tie_middle (x 0) (x 2) hj

open Classical in
theorem rowHook_branch {x : Row 3} {k : ℕ} (hs : StrictRows x) (sz : ∑ i, x i=k+1) :
    rowHook x = ∑ i : {j // IsCorner x j}, rowHook (shorten x i.val) := by
  classical
  let f (i : Fin 3) := if 0 < x i then rowHook (shorten x i) else 0
  have ab := hs 0 1 (by decide)
  have bc := hs 1 2 (by decide)
  have pos : 0 < x 0 := by rw [Fin.sum_univ_three] at sz; omega
  calc
    rowHook x = ∑ i, f i := by
      rw [Fin.sum_univ_three]
      simpa [f,rowHook,shorten] using numeric_branch (x 0) (x 1) (x 2) pos ab bc
    _ = _ := by
      symm
      apply Fintype.sum_of_injective Subtype.val Subtype.val_injective
      · intro i absent
        have bad : ¬IsCorner x i := fun h => absent ⟨⟨i,h⟩,rfl⟩
        by_cases hp : 0 < x i
        · simp [f,hp,forbidden_hook_zero hs i hp bad]
        · simp [f,hp]
      · intro i
        simp [f,i.property.1]

private theorem empty_count {r : ℕ} (x : Row r) (zero : ∀ i, x i=0) :
    shiftedCount x 0=1 := by
  have empty (p : ShiftCell x) : False := by
    have lo := p.property.1
    have hi := p.property.2
    rw [zero, Nat.add_zero] at hi
    omega
  unfold shiftedCount
  apply Nat.card_eq_one_iff_exists.mpr
  refine ⟨⟨fun _ => 0,⟨fun p => (empty p).elim,fun {p} => (empty p).elim,
    fun p => (empty p).elim⟩⟩,?_⟩
  intro L
  apply Subtype.ext
  funext p
  exact (empty p).elim

private theorem shorten_size {x : Row 3} (i : Fin 3) (hp : 0 < x i) :
    (∑ j, shorten x i j) + 1 = ∑ j, x j := by
  rw [Fin.sum_univ_three,Fin.sum_univ_three]
  fin_cases i <;> simp [shorten]
  · change 0 < x 0 at hp; omega
  · change 0 < x 1 at hp; omega
  · change 0 < x 2 at hp; omega

/-- The shifted tableau count on every strict shape with at most three rows equals
the factorial hook product on its occupied rows. -/
theorem shiftedCount_eq_hookThree (k : ℕ) (x : Row 3) (hs : StrictRows x) (sz : ∑ i, x i=k) :
    (shiftedCount x k : ℚ) = rowHook x := by
  classical
  induction k generalizing x with
  | zero =>
    have zero (i : Fin 3) : x i=0 := by
      have bound : x i ≤ ∑ j, x j := Finset.single_le_sum (fun j _ => Nat.zero_le (x j)) (Finset.mem_univ i)
      omega
    simp [empty_count x zero,rowHook,zero,hookThree,hookValue,normalized]
  | succ k ih =>
    rw [tableau_branch x sz,rowHook_branch hs sz,Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply ih
    · exact (corner_iff_strict_shorten hs i.val i.property.1).1 i.property
    · have small := shorten_size i.val i.property.1
      omega
end A181199

namespace A181199

open Classical in
noncomputable def count (n : ℕ) : ℕ :=
  (Finset.univ.filter (fun M : Fin 3 × Fin n ≃ Fin (3*n) =>
    ∀ i i' : Fin 3, ∀ j j' : Fin n,
      ((i = i' ∧ (j' : ℕ) = (j : ℕ) + 1) → M (i, j) < M (i', j')) ∧
      (((i' : ℕ) = (i : ℕ) + 1 ∧ j = j') → M (i, j) < M (i', j')) ∧
      (((i' : ℕ) = (i : ℕ) + 1 ∧ (j' : ℕ) = (j : ℕ) + 1) → M (i, j) < M (i', j')) ∧
      (((i' : ℕ) = (i : ℕ) + 1 ∧ (j' : ℕ) = (j : ℕ) + 1) → M (i, j') < M (i', j)))).card

private theorem count_eq_fillings (n : ℕ) : count n = Nat.card {M : Cell 3 n → ℕ // IsFilling M} := by
  classical
  unfold count
  rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
  apply Nat.card_congr
  refine
    { toFun := fun M => ⟨fun p => (M.val p).val + 1, ?_⟩
      invFun := fun L => ⟨labelEquiv L.val L.property, ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · have h := (Finset.mem_filter.mp M.property).2
    refine ⟨fun p => by have := (M.val p).isLt; omega, ?_, ?_⟩
    · intro p q e
      change (M.val p).val + 1 = (M.val q).val + 1 at e
      exact M.val.injective (Fin.ext (by omega))
    · intro p q e
      have inc : M.val p < M.val q := by
        cases e with
        | right i j k v => exact (h i i j k).1 ⟨rfl,v.symm⟩
        | down i l j u => exact (h i l j j).2.1 ⟨u.symm,rfl⟩
        | downRight i l j k u v => exact (h i l j k).2.2.1 ⟨u.symm,v.symm⟩
        | downLeft i l j k u v => exact (h i l j k).2.2.2 ⟨u.symm,v.symm⟩
      exact Nat.succ_lt_succ inc
  · have step {p q : Cell 3 n} (e : CellEdge p q) :
        labelEquiv L.val L.property p < labelEquiv L.val L.property q := by
      change (labelEquiv L.val L.property p).val < (labelEquiv L.val L.property q).val
      rw [labelEquiv_val, labelEquiv_val]
      have := L.property.increasing e
      have := (L.property.bounds p).1
      omega
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    intro i i' j j'
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro ⟨rfl,v⟩
      exact step (.right i j j' v.symm)
    · rintro ⟨u,rfl⟩
      exact step (.down i i' j u.symm)
    · rintro ⟨u,v⟩
      exact step (.downRight i i' j j' u.symm v.symm)
    · rintro ⟨u,v⟩
      exact step (.downLeft i i' j j' u.symm v.symm)
  · intro M
    apply Subtype.ext
    ext p
    change (_ + 1) - 1 = _
    simp
  · intro L
    apply Subtype.ext
    funext p
    change (labelEquiv _ L.property p).val + 1 = L.val p
    rw [labelEquiv_val]
    have := (L.property.bounds p).1
    omega

private def threeRows (a b c : ℕ) (i : Fin 3) : ℕ :=
  if i.val = 0 then a else if i.val = 1 then b else c

private abbrev CutIndex (n : ℕ) := Fin (max 1 (n-1))

private def cutCell (n : ℕ) (hn : 1 ≤ n) : Cell 3 n := (1,⟨n-1,by omega⟩)
private def cutShape (n k : ℕ) : Row 3 := threeRows n (n-1) k
private def cutSize (n k : ℕ) : ℕ := n + (n-1) + k

private theorem cut_bounds (n : ℕ) (hn : 1 ≤ n) (k : CutIndex n) :
    k.val < n ∧ (0 < k.val → k.val + 1 < n) := by
  have hk := k.isLt
  change k.val < max 1 (n-1) at hk
  omega

private theorem cut_strict (n : ℕ) (hn : 1 ≤ n) (k : CutIndex n) :
    StrictRows (cutShape n k) := by
  have h := (cut_bounds n hn k).2
  intro i j adj pos
  fin_cases i <;> fin_cases j <;> norm_num at adj
  all_goals simp [cutShape, threeRows] at pos ⊢
  all_goals omega

private theorem cut_bound (n : ℕ) (hn : 1 ≤ n) (k : CutIndex n) (i : Fin 3) :
    cutShape n k i ≤ n := by
  have h := (cut_bounds n hn k).1
  fin_cases i <;> simp [cutShape, threeRows]
  all_goals omega

private theorem cut_legal (n : ℕ) (hn : 1 ≤ n) (k : CutIndex n) :
    Legal n (cutShape n k) := by
  have h := cut_bounds n hn k
  refine ⟨cut_bound n hn k, ?_⟩
  intro i j lt
  fin_cases i <;> fin_cases j <;> norm_num [Fin.lt_def] at lt
  all_goals simp [cutShape, threeRows]
  all_goals omega

private theorem cut_ready (n : ℕ) (hn : 1 ≤ n) (k : CutIndex n) :
    ClosedPrefix (fun p => RowCells n (cutShape n k) p ∨ p = cutCell n hn) := by
  have h := (cut_bounds n hn k).1
  have eq : (fun p => RowCells n (cutShape n k) p ∨ p = cutCell n hn) =
      RowCells n (threeRows n n k) := by
    funext ⟨i,j⟩
    apply propext
    have hj := j.isLt
    fin_cases i <;> simp [RowCells, cutShape, threeRows, cutCell, Fin.ext_iff]
    all_goals omega
  rw [eq]
  apply rowCells_closed
  refine ⟨?_, ?_⟩
  · intro i
    fin_cases i <;> simp [threeRows]
    all_goals omega
  · intro i j lt
    fin_cases i <;> fin_cases j <;> norm_num [Fin.lt_def] at lt
    all_goals simp [threeRows]
    all_goals omega

private theorem cut_before {n : ℕ} (hn : 1 ≤ n) {M : Cell 3 n → ℕ} (h : IsFilling M) :
    ∃ k : CutIndex n, ∀ p, RowCells n (cutShape n k) p ↔ M p < M (cutCell n hn) := by
  let v := cutCell n hn
  let t := M v-1
  let x := widths M t
  have hx : Legal n x := width_legal (below_closed h t)
  have hv := (h.bounds v).1
  have le (p : Cell 3 n) : RowCells n x p ↔ M p < M v := by
    rw [← below_widths h t p]
    dsimp [t]
    omega
  have top : x 0 = n := by
    have ht := (le (0,v.2)).2 (h.increasing (.down 0 1 v.2 rfl))
    have bx := hx.1 0
    change n-1 < x 0 at ht
    omega
  have mid : x 1 = n-1 := by
    have hi : ¬ n-1 < x 1 := fun hh => (Nat.lt_irrefl _) ((le v).1 hh)
    by_contra hm
    have hn' : 2 ≤ n := by omega
    let j : Fin n := ⟨n-2, by omega⟩
    have hlt : M (1,j) < M v :=
      h.increasing (.right 1 j v.2 (by dsimp [j,v,cutCell]; omega))
    have hit := (le (1,j)).2 hlt
    change n-2 < x 1 at hit
    omega
  have bot := hx.2 1 2 (by decide)
  have hk : x 2 < max 1 (n-1) := by omega
  refine ⟨⟨x 2,hk⟩, ?_⟩
  have eq : cutShape n (x 2) = x := by
    funext i
    fin_cases i <;> simp [cutShape, threeRows, top, mid]
  intro p
  change RowCells n (cutShape n (x 2)) p ↔ _
  rw [eq]
  exact le p

private abbrev CutFiber (n : ℕ) (hn : 1 ≤ n) (k : CutIndex n) :=
  {M : Cell 3 n → ℕ // AtCut (RowCells n (cutShape n k)) (cutCell n hn) (cutSize n k) M}

/-- The last entry of the middle row determines both the prefix shape and its size. -/
private noncomputable def fillingCutEquiv (n : ℕ) (hn : 1 ≤ n) :
    (Σ k : CutIndex n, CutFiber n hn k) ≃ {M : Cell 3 n → ℕ // IsFilling M} := by
  classical
  let f (z : Σ k : CutIndex n, CutFiber n hn k) :
      {M : Cell 3 n → ℕ // IsFilling M} := ⟨z.2.val,z.2.property.toIsFilling⟩
  apply Equiv.ofBijective f
  constructor
  · rintro ⟨i,L⟩ ⟨j,M⟩ e
    have em : L.val = M.val := congrArg Subtype.val e
    have a := L.property.rank
    have b := M.property.rank
    rw [em] at a
    have ij : i = j := by
      apply Fin.ext
      unfold cutSize at a b
      omega
    subst j
    rw [show L = M from Subtype.ext em]
  · intro M
    obtain ⟨k,before⟩ := cut_before hn M.property
    have eq : (fun p => M.val p < M.val (cutCell n hn)) = RowCells n (cutShape n k) :=
      funext (fun p => propext (before p).symm)
    have size : Nat.card {p : Cell 3 n // M.val p < M.val (cutCell n hn)} = cutSize n k := by
      rw [eq, Nat.card_eq_fintype_card, rowSize (cut_bound n hn k), Fin.sum_univ_three]
      simp [cutShape, cutSize, threeRows]
    rw [Nat.card_eq_fintype_card, before_card M.property] at size
    have h := (M.property.bounds (cutCell n hn)).1
    exact ⟨⟨k,⟨M.val,⟨M.property, by omega, before⟩⟩⟩, rfl⟩

private theorem cut_remainder {n : ℕ} (hn : 1 ≤ n) (k : CutIndex n) (p : Cell 3 n) :
    Remainder (RowCells n (cutShape n k)) (cutCell n hn) p ↔ p.1 = 2 ∧ k.val ≤ p.2.val := by
  obtain ⟨i,j⟩ := p
  have hj := j.isLt
  fin_cases i <;> simp [Remainder, RowCells, cutShape, threeRows, cutCell, Fin.ext_iff]
  all_goals omega

private theorem cut_add_tail {n : ℕ} (hn : 1 ≤ n) (k : CutIndex n) :
    3*n - (cutSize n k + 1) = n - k := by
  unfold cutSize
  omega

private abbrev cut_tail_unique {n : ℕ} (hn : 1 ≤ n) (k : CutIndex n) :
    Unique {L // OnCells (Remainder (RowCells n (cutShape n k)) (cutCell n hn)) (n-k) L} := by
  let S := Remainder (RowCells n (cutShape n k)) (cutCell n hn)
  have info (p : Subtype S) := (cut_remainder hn k p.val).1 p.property
  let L (p : Subtype S) := p.val.2.val - k.val + 1
  have valid : OnCells S (n-k) L := by
    refine ⟨?_, ?_, ?_⟩
    · intro p
      have hp := (info p).2
      have hj := p.val.2.isLt
      dsimp [L]
      omega
    · intro p q e
      have hp := info p
      have hq := info q
      dsimp [L] at e
      apply Subtype.ext
      exact Prod.ext (hp.1.trans hq.1.symm) (Fin.ext (by omega))
    · rintro ⟨p,hp⟩ ⟨q,hq⟩ e
      have a := (cut_remainder hn k p).1 hp
      have b := (cut_remainder hn k q).1 hq
      cases e <;> simp [L] at a b ⊢ <;> omega
  refine ⟨⟨L,valid⟩,?_⟩
  intro M
  have hk := (cut_bounds n hn k).1
  obtain ⟨m, hm⟩ : ∃ m, n-k.val = m+1 := ⟨n-k.val-1, by omega⟩
  let cell (j : Fin (m+1)) : Subtype S :=
    ⟨(2,⟨k.val+j.val, by have := j.isLt; omega⟩), (cut_remainder hn k _).2
      ⟨rfl, by change k.val ≤ k.val+j.val; omega⟩⟩
  let f (j : Fin (m+1)) : Fin (m+1) :=
    ⟨M.val (cell j)-1, by have := M.property.bounds (cell j); omega⟩
  have mono : StrictMono f := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    have e : CellEdge (cell i.castSucc).val (cell i.succ).val :=
      .right 2 _ _ (by simp [Nat.add_assoc])
    have ht := M.property.inc _ _ e
    have hb := M.property.bounds (cell i.castSucc)
    change M.val (cell i.castSucc)-1 < M.val (cell i.succ)-1
    omega
  have idf := mono.eq_id
  apply Subtype.ext
  funext p
  let j : Fin (m+1) := ⟨p.val.2.val-k.val, by have := p.val.2.isLt; have := (info p).2; omega⟩
  have eqp : cell j = p := by
    apply Subtype.ext
    refine Prod.ext (info p).1.symm (Fin.ext ?_)
    have := (info p).2
    dsimp [cell,j]
    omega
  have eq := congrArg (fun g : Fin (m+1) → Fin (m+1) => (g j).val) idf
  change M.val (cell j)-1 = p.val.2.val-k.val at eq
  rw [eqp] at eq
  have hb := M.property.bounds p
  change M.val p = p.val.2.val-k.val+1
  omega

private noncomputable def cutEquiv (n : ℕ) (hn : 1 ≤ n) (k : CutIndex n) :
    CutFiber n hn k ≃ ShiftTableaux (cutShape n k) (cutSize n k) := by
  classical
  let S := RowCells n (cutShape n k)
  let v := cutCell n hn
  let sz := cutSize n k
  have hk := (cut_bounds n hn k).1
  have lt : sz < 3*n := by unfold sz cutSize; omega
  have miss : ¬ S v := by simp [S, RowCells, v, cutCell, cutShape, threeRows]
  let e := cutProductEquiv lt (rowCells_closed (cut_legal n hn k)) miss (cut_ready n hn k)
  letI : Unique {L // OnCells (Remainder S v) (3*n - (sz+1)) L} := by
    dsimp [S,v,sz]
    rw [cut_add_tail hn k]
    exact cut_tail_unique hn k
  let tail : {L // OnCells (Remainder S v) (3*n - (sz+1)) L} := default
  refine e.trans ((?_ : _ ≃ {L // OnCells S sz L}).trans
    (shiftedLabelsEquiv (cut_bound n hn k) (cut_strict n hn k)))
  exact ⟨Prod.fst, fun L => (L,tail), fun z => Prod.ext rfl (Subsingleton.elim _ _), fun _ => rfl⟩

private theorem count_eq_sum (n : ℕ) (hn : 1 ≤ n) :
    (count n : ℚ) = ∑ k : CutIndex n, hookThree n (n-1) k := by
  classical
  rw [count_eq_fillings n]
  let e := (fillingCutEquiv n hn).symm.trans (Equiv.sigmaCongrRight (cutEquiv n hn))
  rw [Nat.card_congr e, Nat.card_sigma, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro k _
  change (shiftedCount (cutShape n k) (cutSize n k) : ℚ) = _
  rw [shiftedCount_eq_hookThree _ _ (cut_strict n hn k)]
  · rfl
  · rw [Fin.sum_univ_three]
    rfl

end A181199

namespace A181199

private theorem hook_explicit (a b k : ℕ) (ha : 0 < a) (hb : 0 < b) :
    hookThree a b k =
      ((a+b+k).factorial : ℚ) / ((a.factorial : ℚ) * (b.factorial : ℚ) * (k.factorial : ℚ)) *
        (((a : ℚ)-b)/((a : ℚ)+b)) * (((a : ℚ)-k)/((a : ℚ)+k)) * (((b : ℚ)-k)/((b : ℚ)+k)) := by
  rw [hookThree_triple ha hb]
  simp [HookBranch.hookValue, HookBranch.normalized, HookBranch.skew, div_eq_mul_inv, mul_inv_rev]
  ring_nf

private def factorialQuotient (n k : ℕ) : ℚ :=
  ((2*n-1+k).factorial : ℚ) / ((k.factorial : ℚ) * ((n+1).factorial : ℚ) * (n.factorial : ℚ))

private theorem cast_index (n k : ℕ) (hn : 1 ≤ n) :
    (((2*n-1+k)+1 : ℕ) : ℚ) = 2*(n : ℚ)+k := by
  rw [show (2*n-1+k)+1 = 2*n+k by omega]
  push_cast
  ring

private theorem factorialQuotient_step (n k : ℕ) (hn : 1 ≤ n) :
    ((k : ℚ)+1) * factorialQuotient n (k+1) = (2*(n : ℚ)+k) * factorialQuotient n k := by
  have e : 2*n-1+(k+1) = (2*n-1+k)+1 := by omega
  unfold factorialQuotient
  rw [e, Nat.factorial_succ (2*n-1+k), Nat.factorial_succ k]
  push_cast [cast_index n k hn]
  field_simp

private def upperTerm (x z : ℚ) : ℚ :=
  (2*x+z)*(2*x+1+z)*(x+1-z)*(x-z) / ((2*x+1)*(x+1+z)*(x+z))

private def lowerTerm (x z : ℚ) : ℚ :=
  x*(x+1)*(x-z)*(x-1-z) / ((2*x-1)*(x+z)*(x-1+z))

private theorem upper_hook (n k : ℕ) (hn : 1 ≤ n) :
    hookThree (n+1) n k = factorialQuotient n k * upperTerm n k := by
  rw [hook_explicit (n+1) n k (by omega) (by omega)]
  have en : n+1+n+k = (2*n-1+k)+1+1 := by omega
  rw [en, Nat.factorial_succ ((2*n-1+k)+1), Nat.factorial_succ (2*n-1+k), Nat.cast_mul,
    Nat.cast_mul, Nat.cast_add_one ((2*n-1+k)+1), cast_index n k hn]
  unfold factorialQuotient upperTerm
  push_cast
  field_simp
  ring

private theorem lower_hook (n k : ℕ) (hn : 2 ≤ n) :
    hookThree n (n-1) k = factorialQuotient n k * lowerTerm n k := by
  rw [hook_explicit n (n-1) k (by omega) (by omega)]
  have en : n+(n-1)+k = 2*n-1+k := by omega
  have qn : (2 : ℚ) ≤ n := by exact_mod_cast hn
  have hnk : (0 : ℚ) ≤ k := by positivity
  have f : (n.factorial : ℚ) = (n : ℚ) * ((n-1).factorial : ℚ) := by
    conv_lhs => rw [show n = (n-1)+1 by omega, Nat.factorial_succ, Nat.cast_mul, Nat.sub_add_cancel (by omega : 1 ≤ n)]
  unfold factorialQuotient lowerTerm
  rw [en, Nat.factorial_succ n, Nat.cast_mul, f]
  push_cast [Nat.cast_sub (by omega : 1 ≤ n)]
  rw [show (n:ℚ)+((n:ℚ)-1) = 2*(n:ℚ)-1 by ring]
  field_simp (disch := first | positivity | linarith)
  ring

/-- After factoring out the common factorial quotient, the consecutive hook sums
have a rational antidifference with poles at the negatives of two row lengths. -/
private def certificate (x z : ℚ) : ℚ :=
  (2*x+z)*(2*x+1+z) / ((2*x+2)*(2*x+1)) - 2*(2*x+z)/(2*x+1) +
    x*(x+1)/((2*x-1)*(2*x)) + 2*x*(x+1)/(x+z-1) - 2*x*(x+1)/(x+z)

private theorem certificate_step (x z : ℚ) (hx : 2 ≤ x) (hz : 0 ≤ z) :
    (2*x+z) * certificate x (z+1) - z * certificate x z = upperTerm x z + lowerTerm x z := by
  have e₁ : 2*x-1 ≠ 0 := by linarith
  have e₂ : x+z-1 ≠ 0 := by linarith
  rw [certificate, show x+(z+1)-1 = x+z by ring, show x+(z+1)=x+1+z by ring]
  unfold certificate upperTerm lowerTerm
  rw [show x-1+z = x+z-1 by ring]
  field_simp [e₁, e₂]
  ring

private def antidifference (n k : ℕ) : ℚ := (k : ℚ) * factorialQuotient n k * certificate n k

private theorem antidifference_step (n k : ℕ) (hn : 2 ≤ n) :
    hookThree (n+1) n k + hookThree n (n-1) k = antidifference n (k+1) - antidifference n k := by
  rw [upper_hook n k (by omega), lower_hook n k hn]
  unfold antidifference
  push_cast
  rw [factorialQuotient_step n k (by omega)]
  rw [← mul_add, ← certificate_step (n : ℚ) (k : ℚ) (by exact_mod_cast hn) (by positivity)]
  ring

private theorem count_eq_range (n : ℕ) (hn : 2 ≤ n) :
    (count n : ℚ) = ∑ k ∈ Finset.range n, hookThree n (n-1) k := by
  rw [count_eq_sum n (by omega)]
  simp only [Fin.sum_univ_eq_sum_range, max_eq_right (by omega : 1 ≤ n-1)]
  have h := Finset.sum_range_succ (fun k => hookThree n (n-1) k) (n-1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ n), tie_middle n (n-1) (by omega), add_zero] at h
  exact h.symm

private theorem sum_consecutive (n : ℕ) (hn : 2 ≤ n) :
    (count (n+1) : ℚ) + (count n : ℚ) = antidifference n n := by
  have hnext := count_eq_sum (n+1) (by omega)
  simp only [Fin.sum_univ_eq_sum_range, Nat.add_sub_cancel,
    max_eq_right (by omega : 1 ≤ n)] at hnext
  rw [hnext, count_eq_range n hn, ← Finset.sum_add_distrib]
  simp_rw [antidifference_step n _ hn]
  rw [Finset.sum_range_sub]
  simp [antidifference]

private theorem certificate_end (x : ℚ) (hx : 2 ≤ x) :
    certificate x x = 3*(7*x+1) / (2*(x+1)*(2*x-1)*(2*x+1)) := by
  unfold certificate
  rw [show x+x=2*x by ring]
  field_simp [show 2*x-1 ≠ 0 by linarith]
  ring

/-- The sum of adjacent three-row counts as a multiple of the free multinomial count. -/
private theorem count_step (n : ℕ) (hn : 1 ≤ n) :
    2*((n:ℚ)+1)^2*(2*(n:ℚ)-1)*(2*(n:ℚ)+1) * ((count (n+1) : ℚ) + (count n : ℚ)) =
      (7*(n:ℚ)+1) * ((3*n).factorial : ℚ) / (n.factorial : ℚ)^3 := by
  rcases Nat.eq_or_lt_of_le hn with rfl | hn
  · rw [count_eq_sum 2 (by decide), count_eq_sum 1 (by decide)]
    norm_num [Fin.sum_univ_eq_sum_range, hookThree, HookBranch.hookValue,
      HookBranch.normalized, HookBranch.skew, Nat.factorial]
  · have hnq : (2 : ℚ) ≤ n := by exact_mod_cast hn
    rw [sum_consecutive n hn]
    unfold antidifference factorialQuotient
    rw [certificate_end (n : ℚ) hnq, show 2*n-1+n = 3*n-1 by omega, Nat.factorial_succ n]
    have f : ((3*n).factorial : ℚ) = (3*(n:ℚ)) * ((3*n-1).factorial : ℚ) := by
      conv_lhs => rw [show 3*n = (3*n-1)+1 by omega, Nat.factorial_succ, Nat.cast_mul,
        Nat.sub_add_cancel (by omega : 1 ≤ 3*n)]
      push_cast
      ring
    rw [f]
    push_cast
    field_simp [show 2*(n:ℚ)-1 ≠ 0 by linarith]

private def X (n : ℕ) : ℚ := ((5*n).factorial : ℚ)/(n.factorial : ℚ)^5
private noncomputable def T (n : ℕ) : ℚ :=
  ((5*n).factorial : ℚ) / (((3*n).factorial : ℚ)*(n.factorial : ℚ)^2) * (count n : ℚ)

private def ratio (n : ℕ) : ℚ := (n.factorial : ℚ)^3 / ((3*n).factorial : ℚ)

private theorem T_eq (n : ℕ) : T n = X n * ratio n * (count n : ℚ) := by
  unfold T X ratio
  field_simp

private theorem ratio_step (n : ℕ) :
    3*(3*(n:ℚ)+1)*(3*(n:ℚ)+2)*ratio (n+1) = ((n:ℚ)+1)^2*ratio n := by
  unfold ratio
  rw [show 3*(n+1) = (3*n+2)+1 by omega, Nat.factorial_succ (3*n+2),
    Nat.factorial_succ (3*n+1), Nat.factorial_succ (3*n), Nat.factorial_succ n]
  push_cast
  field_simp
  ring

theorem recurrence (n : ℕ) (hn : 1 ≤ n) :
    (6*((n:ℚ)+1)^4*(2*(n:ℚ)-1)*(2*(n:ℚ)+1)*(3*(n:ℚ)+1)*(3*(n:ℚ)+2))*T (n+1) -
      (5*(5*(n:ℚ)+1)*(5*(n:ℚ)+2)*(5*(n:ℚ)+3)*(5*(n:ℚ)+4)*(7*(n:ℚ)+1))*X n +
      (10*((n:ℚ)+1)^2*(2*(n:ℚ)-1)*(2*(n:ℚ)+1)*(5*(n:ℚ)+1)*(5*(n:ℚ)+2)*(5*(n:ℚ)+3)*(5*(n:ℚ)+4))*T n = 0 := by
  let x : ℚ := n
  let p : ℚ := (2*x-1)*(2*x+1)
  let q : ℚ := 5*(5*x+1)*(5*x+2)*(5*x+3)*(5*x+4)
  have hc : 2*(x+1)^2*p*(ratio n * ((count (n+1):ℚ)+(count n:ℚ))) = 7*x+1 := by
    have h := count_step n hn
    unfold ratio p x
    field_simp
    field_simp at h
    convert h using 1 <;> ring
  have hm : (x+1)^4*X (n+1) = q*X n :=
    sub_eq_zero.mp (OMA.R_oeis_a181199_R1.multi_step n)
  have hr : 3*(3*x+1)*(3*x+2)*ratio (n+1) = (x+1)^2*ratio n := ratio_step n
  have hfirst :
      6*(x+1)^4*(2*x-1)*(2*x+1)*(3*x+1)*(3*x+2)*T (n+1) =
        q*X n * (2*(x+1)^2*p*ratio n*(count (n+1):ℚ)) := by
    rw [T_eq, ← hm]
    unfold p
    linear_combination (norm := ring)
      (2*(x+1)^4*(2*x-1)*(2*x+1)*X (n+1)*(count (n+1):ℚ)) * hr
  change (6*(x+1)^4*(2*x-1)*(2*x+1)*(3*x+1)*(3*x+2))*T (n+1) -
      (q*(7*x+1))*X n +
      (10*(x+1)^2*(2*x-1)*(2*x+1)*(5*x+1)*(5*x+2)*(5*x+3)*(5*x+4))*T n = 0
  rw [hfirst, T_eq n]
  linear_combination (norm := (unfold q p; ring)) q * X n * hc

end A181199

theorem OMA.solution : OMA.R_oeis_a181199_R1.H1 := by
  intro n hn
  exact A181199.recurrence n hn
