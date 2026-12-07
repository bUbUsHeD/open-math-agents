import OMAStatements.S_mo_200264

/-!
# A simplicial three-polytope with no self-indexing shelling

Source: https://mathoverflow.net/questions/200264
Credit: @bUbUsHeD

Take the convex hull of the six axial points ±5eᵢ (blue) and the eight
corners (±2, ±2, ±2) (red). Every facet has two blue vertices and one red
vertex. Each blue edge occurs in at most two triangles.

Consider the first appearance of any red vertex after the initial facet.
Its restriction face is that vertex, so its blue edge appeared earlier.
At the first facet using this blue edge, monotonicity forces the restriction
size to be at most one. A blue vertex first appears there. The bound of two
triangles on each blue edge makes this assignment injective. This requires
seven distinct blue vertices, although the polytope has only six.
-/

namespace OMA.S_mo_200264

variable {m : ℕ} {V : Type} [DecidableEq V]

/-- One sign for each coordinate of a cube corner. -/
abbrev CubeSign := Fin 3 → Bool
abbrev V₁₄ := (Fin 3 × Bool) ⊕ CubeSign

def sign14 (b : Bool) : ℤ := if b then 1 else -1

def point14Z : V₁₄ → Fin 3 → ℤ
  | .inl (i,b), j => if j = i then 5 * sign14 b else 0
  | .inr c, j => 2 * sign14 (c j)

def point14 (v : V₁₄) (j : Fin 3) : ℝ := point14Z v j

/-- The corner with signs `c` and the two matching axial vertices off axis `k`. -/
def facet14 (c : CubeSign) (k : Fin 3) : Finset V₁₄ :=
  insert (.inr c) ((Finset.univ.erase k).image (fun i => Sum.inl (i,c i)))

def facets14 : Finset (Finset V₁₄) :=
  Finset.univ.image (fun x : CubeSign × Fin 3 => facet14 x.1 x.2)

def axial14 : Finset V₁₄ := Finset.univ.image Sum.inl

theorem facet14_mem (c : CubeSign) (k : Fin 3) : facet14 c k ∈ facets14 :=
  Finset.mem_image.mpr ⟨(c,k), Finset.mem_univ _, rfl⟩

theorem inr_mem_facet14 {b c : CubeSign} {k} : Sum.inr b ∈ facet14 c k ↔ b = c := by
  simp [facet14]

theorem inl_mem_facet14 {i : Fin 3} {b : Bool} {c : CubeSign} {k} :
    Sum.inl (i,b) ∈ facet14 c k ↔ i ≠ k ∧ c i = b := by
  simp [facet14]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem facet14_counts : (facets14.card = 24) ∧
    (∀ c k, (facet14 c k).card = 3) ∧
    (∀ c k, (facets14.filter (fun F => F ∩ axial14 = facet14 c k ∩ axial14)).card ≤ 2) := by
  decide +kernel

theorem facet14_axial_pair_bound {F : Finset V₁₄} (hF : F ∈ facets14) :
    (facets14.filter (fun G => G ∩ axial14 = F ∩ axial14)).card ≤ 2 := by
  obtain ⟨⟨c,k⟩,_,rfl⟩ := Finset.mem_image.mp hF
  exact facet14_counts.2.2 c k

theorem facet14_vertex_counts {F : Finset V₁₄} (hF : F ∈ facets14) :
    (F ∩ axial14).card = 2 ∧ (F \ axial14).card = 1 := by
  obtain ⟨⟨c,k⟩,_,rfl⟩ := Finset.mem_image.mp hF
  have h : ∀ c k, (facet14 c k ∩ axial14).card = 2 ∧
      (facet14 c k \ axial14).card = 1 := by decide +kernel
  exact h c k

theorem facets14_cover (v : V₁₄) : ∃ F ∈ facets14, v ∈ F := by
  rcases v with ⟨i,b⟩ | c
  · obtain ⟨k, hk⟩ := exists_ne i
    exact ⟨_, facet14_mem (fun _ => b) k, inl_mem_facet14.mpr ⟨Ne.symm hk, rfl⟩⟩
  · exact ⟨_, facet14_mem c 0, inr_mem_facet14.mpr rfl⟩

/-- The supporting plane has height 10. Its normal has magnitude 1 on
the omitted axis and magnitude 2 on each of the other axes. -/
def normal14Z (c : CubeSign) (k i : Fin 3) : ℤ :=
  (if i = k then 1 else 2) * sign14 (c i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem normal14_certificate :
    ∀ c k v, dotProduct (normal14Z c k) (point14Z v) ≤ 10 ∧
      (dotProduct (normal14Z c k) (point14Z v) = 10 ↔ v ∈ facet14 c k) := by
  decide +kernel

private theorem dot14_cast (u : Fin 3 → ℤ) (v : V₁₄) :
    dotProduct (fun j => (u j : ℝ)) (point14 v) = (dotProduct u (point14Z v) : ℤ) := by
  simp [dotProduct, point14]

theorem facet14_exposed (c : CubeSign) (k : Fin 3) :
    ∃ a : Fin 3 → ℝ, a ≠ 0 ∧ maximizers point14 a = facet14 c k := by
  let a (j : Fin 3) := (normal14Z c k j : ℝ)
  have val (v : V₁₄) : dotProduct a (point14 v) ≤ 10 ∧
      (dotProduct a (point14 v) = 10 ↔ v ∈ facet14 c k) := by
    dsimp only [a]
    rw [dot14_cast]
    exact_mod_cast normal14_certificate c k v
  refine ⟨a, ?_, ?_⟩
  · intro h
    have := congrFun h k
    cases hb : c k <;> norm_num [a, normal14Z, sign14, hb] at this
  · classical
    ext v
    simp only [maximizers, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h
      apply (val v).2.mp
      exact le_antisymm (val v).1 (((val (.inr c)).2.mpr (inr_mem_facet14.mpr rfl)) ▸ h (.inr c))
    · intro hv w
      rw [(val v).2.mpr hv]
      exact (val w).1

/-- On a facet these three linear forms vanish off the diagonal and take
nonzero diagonal values. They witness linear independence of its vertices. -/
private def dual14 (c : CubeSign) (k : Fin 3) (v : V₁₄) (j : Fin 3) : ℤ :=
  match v with
  | .inr _ => if j = k then sign14 (c k) else 0
  | .inl (i,b) => (if j = i then sign14 b else 0) - (if j = k then sign14 (c k) else 0)

private def dualWeight14 : V₁₄ → ℤ
  | .inr _ => 2
  | .inl _ => 5

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem dual14_certificate : ∀ c k v, v ∈ facet14 c k →
    ∀ w, w ∈ facet14 c k → dotProduct (dual14 c k v) (point14Z w) =
      if w = v then dualWeight14 v else 0 := by
  decide +kernel

private theorem facet14_affineIndependent (c : CubeSign) (k : Fin 3) :
    AffineIndependent ℝ (fun i : facet14 c k ↦ point14 i.val) := by
  classical
  apply LinearIndependent.affineIndependent
  rw [linearIndependent_iff']
  intro s g he i hi
  let u (j : Fin 3) := (dual14 c k i.val j : ℝ)
  have hu (w : facet14 c k) : dotProduct u (point14 w.val) =
      if w = i then (dualWeight14 i.val : ℝ) else 0 := by
    rw [show dotProduct u (point14 w.val) = _ from dot14_cast _ _,
      dual14_certificate c k i.val i.property w.val w.property]
    by_cases h : w = i <;> simp [h] at *
  have hv := congrArg (dotProduct u) he
  simp only [dotProduct_sum, dotProduct_smul, dotProduct_zero, hu] at hv
  have hw : (dualWeight14 i.val : ℝ) ≠ 0 := by
    rcases i with ⟨v,hv⟩
    cases v <;> norm_num [dualWeight14]
  simpa [Finset.sum_ite_eq', hi, mul_ite, hw] using hv

private theorem point14_spans : affineSpan ℝ (Set.range point14) = ⊤ := by
  let S := affineSpan ℝ (Set.range point14)
  have mem (i : Fin 3) (b : Bool) : point14 (.inl (i,b)) ∈ S :=
    subset_affineSpan ℝ _ ⟨_,rfl⟩
  have origin : (0 : Fin 3 → ℝ) ∈ S := by
    convert S.smul_vsub_vadd_mem (1/2 : ℝ) (mem 0 true) (mem 0 false) (mem 0 false) using 1
    ext j
    fin_cases j <;> norm_num [point14, point14Z, sign14]
  apply top_unique
  intro x _
  have h := S.smul_vsub_vadd_mem (x 2 / 10) (mem 2 true) (mem 2 false)
      (S.smul_vsub_vadd_mem (x 1 / 10) (mem 1 true) (mem 1 false)
        (S.smul_vsub_vadd_mem (x 0 / 10) (mem 0 true) (mem 0 false) origin))
  convert h using 1
  ext i
  fin_cases i <;> norm_num [point14, point14Z, sign14, Fin.ext_iff]
  ring_nf
  rfl

private theorem dot14_axis (a : Fin 3 → ℝ) (i : Fin 3) (b : Bool) :
    dotProduct a (point14 (.inl (i,b))) = 5 * (a i * (sign14 b : ℝ)) := by
  simp [dotProduct, point14, point14Z, mul_ite, Finset.sum_ite_eq']
  ring

private theorem dot14_corner (a : Fin 3 → ℝ) (c : CubeSign) :
    dotProduct a (point14 (.inr c)) = 2 * ∑ i, a i * (sign14 (c i) : ℝ) := by
  simp only [dotProduct, point14, point14Z, Int.cast_mul, Int.cast_ofNat, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem sign14_le (x : ℝ) (b : Bool) : x * (sign14 b : ℝ) ≤ |x| := by
  cases b
  · simpa [sign14] using neg_le_abs x
  · simpa [sign14] using le_abs_self x

private theorem sign14_best (x : ℝ) : x * (sign14 (decide (0 ≤ x)) : ℝ) = |x| := by
  by_cases hx : 0 ≤ x
  · simp [hx, sign14, abs_of_nonneg hx]
  · simp [hx, sign14, abs_of_neg (lt_of_not_ge hx)]

private theorem sign14_lt (x : ℝ) (b : Bool) (hx : x ≠ 0) (hb : b ≠ decide (0 ≤ x)) :
    x * (sign14 b : ℝ) < |x| := by
  by_cases ht : 0 ≤ x
  · cases b <;> simp [ht, sign14, abs_of_nonneg ht] at hb ⊢
    exact lt_of_le_of_ne ht (Ne.symm hx)
  · cases b <;> simp [ht, sign14, abs_of_neg (lt_of_not_ge ht)] at hb ⊢
    exact lt_of_not_ge ht

/-- A supporting functional selects its own sign pattern. Some axial
vertex falls below the supporting plane, since otherwise the matching
cube corner would exceed the maximum. If a corner attains the maximum,
all three functional coefficients are nonzero and its signs are forced. -/
private theorem maximizers14_covered (a : Fin 3 → ℝ) (ha : a ≠ 0) :
    ∃ F ∈ facets14, maximizers point14 a ⊆ F := by
  classical
  obtain ⟨z,_,hz⟩ := Finset.exists_max_image (Finset.univ : Finset V₁₄)
    (fun v => dotProduct a (point14 v)) Finset.univ_nonempty
  let M := dotProduct a (point14 z)
  let c (i : Fin 3) := decide (0 ≤ a i)
  have hM (v : V₁₄) : dotProduct a (point14 v) ≤ M := hz v (Finset.mem_univ _)
  have hb (i : Fin 3) : 5 * |a i| ≤ M := by
    simpa [dot14_axis, c, sign14_best] using hM (.inl (i, c i))
  have hm : 0 < M := by
    by_contra! h
    apply ha
    funext j
    apply abs_nonpos_iff.mp
    linarith [hb j]
  have hc : 2 * ∑ i, |a i| ≤ M := by
    simpa [dot14_corner, c, sign14_best] using hM (.inr c)
  obtain ⟨k,hk⟩ : ∃ k : Fin 3, 5 * |a k| < M := by
    by_contra! h
    rw [Fin.sum_univ_three] at hc
    linarith [h 0, h 1, h 2]
  refine ⟨_, facet14_mem c k, ?_⟩
  intro v hv
  have hv' : dotProduct a (point14 v) = M := by
    apply le_antisymm (hM v)
    exact (Finset.mem_filter.mp hv).2 z
  rcases v with ⟨i,b⟩ | b
  · apply inl_mem_facet14.mpr
    rw [dot14_axis] at hv'
    have hn : a i ≠ 0 := by
      intro hi
      rw [hi, zero_mul, mul_zero] at hv'
      linarith
    constructor
    · rintro rfl
      linarith [sign14_le (a i) b]
    · by_contra h
      linarith [sign14_lt (a i) b hn (Ne.symm h), hb i]
  · apply inr_mem_facet14.mpr
    rw [dot14_corner] at hv'
    have hsum : (∑ i, a i * (sign14 (b i) : ℝ)) = ∑ i, |a i| := by
      apply le_antisymm (Finset.sum_le_sum (fun i _ => sign14_le _ _))
      linarith
    funext j
    by_contra hbj
    have hn : a j ≠ 0 := by
      intro hh
      simp only [Fin.sum_univ_three] at hsum hv'
      have hzero : |a j| = 0 := by rw [hh, abs_zero]
      fin_cases j <;> dsimp at hzero <;> linarith [hb 0, hb 1, hb 2]
    have hlt : (∑ i, a i * (sign14 (b i) : ℝ)) < ∑ i, |a i| :=
      Finset.sum_lt_sum (fun i _ => sign14_le _ _) ⟨j, Finset.mem_univ _, sign14_lt _ _ hn hbj⟩
    linarith

theorem realization14 : IsSimplicialRealization point14 facets14 := by
  refine ⟨point14_spans, facets14_cover, ?_, maximizers14_covered⟩
  intro F hF
  obtain ⟨⟨c,k⟩,_,rfl⟩ := Finset.mem_image.mp hF
  exact ⟨facet14_counts.2.1 c k, facet14_affineIndependent c k, facet14_exposed c k⟩


section NewFaces

/-- In a shelling, a face is new precisely when it contains the restriction face. -/
theorem newFace_iff_restriction_subset {s : Fin m → Finset V} (hs : IsShelling s)
    {j : Fin m} {T : Finset V} (hT : T ⊆ s j) :
    (¬ ∃ i : Fin m, i < j ∧ T ⊆ s i) ↔ restriction s j ⊆ T := by
  constructor
  · intro h x hx
    by_contra hxt
    obtain ⟨_, k, hk, hsub⟩ := Finset.mem_filter.mp hx
    apply h ⟨k, hk, ?_⟩
    intro y hy
    exact hsub (Finset.mem_erase.mpr ⟨fun hxy ↦ hxt (hxy ▸ hy), hT hy⟩)
  · rintro h ⟨i, hi, hTi⟩
    obtain ⟨k, hk, x, hx, hshared, herase⟩ := hs j i hi
    have hxr : x ∈ restriction s j := Finset.mem_filter.mpr ⟨hx, k, hk, herase⟩
    have hxold := hshared (Finset.mem_inter.mpr ⟨hTi (h hxr), hx⟩)
    simp at hxold

/-- No facet after the first has an empty restriction face. -/
theorem restriction_nonempty_of_prior {s : Fin m → Finset V} (hs : IsShelling s)
    {i j : Fin m} (hij : i < j) : (restriction s j).Nonempty := by
  obtain ⟨k, hk, x, hx, _, he⟩ := hs j i hij
  exact ⟨x, Finset.mem_filter.mpr ⟨hx, k, hk, he⟩⟩

/-- A vertex of the new facet first appears here precisely when its singleton
contains the restriction face. -/
theorem newVertex_iff_restriction_subset {s : Fin m → Finset V} (hs : IsShelling s)
    {j : Fin m} {x : V} (hx : x ∈ s j) :
    (∀ i : Fin m, i < j → x ∉ s i) ↔ restriction s j ⊆ {x} := by
  simpa using newFace_iff_restriction_subset hs (Finset.singleton_subset_iff.mpr hx)

end NewFaces

section Obstruction

private theorem earliest_index {P : Fin m → Prop} (hex : ∃ i, P i) :
    ∃ i, P i ∧ ∀ j, P j → i ≤ j := by
  classical
  let S := Finset.univ.filter P
  have hS : S.Nonempty := by
    obtain ⟨i, hi⟩ := hex
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  exact ⟨S.min' hS, (Finset.mem_filter.mp (S.min'_mem hS)).2,
    fun j hj ↦ S.min'_le j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)⟩

private def FirstAt (s : Fin m → Finset V) (i : Fin m) (x : V) : Prop :=
  x ∈ s i ∧ ∀ j, j < i → x ∉ s j

omit [DecidableEq V] in
private theorem firstAt_unique {s : Fin m → Finset V} {i j : Fin m} {x : V}
    (hi : FirstAt s i x) (hj : FirstAt s j x) : i = j := by
  exact le_antisymm (le_of_not_gt fun h ↦ hi.2 j h hj.1)
    (le_of_not_gt fun h ↦ hj.2 i h hi.1)

/-- Every red vertex after the first uses up a different blue vertex. The
earliest triangle on its blue edge has a restriction of size at most one.
If this triangle is after the first, that restriction is a fresh blue vertex. -/
private theorem red_card_bound {s : Fin m → Finset V} (hs : IsShelling s)
    (hm : Monotone fun j ↦ (restriction s j).card) (z : Fin m) (hz : ∀ i, z ≤ i)
    (red blue : Finset V) (hdis : Disjoint red blue)
    (r : Fin m → V) (e : Fin m → Finset V) (hr : ∀ i, r i ∈ red)
    (heb : ∀ i, e i ⊆ blue) (hen : ∀ i, (e i).Nonempty)
    (htri : ∀ i, s i = insert (r i) (e i))
    (hc : ∀ x ∈ red, ∃ i, x ∈ s i)
    (heq : ∀ i k, e i ⊆ s k → e i = e k)
    (htwo : ∀ k j l, k < j → k < l → e k = e j → e k = e l → j = l) :
    red.card ≤ blue.card + 1 := by
  classical
  have esub (i : Fin m) : e i ⊆ s i := htri i ▸ Finset.subset_insert _ _
  have qr (i : Fin m) {x : V} (hx : x ∈ red) (hi : x ∈ s i) : x = r i := by
    rw [htri] at hi
    exact (Finset.mem_insert.mp hi).resolve_right
      (fun he ↦ Finset.disjoint_left.mp hdis hx (heb i he))
  let R := red.erase (r z)
  have witness (x : R) : ∃ (j k : Fin m) (u : blue),
      x.val = r j ∧ k < j ∧ e k = e j ∧ FirstAt s k u.val := by
    obtain ⟨hxz, hxr⟩ := Finset.mem_erase.mp x.property
    obtain ⟨j, hxj, hminj⟩ := earliest_index (hc x.val hxr)
    have hlabel := qr j hxr hxj
    have hzj : z < j := lt_of_le_of_ne (hz j) (fun h ↦ hxz (h ▸ hlabel))
    have hnewx : ∀ i, i < j → x.val ∉ s i := fun i hi hxi ↦ (hminj i hxi).not_gt hi
    have hrest := (newVertex_iff_restriction_subset hs hxj).mp hnewx
    have hsmall : (restriction s j).card ≤ 1 := by
      simpa using Finset.card_le_card hrest
    obtain ⟨v, hv⟩ := restriction_nonempty_of_prior hs hzj
    have hvx : v = x.val := Finset.mem_singleton.mp (hrest hv)
    obtain ⟨_, i, hij, hei⟩ := Finset.mem_filter.mp hv
    have heold : e j ⊆ s i := by
      intro a ha
      apply hei
      refine Finset.mem_erase.mpr ⟨?_, esub j ha⟩
      rintro rfl
      exact Finset.disjoint_left.mp hdis hxr (hvx ▸ heb j ha)
    obtain ⟨k, hek, hkmin⟩ := earliest_index (P := fun k ↦ e j ⊆ s k) ⟨i, heold⟩
    have hkj := lt_of_le_of_lt (hkmin i heold) hij
    have hekj := (heq j k hek).symm
    have heNew : ¬ ∃ i, i < k ∧ e j ⊆ s i := by
      rintro ⟨i, hi, he⟩
      exact (hkmin i he).not_gt hi
    have hRk := (newFace_iff_restriction_subset hs hek).mp heNew
    by_cases hzk : z = k
    · obtain ⟨u, hu⟩ := hen j
      exact ⟨j, k, ⟨u, heb j hu⟩, hlabel, hkj, hekj, hek hu,
        fun i hi ↦ False.elim ((hzk ▸ hz i).not_gt hi)⟩
    · obtain ⟨u, hu⟩ := restriction_nonempty_of_prior hs (lt_of_le_of_ne (hz k) hzk)
      have hRu : restriction s k ⊆ {u} := by
        intro v hv
        apply Finset.mem_singleton.mpr
        exact Finset.card_le_one.mp (le_trans (hm hkj.le) hsmall) v hv u hu
      have huS := hek (hRk hu)
      exact ⟨j, k, ⟨u, heb j (hRk hu)⟩, hlabel, hkj, hekj, huS,
        (newVertex_iff_restriction_subset hs huS).mpr hRu⟩
  choose j k u hlabel hlt hEq hFirst using witness
  have inj : Function.Injective u := by
    intro x y he
    have hK := firstAt_unique (hFirst x) (show FirstAt s (k y) (u x).val from he ▸ hFirst y)
    have hJ := htwo (k x) (j x) (j y) (hlt x) (hK ▸ hlt y) (hEq x) (hK ▸ hEq y)
    exact Subtype.ext ((hlabel x).trans ((congrArg r hJ).trans (hlabel y).symm))
  have hcard := Fintype.card_le_of_injective u inj
  simp only [Fintype.card_coe, R, Finset.card_erase_of_mem (hr z)] at hcard
  omega

end Obstruction

section ExplicitObstruction

private def corners14 : Finset V₁₄ := Finset.univ.image Sum.inr

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem facet14_color_data :
    corners14.card = 8 ∧ axial14.card = 6 ∧ Disjoint corners14 axial14 ∧
    ∀ c k, (facet14 c k ∩ axial14).card = 2 ∧
      facet14 c k = insert (.inr c) (facet14 c k ∩ axial14) := by
  decide +kernel

theorem facets14_not_selfIndexing : ¬ HasSelfIndexingShelling facets14 := by
  rintro ⟨f, hs, hm⟩
  let s (i : Fin facets14.card) := (f i).val
  have sinj : Function.Injective s := Subtype.val_injective.comp f.injective
  have hform (i : Fin facets14.card) : ∃ c k, s i = facet14 c k := by
    obtain ⟨⟨c,k⟩, _, he⟩ := Finset.mem_image.mp (f i).property
    exact ⟨c, k, he.symm⟩
  choose c k hform using hform
  let e (i : Fin facets14.card) := s i ∩ axial14
  obtain ⟨hred, hblue, hdis, hdata⟩ := facet14_color_data
  have ecard (i) : (e i).card = 2 := by simpa [e, hform i] using (hdata (c i) (k i)).1
  have htri (i) : s i = insert (.inr (c i)) (e i) := by
    simpa [e, hform i] using (hdata (c i) (k i)).2
  have cover (x : V₁₄) : ∃ i, x ∈ s i := by
    obtain ⟨F, hF, hx⟩ := facets14_cover x
    exact ⟨f.symm ⟨F, hF⟩, by simpa [s] using hx⟩
  have htwo (i j l : Fin facets14.card) (hij : i < j) (hil : i < l)
      (hej : e i = e j) (hel : e i = e l) : j = l := by
    by_contra hjl
    let pairs := facets14.filter fun F ↦ F ∩ axial14 = e i
    have hmem (t : Fin facets14.card) (ht : e t = e i) : s t ∈ pairs :=
      Finset.mem_filter.mpr ⟨(f t).property, ht⟩
    have hsub : {s i, s j, s l} ⊆ pairs := by
      simpa only [Finset.insert_subset_iff, Finset.singleton_subset_iff] using
        And.intro (hmem i rfl) ⟨hmem j hej.symm, hmem l hel.symm⟩
    have hthree : ({s i, s j, s l} : Finset (Finset V₁₄)).card = 3 :=
      Finset.card_triple_eq_three_iff.mpr ⟨sinj.ne hij.ne, sinj.ne hil.ne, sinj.ne hjl⟩
    have hle := Finset.card_le_card hsub
    have hbound : pairs.card ≤ 2 := facet14_axial_pair_bound (f i).property
    omega
  let z : Fin facets14.card := ⟨0, by rw [facet14_counts.1]; decide⟩
  have hcount := red_card_bound hs hm z (fun _ ↦ Nat.zero_le _) corners14 axial14 hdis
    (fun i ↦ Sum.inr (c i)) e (fun i ↦ Finset.mem_image.mpr ⟨c i, Finset.mem_univ _, rfl⟩)
    (fun _ ↦ Finset.inter_subset_right)
    (fun i ↦ Finset.card_pos.mp (by rw [ecard i]; decide))
    htri (fun x _ ↦ cover x)
    (fun i j he ↦ Finset.eq_of_subset_of_card_le
      (Finset.subset_inter he Finset.inter_subset_right) (by rw [ecard j, ecard i]))
    htwo
  omega

end ExplicitObstruction

end OMA.S_mo_200264

open OMA.S_mo_200264 in
theorem OMA.solution : type_of% @OMA.S_mo_200264.main := by
  exact ⟨3, V₁₄, inferInstance, inferInstance, point14, facets14, realization14,
    facets14_not_selfIndexing⟩
