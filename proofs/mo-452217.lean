import OMAStatements.S_mo_452217

/-!
Counterexample to Question 1 of MathOverflow 452217.
https://mathoverflow.net/questions/452217
Credit: @bUbUsHeD, developed with Codex.

The compact space is three copies of a convergent sequence. Each finite level
is a three-vertex path, with endpoint masses and edge conductances a_n=2^(-(n+1))
and midpoint mass a_n^2. The form domain is the closed graph of the weighted
edge gradient. The continuous bounded vector (-1,0,1) has Af=f, whereas the
generator of its square would contribute 4 to the squared L2 norm at every
midpoint. The compactness, measure regularity, form closedness, both densities,
Markov property, and continuous bilinear L1 carre du champ are proved below.

This accompanies its statement in the same batch. Source-fidelity review of
the statement remains required before the result is credited.
-/

noncomputable section

namespace DirichletCounterexample.Space

open MeasureTheory
open scoped ENNReal NNReal Topology

abbrev X := OnePoint ℕ × Fin 3

instance : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
instance : MeasurableSpace X := borel X
instance : BorelSpace X := ⟨rfl⟩

def a (n : ℕ) : ℝ≥0∞ := (2⁻¹ : ℝ≥0∞) ^ (n + 1)

def weight : X → ℝ≥0∞
  | (OnePoint.infty, _) => 0
  | (OnePoint.some n, i) => if i = 1 then a n ^ 2 else a n

def μ : Measure X := Measure.sum fun x => weight x • Measure.dirac x

lemma singleton_mass (x : X) : μ {x} = weight x :=
  Measure.sum_smul_dirac_singleton

lemma a_pos (n : ℕ) : 0 < a n := by
  exact ENNReal.pow_pos (by norm_num) _

lemma a_le_one (n : ℕ) : a n ≤ 1 := by
  exact pow_le_one₀ (by simp) (by norm_num)

lemma weight_le (n : ℕ) (i : Fin 3) : weight (OnePoint.some n, i) ≤ a n := by
  simp only [weight]
  split_ifs
  · calc
      a n ^ 2 = a n * a n := pow_two _
      _ ≤ a n * 1 := by gcongr; exact a_le_one n
      _ = a n := mul_one _
  · rfl

lemma weight_pos (n : ℕ) (i : Fin 3) : 0 < weight (OnePoint.some n, i) := by
  have ha := a_pos n
  simp only [weight]
  split_ifs <;> positivity

lemma mass_bound : μ Set.univ ≤ 3 := by
  simp only [μ, Measure.sum_apply _ MeasurableSet.univ, Measure.smul_apply,
    Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
  rw [ENNReal.tsum_prod']
  have heq := OnePoint.coe_injective.tsum_eq
    (f := fun p : OnePoint ℕ => ∑' i : Fin 3, weight (p, i)) (by
      intro p hp
      cases p using OnePoint.rec with
      | infty => simp [Function.mem_support, weight] at hp
      | coe n => exact ⟨n, rfl⟩)
  rw [← heq]
  simp only [weight]
  calc
    ∑' n : ℕ, ∑' i : Fin 3, (if i = 1 then a n ^ 2 else a n) ≤
        ∑' n : ℕ, ∑' _ : Fin 3, a n := by
      apply ENNReal.tsum_le_tsum
      intro n
      exact ENNReal.tsum_le_tsum (weight_le n)
    _ = 3 := by
      simp [a, ENNReal.tsum_mul_left, ENNReal.tsum_geometric_add_one]
      rw [ENNReal.inv_mul_cancel (by norm_num) (by finiteness), mul_one]

instance : IsFiniteMeasure μ := ⟨mass_bound.trans_lt (by norm_num)⟩
instance : μ.Regular := inferInstance

lemma dense_atoms : DenseRange (fun p : ℕ × Fin 3 => ((OnePoint.some p.1, p.2) : X)) := by
  exact OnePoint.denseRange_coe.prodMap denseRange_id

instance : μ.IsOpenPosMeasure where
  open_pos U hU hne := by
    obtain ⟨p, hp⟩ := dense_atoms.exists_mem_open hU hne
    have hpos : 0 < μ {((OnePoint.some p.1, p.2) : X)} := by
      rw [singleton_mass]
      exact weight_pos _ _
    exact ne_of_gt (hpos.trans_le (measure_mono (Set.singleton_subset_iff.mpr hp)))

lemma ae_iff_atoms {P : X → Prop} : (∀ᵐ x ∂μ, P x) ↔ ∀ n i, P (OnePoint.some n, i) := by
  rw [ae_iff_of_countable]
  constructor
  · intro h n i
    exact h _ (by rw [singleton_mass]; exact (weight_pos n i).ne')
  · rintro h ⟨(_ | n), i⟩ hx
    · simp [singleton_mass, weight] at hx
    · exact h n i

def evalAtom (n : ℕ) (i : Fin 3) : Lp ℝ 2 μ →L[ℝ] ℝ :=
  (μ.real {(OnePoint.some n, i)})⁻¹ •
    innerSL ℝ (indicatorConstLp 2 (measurableSet_singleton (OnePoint.some n, i))
      (measure_ne_top μ _) (1 : ℝ))

lemma evalAtom_apply (n : ℕ) (i : Fin 3) (f : Lp ℝ 2 μ) :
    evalAtom n i f = f (OnePoint.some n, i) := by
  have hm : μ.real {(OnePoint.some n, i)} ≠ 0 := by
    apply (ENNReal.toReal_pos _ (measure_ne_top μ _)).ne'
    rw [singleton_mass]
    exact (weight_pos n i).ne'
  simp only [evalAtom, ContinuousLinearMap.smul_apply, innerSL_apply_apply,
    L2.inner_indicatorConstLp_one, integral_singleton, smul_eq_mul]
  change (μ.real {(OnePoint.some n, i)})⁻¹ *
    (μ.real {(OnePoint.some n, i)} * f (OnePoint.some n, i)) = _
  rw [← mul_assoc, inv_mul_cancel₀ hm, one_mul]

abbrev Edge := ℕ × Fin 2
abbrev GradientSpace := lp (fun _ : Edge => ℝ) 2
abbrev Ambient := WithLp 2 (Lp ℝ 2 μ × GradientSpace)

def endpoint (i : Fin 2) : Fin 3 := if i = 0 then 0 else 2

def gradientCoordinate (e : Edge) : Lp ℝ 2 μ →L[ℝ] ℝ :=
  Real.sqrt (a e.1).toReal • (evalAtom e.1 (endpoint e.2) - evalAtom e.1 1)

def constraint (e : Edge) : Ambient →L[ℝ] ℝ :=
  (lp.evalCLM ℝ (fun _ : Edge => ℝ) 2 e).comp (WithLp.sndL 2 ℝ _ _) -
    (gradientCoordinate e).comp (WithLp.fstL 2 ℝ _ _)

def formSubmodule : Submodule ℝ Ambient := ⨅ e : Edge, (constraint e).ker

lemma formSubmodule_closed : IsClosed (formSubmodule : Set Ambient) := by
  simp only [formSubmodule, Submodule.coe_iInf]
  exact isClosed_iInter fun e => (constraint e).isClosed_ker

abbrev F := formSubmodule

instance : CompleteSpace F := formSubmodule_closed.completeSpace_coe

def j : F →L[ℝ] Lp ℝ 2 μ :=
  (WithLp.fstL 2 ℝ _ _).comp formSubmodule.subtypeL

def gradient : F →L[ℝ] GradientSpace :=
  (WithLp.sndL 2 ℝ _ _).comp formSubmodule.subtypeL

lemma formSubmodule_mem (v : Ambient) : v ∈ formSubmodule ↔
    ∀ e : Edge, v.snd e = gradientCoordinate e v.fst := by
  simp [formSubmodule, constraint, lp.evalCLM, lp.evalₗ, sub_eq_zero]
  rfl

lemma gradient_apply (f : F) (e : Edge) :
    gradient f e = Real.sqrt (a e.1).toReal *
      (j f (OnePoint.some e.1, endpoint e.2) - j f (OnePoint.some e.1, 1)) := by
  have h := (formSubmodule_mem f.val).mp f.property e
  simpa [gradient, j, gradientCoordinate, evalAtom_apply] using h

lemma j_injective : Function.Injective j := by
  intro f g h
  apply Subtype.ext
  apply WithLp.ofLp_injective 2
  apply Prod.ext
  · exact h
  · apply lp.ext
    funext e
    have hf := (formSubmodule_mem f.val).mp f.property e
    have hg := (formSubmodule_mem g.val).mp g.property e
    change (f.val).fst = (g.val).fst at h
    exact hf.trans ((congrArg (gradientCoordinate e) h).trans hg.symm)

lemma inner_decomposition (f g : F) :
    inner ℝ f g = inner ℝ (j f) (j g) + inner ℝ (gradient f) (gradient g) := rfl

lemma energy_nonnegative (f : F) : 0 ≤ inner ℝ f f - inner ℝ (j f) (j f) := by
  rw [inner_decomposition]
  simpa using real_inner_self_nonneg (gradient f)

def liftFunction (f : Lp ℝ 2 μ) (hf : Memℓp (fun e => gradientCoordinate e f) 2) : F :=
  ⟨WithLp.toLp 2 (f, ⟨_, hf⟩), (formSubmodule_mem _).mpr (fun _ => rfl)⟩

@[simp] lemma j_liftFunction (f : Lp ℝ 2 μ)
    (hf : Memℓp (fun e => gradientCoordinate e f) 2) : j (liftFunction f hf) = f := rfl

lemma a_toReal (n : ℕ) : (a n).toReal = (1 / 2 : ℝ) ^ (n + 1) := by
  simp [a, ENNReal.toReal_pow, ENNReal.toReal_inv, one_div]

lemma summable_a_real : Summable (fun n => (a n).toReal) := by
  simp_rw [a_toReal]
  exact (summable_nat_add_iff 1).2 summable_geometric_two

lemma summable_a_edges : Summable (fun e : Edge => (a e.1).toReal) := by
  simpa using summable_a_real.mul_of_nonneg
    (hasSum_fintype (fun _ : Fin 2 => (1 : ℝ))).summable
    (fun _ => ENNReal.toReal_nonneg) (fun _ => zero_le_one)

lemma sqrt_a_mem : Memℓp (fun e : Edge => Real.sqrt (a e.1).toReal) 2 := by
  apply memℓp_gen
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs,
    Real.sq_sqrt ENNReal.toReal_nonneg] using summable_a_edges

lemma bounded_gradient_mem (f : Lp ℝ 2 μ) (C : ℝ)
    (hC : ∀ n i, |f (OnePoint.some n, i)| ≤ C) :
    Memℓp (fun e => gradientCoordinate e f) 2 := by
  apply (sqrt_a_mem.const_mul (2 * C)).mono
  intro e
  simp only [gradientCoordinate, smul_apply, ContinuousLinearMap.sub_apply,
    evalAtom_apply, smul_eq_mul, norm_mul, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _)]
  calc
    Real.sqrt (a e.1).toReal *
        |f (OnePoint.some e.1, endpoint e.2) - f (OnePoint.some e.1, 1)| ≤
      Real.sqrt (a e.1).toReal * (C + C) := by
        gcongr
        exact (abs_sub _ _).trans (add_le_add (hC _ _) (hC _ _))
    _ = _ := by ring

def ofContinuous (c : C(X, ℝ)) : F :=
  liftFunction (ContinuousMap.toLp 2 μ ℝ c) (bounded_gradient_mem _ ‖c‖ (by
    intro n i
    have hc := (ae_iff_atoms.mp (ContinuousMap.coeFn_toLp μ c (p := 2) (𝕜 := ℝ))) n i
    rw [hc]
    exact c.norm_coe_le_norm _))

lemma ofContinuous_ae (c : C(X, ℝ)) : j (ofContinuous c) =ᵐ[μ] c :=
  ContinuousMap.coeFn_toLp μ c

lemma j_denseRange : DenseRange j := by
  apply (ContinuousMap.toLp_denseRange (E := ℝ) (p := 2) μ ℝ (by norm_num)).mono
  rintro _ ⟨c, rfl⟩
  exact ⟨ofContinuous c, rfl⟩

def clamp (x : ℝ) : ℝ := min (max 0 x) 1

lemma clamp_lipschitz : LipschitzWith 1 clamp :=
  (LipschitzWith.id.const_max 0).min_const 1

lemma clamp_zero : clamp 0 = 0 := by norm_num [clamp]

def clampL2 (f : Lp ℝ 2 μ) : Lp ℝ 2 μ := clamp_lipschitz.compLp clamp_zero f

lemma clampL2_atom (f : Lp ℝ 2 μ) (n : ℕ) (i : Fin 3) :
    clampL2 f (OnePoint.some n, i) = clamp (f (OnePoint.some n, i)) :=
  ae_iff_atoms.mp (clamp_lipschitz.coeFn_compLp clamp_zero f) n i

lemma gradient_clamp_bound (f : F) (e : Edge) :
    ‖gradientCoordinate e (clampL2 (j f))‖ ≤ ‖gradient f e‖ := by
  simp only [gradientCoordinate, smul_apply, ContinuousLinearMap.sub_apply,
    evalAtom_apply, clampL2_atom, smul_eq_mul, gradient_apply, norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  simpa only [dist_eq_norm, NNReal.coe_one, one_mul] using
    clamp_lipschitz.dist_le_mul (j f (OnePoint.some e.1, endpoint e.2))
      (j f (OnePoint.some e.1, 1))

def clampF (f : F) : F := liftFunction (clampL2 (j f))
  ((lp.memℓp (gradient f)).mono' (gradient_clamp_bound f))

lemma clampF_ae (f : F) :
    ∀ᵐ x ∂μ, j (clampF f) x = min (max 0 (j f x)) 1 :=
  clamp_lipschitz.coeFn_compLp clamp_zero (j f)

lemma clampF_energy_le (f : F) :
    inner ℝ (clampF f) (clampF f) - inner ℝ (j (clampF f)) (j (clampF f)) ≤
      inner ℝ f f - inner ℝ (j f) (j f) := by
  have hn : ‖gradient (clampF f)‖ ≤ ‖gradient f‖ :=
    lp.norm_mono (by norm_num : (2 : ℝ≥0∞) ≠ 0) (gradient_clamp_bound f)
  rw [inner_decomposition, inner_decomposition]
  simp only [add_sub_cancel_left, real_inner_self_eq_norm_sq]
  exact sq_le_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mpr hn

def blockSet (n : ℕ) : Set X := {x | x.1 = OnePoint.some n}

lemma blockSet_clopen (n : ℕ) : IsClopen (blockSet n) := by
  have ho : IsOpen ({OnePoint.some n} : Set (OnePoint ℕ)) := by
    simpa only [Set.image_singleton] using
      OnePoint.isOpenMap_coe {n} (isOpen_discrete {n})
  exact ⟨isClosed_singleton.preimage continuous_fst, ho.preimage continuous_fst⟩

def blockC (n : ℕ) (u : Fin 3 → ℝ) : C(X, ℝ) where
  toFun := (blockSet n).indicator (fun x => u x.2)
  continuous_toFun := (blockSet_clopen n).continuous_indicator
    ((continuous_of_discreteTopology : Continuous u).comp continuous_snd)

def blockF (f : F) (n : ℕ) : F :=
  ofContinuous (blockC n (fun i => j f (OnePoint.some n, i)))

lemma j_blockF (f : F) (n m : ℕ) (i : Fin 3) :
    j (blockF f n) (OnePoint.some m, i) =
      if m = n then j f (OnePoint.some m, i) else 0 := by
  have h := ae_iff_atoms.mp
    (ofContinuous_ae (blockC n (fun i => j f (OnePoint.some n, i)))) m i
  by_cases hm : m = n
  · subst m
    simpa [blockF, blockC, blockSet, Set.indicator] using h
  · simpa [blockF, blockC, blockSet, Set.indicator, OnePoint.some_eq_iff, hm] using h

lemma gradient_blockF (f : F) (n : ℕ) (e : Edge) :
    gradient (blockF f n) e = if e.1 = n then gradient f e else 0 := by
  rw [gradient_apply, j_blockF, j_blockF]
  split_ifs with h
  · exact (gradient_apply f e).symm
  · simp

lemma inner_blockF (f : F) (n : ℕ) :
    inner ℝ f (blockF f n) = inner ℝ (blockF f n) (blockF f n) := by
  rw [inner_decomposition, inner_decomposition]
  congr 1
  · rw [L2.inner_def, L2.inner_def]
    apply integral_congr_ae
    apply ae_iff_atoms.mpr
    intro m i
    simp only [j_blockF]
    split_ifs with h <;> simp
  · rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
    apply tsum_congr
    intro e
    simp only [gradient_blockF]
    split_ifs with h <;> simp

def continuousLift : C(X, ℝ) →ₗ[ℝ] F where
  toFun := ofContinuous
  map_add' c d := j_injective (by simp [ofContinuous])
  map_smul' r c := j_injective (by simp [ofContinuous])

lemma continuousLift_denseRange : DenseRange continuousLift := by
  change Dense (continuousLift.range : Set F)
  apply Submodule.dense_iff_topologicalClosure_eq_top.mpr
  rw [← Submodule.orthogonal_orthogonal_eq_closure]
  suffices continuousLift.rangeᗮ = ⊥ by simp [this]
  apply (Submodule.eq_bot_iff _).mpr
  intro f hf
  apply j_injective
  apply Lp.ext
  apply ae_iff_atoms.mpr
  intro n i
  have hz : blockF f n = 0 := by
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    rw [← inner_blockF]
    exact (Submodule.mem_orthogonal' _ _).mp hf _
      ⟨blockC n (fun i => j f (OnePoint.some n, i)), rfl⟩
  have he := j_blockF f n n i
  rw [hz] at he
  simpa using he.symm

def atomL1 (n : ℕ) (i : Fin 3) : Lp ℝ 1 μ :=
  indicatorConstLp 1 (measurableSet_singleton (OnePoint.some n, i))
    (measure_ne_top μ _) (μ.real {(OnePoint.some n, i)})⁻¹

lemma atom_mass_pos (n : ℕ) (i : Fin 3) : 0 < μ.real {(OnePoint.some n, i)} := by
  apply ENNReal.toReal_pos _ (measure_ne_top μ _)
  rw [singleton_mass]
  exact (weight_pos n i).ne'

lemma atomL1_norm (n : ℕ) (i : Fin 3) : ‖atomL1 n i‖ = 1 := by
  have hm := atom_mass_pos n i
  rw [atomL1, norm_indicatorConstLp (by norm_num) (by norm_num)]
  simp [Real.norm_eq_abs, abs_of_pos hm, inv_mul_cancel₀ hm.ne']

def edgeAtom (e : Edge) : Lp ℝ 1 μ := atomL1 e.1 (endpoint e.2) + atomL1 e.1 1

lemma edgeAtom_norm (e : Edge) : ‖edgeAtom e‖ ≤ 2 := by
  calc
    ‖edgeAtom e‖ ≤ ‖atomL1 e.1 (endpoint e.2)‖ + ‖atomL1 e.1 1‖ := norm_add_le _ _
    _ = 2 := by rw [atomL1_norm, atomL1_norm]; norm_num

def edgeB (e : Edge) : ℝ →L[ℝ] ℝ →L[ℝ] Lp ℝ 1 μ :=
  ((ContinuousLinearMap.toSpanSingleton ℝ (edgeAtom e)).postcomp ℝ).comp
    (ContinuousLinearMap.mul ℝ ℝ)

lemma edgeB_apply (e : Edge) (x y : ℝ) : edgeB e x y = (x * y) • edgeAtom e := rfl

set_option maxHeartbeats 1000000 in
lemma edgeB_norm (e : Edge) : ‖edgeB e‖ ≤ (2 : ℝ≥0) := by
  refine (edgeB e).opNorm_le_bound (by norm_num) (fun x => ?_)
  refine (edgeB e x).opNorm_le_bound (by positivity) (fun y => ?_)
  rw [edgeB_apply, norm_smul, norm_mul]
  calc
    ‖x‖ * ‖y‖ * ‖edgeAtom e‖ ≤ ‖x‖ * ‖y‖ * 2 := by
      gcongr
      exact edgeAtom_norm e
    _ = _ := by simp; ring

def carre : F →L[ℝ] F →L[ℝ] Lp ℝ 1 μ :=
  (lp.dualPairing 2 2 edgeB edgeB_norm).bilinearComp gradient gradient

lemma carre_series (f g : F) :
    carre f g = ∑' e : Edge, (gradient f e * gradient g e) • edgeAtom e := rfl

lemma carre_summable (f g : F) :
    Summable (fun e : Edge => (gradient f e * gradient g e) • edgeAtom e) :=
  (lp.memℓp (lp.holder 1 edgeB edgeB_norm (gradient f) (gradient g))).summable_of_one

lemma carre_symm (f g : F) : carre f g = carre g f := by
  rw [carre_series, carre_series]
  exact tsum_congr fun e => congrArg (fun r : ℝ => r • edgeAtom e)
    (mul_comm (gradient f e) (gradient g e))

def test (h : F) (hb : MemLp (j h) ⊤ μ) : Lp ℝ 1 μ →L[ℝ] ℝ :=
  (ContinuousLinearMap.mul ℝ ℝ).lpPairing μ ⊤ 1 (hb.toLp (j h))

lemma test_apply (h : F) (hb : MemLp (j h) ⊤ μ) (v : Lp ℝ 1 μ) :
    test h hb v = ∫ x, j h x * v x ∂μ := by
  rw [test, ContinuousLinearMap.lpPairing_eq_integral]
  apply integral_congr_ae
  filter_upwards [hb.coeFn_toLp] with x hx
  simp [hx]

lemma test_atom (h : F) (hb : MemLp (j h) ⊤ μ) (n : ℕ) (i : Fin 3) :
    test h hb (atomL1 n i) = j h (OnePoint.some n, i) := by
  rw [test_apply]
  let x₀ : X := (OnePoint.some n, i)
  have ha : atomL1 n i =ᵐ[μ] ({x₀} : Set X).indicator
      (fun _ => (μ.real {x₀})⁻¹) := indicatorConstLp_coeFn
  calc
    ∫ x, j h x * atomL1 n i x ∂μ =
        ∫ x, j h x * ({x₀} : Set X).indicator (fun _ => (μ.real {x₀})⁻¹) x ∂μ :=
      integral_congr_ae (ha.mono (fun x hx => congrArg (fun r : ℝ => j h x * r) hx))
    _ = ∫ x in {x₀}, j h x * (μ.real {x₀})⁻¹ ∂μ := by
      rw [← integral_indicator (measurableSet_singleton x₀)]
      congr 1
      funext x
      by_cases hx : x ∈ ({x₀} : Set X) <;> simp [hx]
    _ = μ.real {x₀} * (j h x₀ * (μ.real {x₀})⁻¹) := integral_singleton _ _
    _ = j h x₀ := by
      have hm := (atom_mass_pos n i).ne'
      dsimp [x₀]
      field_simp

lemma test_carre (h : F) (hb : MemLp (j h) ⊤ μ) (f g : F) :
    test h hb (carre f g) = ∑' e : Edge, (gradient f e * gradient g e) *
      (j h (OnePoint.some e.1, endpoint e.2) + j h (OnePoint.some e.1, 1)) := by
  rw [carre_series, (test h hb).map_tsum (carre_summable f g)]
  apply tsum_congr
  intro e
  simp only [map_smul, smul_eq_mul, edgeAtom, map_add, test_atom]

def energy (f g : F) : ℝ := inner ℝ f g - inner ℝ (j f) (j g)

lemma energy_eq_gradient (f g : F) : energy f g = inner ℝ (gradient f) (gradient g) := by
  rw [energy, inner_decomposition]
  ring

lemma carre_identity (f g h fh gh fg : F) (hb : MemLp (j h) ⊤ μ)
    (hfh : ∀ᵐ x ∂μ, j fh x = j f x * j h x)
    (hgh : ∀ᵐ x ∂μ, j gh x = j g x * j h x)
    (hfg : ∀ᵐ x ∂μ, j fg x = j f x * j g x) :
    energy fh g + energy gh f - energy h fg = ∫ x, j h x * carre f g x ∂μ := by
  rw [← test_apply h hb (carre f g), test_carre]
  have hs := ((lp.hasSum_inner (𝕜 := ℝ) (gradient fh) (gradient g)).add
    (lp.hasSum_inner (𝕜 := ℝ) (gradient gh) (gradient f))).sub
    (lp.hasSum_inner (𝕜 := ℝ) (gradient h) (gradient fg))
  calc
    energy fh g + energy gh f - energy h fg =
        ∑' e : Edge, (inner ℝ (gradient fh e) (gradient g e) +
          inner ℝ (gradient gh e) (gradient f e) - inner ℝ (gradient h e) (gradient fg e)) := by
      simpa only [energy_eq_gradient] using hs.tsum_eq.symm
    _ = _ := by
      apply tsum_congr
      intro e
      simp only [gradient_apply, Real.inner_apply, ae_iff_atoms.mp hfh,
        ae_iff_atoms.mp hgh, ae_iff_atoms.mp hfg]
      ring

def point (p : ℕ × Fin 3) : X := (OnePoint.some p.1, p.2)

lemma point_injective : Function.Injective point := by
  rintro ⟨n, i⟩ ⟨m, k⟩ h
  have hn := OnePoint.coe_injective (congrArg Prod.fst h)
  have hi := congrArg Prod.snd h
  exact Prod.ext hn hi

lemma integral_blocks (u : X → ℝ) (hu : Integrable u μ) :
    ∫ x, u x ∂μ = ∑' n : ℕ, ∑ i : Fin 3,
      (weight (OnePoint.some n, i)).toReal * u (OnePoint.some n, i) := by
  have hs : Summable (fun x : X => (weight x).toReal * u x) := by
    apply Summable.of_norm
    simpa only [norm_mul, Real.norm_of_nonneg ENNReal.toReal_nonneg]
      using hu.summable_of_dirac
  have hr := point_injective.tsum_eq
    (f := fun x : X => (weight x).toReal * u x) (by
      rintro ⟨x, i⟩ hx
      cases x using OnePoint.rec with
      | infty => simp [Function.mem_support, weight] at hx
      | coe n => exact ⟨(n, i), rfl⟩)
  rw [μ, integral_sum_dirac (fun x => by rw [← singleton_mass]; exact measure_ne_top μ _)]
  simp only [smul_eq_mul]
  rw [← hr]
  simpa only [Function.comp_apply, point, tsum_fintype]
    using (hs.comp_injective point_injective).tsum_prod

lemma inner_blocks (f g : Lp ℝ 2 μ) :
    inner ℝ f g = ∑' n : ℕ, ∑ i : Fin 3,
      (weight (OnePoint.some n, i)).toReal *
        inner ℝ (f (OnePoint.some n, i)) (g (OnePoint.some n, i)) :=
  integral_blocks _ (L2.integrable_inner (𝕜 := ℝ) f g)

def eigenC : C(X, ℝ) where
  toFun x := ![-1, 0, 1] x.2
  continuous_toFun := continuous_of_discreteTopology.comp continuous_snd

def eigen : F := ofContinuous eigenC

lemma eigen_atom (n : ℕ) (i : Fin 3) : j eigen (OnePoint.some n, i) = ![-1, 0, 1] i :=
  ae_iff_atoms.mp (ofContinuous_ae eigenC) n i

lemma eigen_bounded : MemLp (j eigen) ⊤ μ := by
  apply memLp_top_of_bound (Lp.aestronglyMeasurable _) 1
  apply ae_iff_atoms.mpr
  intro n i
  rw [eigen_atom]
  fin_cases i <;> norm_num

lemma eigen_generator (g : F) : energy eigen g = inner ℝ (j eigen) (j g) := by
  rw [energy_eq_gradient, lp.inner_eq_tsum, inner_blocks]
  rw [(lp.summable_inner (𝕜 := ℝ) (gradient eigen) (gradient g)).tsum_prod]
  apply tsum_congr
  intro n
  simp only [tsum_fintype, Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ,
    gradient_apply, eigen_atom, Real.inner_apply, weight, endpoint]
  norm_num
  ring_nf
  simp [Real.sq_sqrt ENNReal.toReal_nonneg]
  ring

def square : F := ofContinuous (eigenC * eigenC)

lemma square_atom (n : ℕ) (i : Fin 3) : j square (OnePoint.some n, i) = ![1, 0, 1] i := by
  have h := ae_iff_atoms.mp (ofContinuous_ae (eigenC * eigenC)) n i
  change j square (OnePoint.some n, i) = ![-1, 0, 1] i * ![-1, 0, 1] i at h
  rw [h]
  fin_cases i <;> norm_num

lemma square_product : ∀ᵐ x ∂μ, j square x = j eigen x * j eigen x := by
  apply ae_iff_atoms.mpr
  intro n i
  rw [square_atom, eigen_atom]
  fin_cases i <;> norm_num

def midpointTest (n : ℕ) : F := ofContinuous (blockC n ![0, 1, 0])

lemma midpointTest_atom (n m : ℕ) (i : Fin 3) :
    j (midpointTest n) (OnePoint.some m, i) = if m = n then ![0, 1, 0] i else 0 := by
  have h := ae_iff_atoms.mp (ofContinuous_ae (blockC n ![0, 1, 0])) m i
  simpa [midpointTest, blockC, blockSet, Set.indicator, OnePoint.some_eq_iff] using h

lemma square_midpoint_energy (n : ℕ) : energy square (midpointTest n) = -2 * (a n).toReal := by
  rw [energy_eq_gradient, lp.inner_eq_tsum]
  rw [(lp.summable_inner (𝕜 := ℝ) (gradient square) (gradient (midpointTest n))).tsum_prod]
  rw [tsum_eq_single n]
  · norm_num [tsum_fintype, Fin.sum_univ_succ, gradient_apply, square_atom,
      midpointTest_atom, endpoint, Real.inner_apply]
    ring_nf
    simp [Real.sq_sqrt ENNReal.toReal_nonneg]
    ring
  · intro m hm
    simp [tsum_fintype, Fin.sum_univ_succ, gradient_apply, midpointTest_atom,
      endpoint, hm]

lemma inner_midpoint (z : Lp ℝ 2 μ) (n : ℕ) :
    inner ℝ z (j (midpointTest n)) = (a n).toReal ^ 2 * z (OnePoint.some n, 1) := by
  rw [inner_blocks, tsum_eq_single n]
  · simp [Fin.sum_univ_succ, midpointTest_atom, Real.inner_apply, weight, ENNReal.toReal_pow]
  · intro m hm
    simp [midpointTest_atom, hm]

lemma square_generator_impossible :
    ¬ ∃ z : Lp ℝ 2 μ, ∀ g : F, energy square g = inner ℝ z (j g) := by
  rintro ⟨z, hz⟩
  have ha (n : ℕ) : 0 < (a n).toReal := by rw [a_toReal]; positivity
  have hmid (n : ℕ) : z (OnePoint.some n, 1) = -2 / (a n).toReal := by
    have h := hz (midpointTest n)
    rw [square_midpoint_energy, inner_midpoint] at h
    apply (eq_div_iff (ha n).ne').mpr
    apply mul_left_cancel₀ (ha n).ne'
    nlinarith only [h]
  have hs := (L2.integrable_inner (𝕜 := ℝ) z z).summable_of_dirac
  have hi : Function.Injective (fun n : ℕ => ((OnePoint.some n, 1) : X)) := by
    intro n m h
    exact OnePoint.coe_injective (congrArg Prod.fst h)
  have hs' := hs.comp_injective hi
  have hc : Summable (fun _ : ℕ => (4 : ℝ)) := hs'.congr (by
    intro n
    simp only [Function.comp_apply, weight, ↓reduceIte, ENNReal.toReal_pow, Real.inner_apply,
      Real.norm_eq_abs, ← pow_two, abs_sq]
    rw [hmid]
    field_simp [(ha n).ne']
    ring)
  simpa only [summable_const_iff, OfNat.ofNat_ne_zero] using hc


end DirichletCounterexample.Space

end

namespace DirichletCounterexample.Space

lemma regularEmbedding : OMA.S_mo_452217.IsRegularDirichletEmbedding j := by
  refine ⟨j_injective, j_denseRange, energy_nonnegative, ?_, ?_, ?_⟩
  · intro f
    exact ⟨clampF f, clampF_ae f, clampF_energy_le f⟩
  · apply continuousLift_denseRange.mono
    rintro _ ⟨c, rfl⟩
    exact ⟨c, ofContinuous_ae c⟩
  · have heq : {c : C(X, ℝ) | ∃ f : F, ∀ᵐ x ∂μ, j f x = c x} = Set.univ := by
      ext c
      simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true]
      exact ⟨ofContinuous c, ofContinuous_ae c⟩
    rw [heq]
    exact dense_univ

lemma carreProperty : OMA.S_mo_452217.IsCarreDuChamp j carre := by
  refine ⟨carre_symm, ?_⟩
  intro f g h _ _ hb fh gh fg hfh hgh hfg
  exact carre_identity f g h fh gh fg hb hfh hgh hfg

end DirichletCounterexample.Space

open DirichletCounterexample.Space

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_452217.main) := by
  intro H
  obtain ⟨v, hv, _, hp⟩ := H X μ F j regularEmbedding ⟨carre, carreProperty⟩
    eigen eigen ⟨j eigen, eigen_generator⟩ ⟨j eigen, eigen_generator⟩
    eigen_bounded eigen_bounded
  have heq : v = square := by
    apply j_injective
    apply MeasureTheory.Lp.ext
    have hp' : ∀ᵐ x ∂μ, j v x = j eigen x * j eigen x := hp
    filter_upwards [hp', square_product] with x hx hy
    exact hx.trans hy.symm
  subst v
  exact square_generator_impossible hv
