import OMAStatements.S_mo_386622

/-!
# A counterexample to projected local commutativity

Source: https://mathoverflow.net/questions/386622
Credit: @bUbUsHeD

On the square of side 2π take the two directional Laplacians with two spin
components. Each direction has periodic and antiperiodic boundary conditions
in a different orthonormal spin basis. Tensor products of Fourier modes with
compactly supported smooth functions give a common invariant core. Integration
by parts gives the same second derivative on the smooth factor in either spin
basis, so the two generators commute on that core.

At time 2π the two boundary conditions give phases 1 and i. Their spin
operators fail to commute. After time is rescaled by four, each group has
nonnegative integral frequencies. Holomorphic boundary uniqueness propagates
each quotient's local identities in the first time and then in the second.
The sum-of-squares identity would therefore force the two operators at 2π
to commute.
-/

section

open MeasureTheory Set Complex
open scoped lp ENNReal

namespace FourierFiber
noncomputable section

abbrev period : ℝ := 2 * Real.pi
local instance : Fact (0 < period) := ⟨Real.two_pi_pos⟩
abbrev K := Lp ℂ 2 (@AddCircle.haarAddCircle period ⟨Real.two_pi_pos⟩)

private def twist (a : ℝ) (x : AddCircle period) : ℂ :=
  Complex.exp (-I * (a : ℂ) * (((AddCircle.measurableEquivIoc period 0 x : ℝ)) : ℂ))

private theorem twist_measurable (a : ℝ) : Measurable (twist a) := by
  have hm := measurable_subtype_coe.comp (AddCircle.measurableEquivIoc period 0).measurable
  exact Complex.continuous_exp.measurable.comp
    (measurable_const.mul (Complex.continuous_ofReal.measurable.comp hm))

private theorem twist_norm (a : ℝ) (x : AddCircle period) : ‖twist a x‖ = 1 := by
  simp [twist, Complex.norm_exp]

private theorem twist_neg_mul (a : ℝ) (x : AddCircle period) : twist (-a) x * twist a x = 1 := by
  simp only [twist, ← Complex.exp_add, Complex.ofReal_neg]
  ring_nf
  exact Complex.exp_zero

private theorem twist_mem (a : ℝ) (f : K) :
    MemLp (fun x => twist a x * f x) 2 AddCircle.haarAddCircle :=
  (Lp.memLp f).of_le ((twist_measurable a).aestronglyMeasurable.mul (Lp.aestronglyMeasurable f))
    (.of_forall fun x => by simp [twist_norm])

private def mult (a : ℝ) (f : K) : K := (twist_mem a f).toLp _

private theorem mult_ae (a : ℝ) (f : K) :
    (mult a f : AddCircle period → ℂ) =ᵐ[AddCircle.haarAddCircle] fun x => twist a x * f x :=
  (twist_mem a f).coeFn_toLp

private theorem mult_inv (a : ℝ) (f : K) : mult (-a) (mult a f) = f := by
  apply Lp.ext
  filter_upwards [mult_ae (-a) (mult a f), mult_ae a f] with x hx hy
  rw [hx, hy, ← mul_assoc, twist_neg_mul, one_mul]

def gauge (a : ℝ) : K ≃ₗᵢ[ℂ] K where
  toFun := mult a
  invFun := mult (-a)
  left_inv := mult_inv a
  right_inv f := by simpa using mult_inv (-a) f
  map_add' f g := by
    apply Lp.ext
    filter_upwards [mult_ae a (f+g), mult_ae a f, mult_ae a g,
      Lp.coeFn_add f g, Lp.coeFn_add (mult a f) (mult a g)] with x he hf hg hs ht
    rw [he, ht]
    change twist a x * (f + g) x = mult a f x + mult a g x
    rw [hs, hf, hg]
    exact mul_add _ _ _
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [mult_ae a (c•f), mult_ae a f, Lp.coeFn_smul c f,
      Lp.coeFn_smul c (mult a f)] with x he hf hs ht
    change mult a (c • f) x = (c • mult a f) x
    rw [he, ht]
    change twist a x * (c • f) x = c * mult a f x
    rw [hs, hf]
    change _ * (c * _) = c * (_ * _)
    ring
  norm_map' f := by
    change ‖mult a f‖ = ‖f‖
    have hn (a : ℝ) (f : K) : ‖mult a f‖ ≤ ‖f‖ := by
      apply Lp.norm_le_norm_of_ae_le
      filter_upwards [mult_ae a f] with x hx
      simp [hx, twist_norm]
    exact le_antisymm (hn a f) (by simpa only [mult_inv a f] using hn (-a) (mult a f))

def twistedRepr (a : ℝ) : K ≃ₗᵢ[ℂ] ℓ²(ℤ, ℂ) := (gauge a).trans fourierBasis.repr

theorem twistedRepr_coeff (a : ℝ) (f : K) (n : ℤ) :
    twistedRepr a f n = (period : ℂ)⁻¹ * ∫ t in (0 : ℝ)..period,
      Complex.exp (-I * ((n : ℝ) + a) * t) * f (t : AddCircle period) := by
  change fourierBasis.repr (mult a f) n = _
  rw [fourierBasis_repr, fourierCoeff_congr_ae (mult_ae a f),
    fourierCoeff_eq_intervalIntegral _ _ 0, zero_add]
  rw [Complex.real_smul, Complex.ofReal_div, Complex.ofReal_one, one_div]
  congr 1
  apply intervalIntegral.integral_congr_ae_restrict
  rw [uIoc_of_le Real.two_pi_pos.le]
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht
  have hr : ((AddCircle.measurableEquivIoc period 0 (t : AddCircle period) : ℝ)) = t :=
    AddCircle.equivIoc_coe_of_mem (by simpa using ht)
  rw [smul_eq_mul, twist, hr, fourier_coe_apply, ← mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  field_simp [Real.pi_ne_zero]
  ring

end
end FourierFiber

end

section

open Filter Complex Set
open scoped Topology ENNReal lp

namespace DiagonalSchrodinger

variable {ι : Type*} (B : ι → Type*) [∀ i, NormedAddCommGroup (B i)]
  [∀ i, NormedSpace ℂ (B i)]

noncomputable def phase (c t : ℝ) : ℂ := Complex.exp (I * (t * c : ℝ))

@[simp] theorem phase_zero (c : ℝ) : phase c 0 = 1 := by simp [phase]

@[simp] theorem norm_phase (c t : ℝ) : ‖phase c t‖ = 1 := by
  simp [phase, Complex.norm_exp]

theorem phase_add (c t s : ℝ) : phase c (t + s) = phase c t * phase c s := by
  unfold phase
  rw [← Complex.exp_add]
  push_cast
  congr 1
  ring

private noncomputable def rotate (a : ι → ℝ) (t : ℝ) (x : lp B 2) : lp B 2 :=
  ⟨fun i => phase (a i) t • x i,
    (lp.memℓp x).mono' fun i => by simp [norm_smul]⟩

noncomputable def action (a : ι → ℝ) (t : ℝ) : lp B 2 ≃ₗᵢ[ℂ] lp B 2 where
  toFun := rotate B a t
  invFun := rotate B a (-t)
  left_inv x := by ext i; change phase _ _ • (phase _ _ • _) = _; simp [smul_smul, ← phase_add]
  right_inv x := by ext i; change phase _ _ • (phase _ _ • _) = _; simp [smul_smul, ← phase_add]
  map_add' x y := by ext i; exact smul_add _ _ _
  map_smul' c x := by ext i; exact smul_comm _ _ _
  norm_map' x := le_antisymm
    (lp.norm_mono (by norm_num) fun i => by change ‖phase _ _ • _‖ ≤ _; simp [norm_smul])
    (lp.norm_mono (by norm_num) fun i => by change _ ≤ ‖phase _ _ • _‖; simp [norm_smul])

@[simp] theorem action_apply (a : ι → ℝ) (t : ℝ) (x : lp B 2) (i : ι) :
    action B a t x i = phase (a i) t • x i := rfl

@[simp] theorem action_zero (a : ι → ℝ) : action B a 0 = LinearIsometryEquiv.refl ℂ _ := by
  ext x i
  simp

theorem action_add (a : ι → ℝ) (t s : ℝ) (x : lp B 2) :
    action B a (t + s) x = action B a t (action B a s x) := by
  ext i
  simp [phase_add, smul_smul]

omit [∀ i, NormedSpace ℂ (B i)] in
private theorem tendsto_l2_of_bound {α : Type*} {l : Filter α} {f : α → lp B 2} {y : lp B 2}
    (g : lp B 2) (hc : ∀ i, Tendsto (fun t => f t i) l (𝓝 (y i)))
    (hb : ∀ᶠ t in l, ∀ i, ‖f t i - y i‖ ≤ 2 * ‖g i‖) : Tendsto f l (𝓝 y) := by
  have hg : Summable (fun i => ‖g i‖ ^ 2) := by
    simpa using (lp.memℓp g).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
  have h := tendsto_tsum_of_dominated_convergence (g := fun _ : ι => (0 : ℝ))
    (f := fun t i => ‖f t i - y i‖ ^ 2) (hg.mul_left 4)
    (fun i => by simpa using (((hc i).sub (tendsto_const_nhds (x := y i))).norm.pow 2))
    (hb.mono fun t ht i => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      nlinarith [sq_le_sq' (by linarith [norm_nonneg (f t i - y i), norm_nonneg (g i)])
        (ht i)])
  have hn (t : α) : ∑' i, ‖f t i - y i‖ ^ 2 = ‖f t - y‖ ^ 2 := by
    simpa using (lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (f t - y)).symm
  simp only [hn, tsum_zero] at h
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using
    (Real.continuous_sqrt.tendsto 0).comp h

theorem continuous_action (a : ι → ℝ) (x : lp B 2) : Continuous fun t => action B a t x := by
  apply continuous_iff_continuousAt.mpr
  intro t
  apply tendsto_l2_of_bound B x
  · intro i
    change ContinuousAt (fun s => phase (a i) s • x i) t
    unfold phase
    fun_prop
  · filter_upwards with s i
    calc ‖action B a s x i - action B a t x i‖ ≤
        ‖action B a s x i‖ + ‖action B a t x i‖ := norm_sub_le _ _
       _ = 2 * ‖x i‖ := by simp [norm_smul, two_mul]

theorem phase_period (n : ℤ) : phase ((n : ℝ)^2) (2 * Real.pi) = 1 := by
  unfold phase
  convert Complex.exp_int_mul_two_pi_mul_I (n ^ 2) using 2
  push_cast
  ring

theorem phase_half_period (n : ℤ) : phase (((n : ℝ) + 1/2)^2) (2 * Real.pi) = I := by
  unfold phase
  calc _ = Complex.exp (((n ^ 2 + n : ℤ) : ℂ) * (2 * Real.pi * I) + Real.pi / 2 * I) := by
            congr 1
            push_cast
            ring
       _ = I := by rw [Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I,
          Complex.exp_pi_div_two_mul_I, one_mul]

theorem phase_hasDerivAt (c t : ℝ) :
    HasDerivAt (phase c) (phase c t * (I * (c : ℂ))) t := by
  change HasDerivAt (fun s => phase c s) _ t
  have h := ((Complex.hasDerivAt_exp _).comp (t : ℂ)
    ((hasDerivAt_id' (t : ℂ)).mul_const (I * (c : ℂ)))).comp_ofReal
  simpa [phase, mul_comm, mul_left_comm, mul_assoc] using h

section Derivative

variable [∀ i, NormedSpace ℝ (B i)] [∀ i, IsScalarTower ℝ ℂ (B i)]

theorem hasDerivAt_action_iff (a : ι → ℝ) (x y : lp B 2) :
    HasDerivAt (fun t => action B a t x) y 0 ↔
      ∀ i, y i = (I * (a i : ℂ)) • x i := by
  have hc (i : ι) : HasDerivAt (fun t => phase (a i) t • x i)
      ((I * (a i : ℂ)) • x i) 0 := by
    simpa using (phase_hasDerivAt (a i) 0).smul_const (x i)
  constructor
  · intro h i
    exact ((lp.evalCLM ℝ B 2 i).hasFDerivAt.comp_hasDerivAt 0 h).unique (hc i)
  intro hy
  rw [hasDerivAt_iff_tendsto_slope_zero]
  apply tendsto_l2_of_bound B y
  · intro i
    rw [hy i]
    exact (hc i).tendsto_slope_zero
  · filter_upwards [self_mem_nhdsWithin] with t ht i
    have ht' : t ≠ 0 := ht
    change ‖t⁻¹ • (phase _ (0 + t) • x i - phase _ 0 • x i) - y i‖ ≤ _
    rw [zero_add, phase_zero, ← sub_smul]
    apply (norm_sub_le _ _).trans
    rw [two_mul, add_le_add_iff_right, norm_smul, norm_smul, hy i, norm_smul]
    simp only [norm_inv, Complex.norm_mul, Complex.norm_I, one_mul, Complex.norm_real]
    have hp : ‖phase (a i) t - 1‖ ≤ ‖t‖ * ‖a i‖ := by
      simpa only [phase, norm_mul] using
        (Real.norm_exp_I_mul_ofReal_sub_one_le (x := t * a i))
    calc ‖t‖⁻¹ * (‖phase (a i) t - 1‖ * ‖x i‖) ≤
            ‖t‖⁻¹ * ((‖t‖ * ‖a i‖) * ‖x i‖) := by gcongr
         _ = ‖a i‖ * ‖x i‖ := by field_simp [norm_ne_zero_iff.mpr ht']

end Derivative

end DiagonalSchrodinger

end

section

open Set MeasureTheory Filter
open scoped Distributions ContDiff Topology ENNReal Manifold

noncomputable section

namespace UnitaryPackets

abbrev interval (a b : ℝ) : TopologicalSpace.Opens ℝ := ⟨Ioo a b, isOpen_Ioo⟩
abbrev Packet (a b : ℝ) := 𝓓(interval a b, ℂ)

variable {a b : ℝ}

/-- Taking derivatives preserves smooth compact support in the open interval. -/
def derivative (f : Packet a b) : Packet a b :=
  ⟨deriv f, (contDiff_infty_iff_deriv.mp f.contDiff).2,
    f.hasCompactSupport.deriv, tsupport_deriv_subset.trans f.tsupport_subset⟩

@[simp] theorem derivative_apply (f : Packet a b) (x : ℝ) : derivative f x = deriv f x := rfl

def negSecond (f : Packet a b) : Packet a b := -derivative (derivative f)

theorem packet_endpoints (f : Packet a b) : f a = 0 ∧ f b = 0 := by
  constructor
  · by_contra h
    exact (lt_irrefl a) (f.tsupport_subset (subset_tsupport _ h)).1
  · by_contra h
    exact (lt_irrefl b) (f.tsupport_subset (subset_tsupport _ h)).2

/-- Exponential transform without a normalization constant. The sign of the
frequency may be chosen to match either Fourier coefficient convention. -/
def coefficient (z : ℂ) (f : Packet a b) : ℂ :=
  ∫ t in a..b, Complex.exp (z * t) * f t

theorem coefficient_derivative (z : ℂ) (f : Packet a b) :
    coefficient z (derivative f) = -z * coefficient z f := by
  let e (t : ℝ) : ℂ := Complex.exp (z * t)
  have he (t : ℝ) : HasDerivAt e (z * e t) t := by
    simpa [e, mul_comm] using (((hasDerivAt_id t).ofReal_comp).const_mul z).cexp
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (a := a) (b := b) (fun t _ ↦ he t)
    (fun t _ ↦ (f.contDiff.differentiable (by simp)).differentiableAt.hasDerivAt)
    (((continuous_const.mul (show Continuous e from by dsimp [e]; fun_prop))).intervalIntegrable _ _)
    ((derivative f).continuous.intervalIntegrable _ _)
  have heq : (fun t ↦ z * e t * f t) = fun t ↦ z * (e t * f t) := by
    ext t
    ring
  rw [(packet_endpoints f).1, (packet_endpoints f).2, heq, intervalIntegral.integral_const_mul] at h
  simpa [coefficient, e] using h

theorem coefficient_negSecond (k : ℝ) (f : Packet a b) :
    coefficient (Complex.I * k) (negSecond f) = (k : ℂ) ^ 2 * coefficient (Complex.I * k) f := by
  have h : coefficient (Complex.I * k) (negSecond f) =
      -coefficient (Complex.I * k) (derivative (derivative f)) := by
    simp [coefficient, negSecond, ← intervalIntegral.integral_neg]
  rw [h, coefficient_derivative, coefficient_derivative]
  linear_combination -(k : ℂ) ^ 2 * coefficient (Complex.I * k) f * Complex.I_sq

theorem coefficient_smul (z c : ℂ) (f : Packet a b) :
    coefficient z (c • f) = c * coefficient z f := by
  unfold coefficient
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t _
  change _ * (c * f t) = c * (_ * f t)
  ring

abbrev period : ℝ := 2 * Real.pi
local instance : Fact (0 < period) := ⟨Real.two_pi_pos⟩
abbrev CirclePacket := Packet 0 period
abbrev K := Lp ℂ 2 (@AddCircle.haarAddCircle period ⟨Real.two_pi_pos⟩)
abbrev intervalMeasure : Measure ℝ := volume.restrict (Ioc 0 (0 + period))

theorem memLp_lift (f : CirclePacket) :
    MemLp (AddCircle.liftIoc period 0 f) 2 AddCircle.haarAddCircle := by
  apply MemLp.haarAddCircle
  apply MemLp.memLp_liftIoc
  exact f.continuous.memLp_of_hasCompactSupport f.hasCompactSupport

def packetOnCircle (f : CirclePacket) : K := (memLp_lift f).toLp _

theorem packetOnCircle_coe (f : CirclePacket) :
    (fun t : ℝ ↦ packetOnCircle f (t : AddCircle period)) =ᵐ[intervalMeasure] f := by
  have h : (packetOnCircle f : AddCircle period → ℂ) =ᵐ[volume] AddCircle.liftIoc period 0 f := by
    rw [AddCircle.volume_eq_smul_haarAddCircle]
    exact Measure.ae_smul_measure (memLp_lift f).coeFn_toLp _
  filter_upwards [(AddCircle.measurePreserving_mk period 0).quasiMeasurePreserving.ae h,
    ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht ht'
  exact ht.trans (AddCircle.liftIoc_coe_apply ht')

def packetLinear : CirclePacket →ₗ[ℂ] K where
  toFun := packetOnCircle
  map_add' f g := by
    apply Lp.ext
    filter_upwards [(memLp_lift (f+g)).coeFn_toLp, (memLp_lift f).coeFn_toLp,
      (memLp_lift g).coeFn_toLp, Lp.coeFn_add (packetOnCircle f) (packetOnCircle g)]
      with x h h' h'' hs
    exact h.trans ((congrArg₂ (·+·) h'.symm h''.symm).trans hs.symm)
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [(memLp_lift (c•f)).coeFn_toLp, (memLp_lift f).coeFn_toLp,
      Lp.coeFn_smul c (packetOnCircle f)] with x h h' hs
    exact h.trans ((congrArg (c • ·) h'.symm).trans hs.symm)

theorem packetOnCircle_denseRange : DenseRange packetOnCircle := by
  change Dense (LinearMap.range packetLinear : Set K)
  rw [Submodule.dense_iff_topologicalClosure_eq_top,
    Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
  intro y hy
  let F (t : ℝ) : ℂ := y (t : AddCircle period)
  have hmem : MemLp F 2 intervalMeasure :=
    (Lp.memLp y).of_haarAddCircle.comp_measurePreserving (AddCircle.measurePreserving_mk period 0)
  have hloc : LocallyIntegrableOn F (Ioo 0 period) intervalMeasure :=
    (hmem.integrable (by norm_num)).locallyIntegrable.locallyIntegrableOn _
  have hz : ∀ᵐ t ∂intervalMeasure, t ∈ Ioo 0 period → F t = 0 := by
    apply isOpen_Ioo.ae_eq_zero_of_integral_contMDiff_smul_eq_zero 𝓘(ℝ,ℝ) hloc
    intro g hg hc hs
    have hts : tsupport (fun t ↦ (g t : ℂ)) = tsupport g := by
      simp [tsupport, Function.support]
    let f : CirclePacket := ⟨fun t ↦ (g t : ℂ), Complex.ofRealCLM.contDiff.comp hg.contDiff,
      (by change IsCompact _; rw [hts]; exact hc), (by rw [hts]; exact hs)⟩
    have hi := (Submodule.mem_orthogonal _ _).mp hy (packetOnCircle f) ⟨f, rfl⟩
    rw [MeasureTheory.L2.inner_def, AddCircle.integral_haarAddCircle,
      ← AddCircle.integral_preimage period 0] at hi
    have hzero := (smul_eq_zero.mp hi).resolve_left (inv_ne_zero (ne_of_gt Real.two_pi_pos))
    rw [← hzero]
    apply integral_congr_ae
    filter_upwards [packetOnCircle_coe f] with t ht
    rw [ht]
    change g t • F t = inner ℂ (g t : ℂ) (F t)
    simp [Complex.real_smul, mul_comm]
  have hinside : ∀ᵐ t ∂intervalMeasure, t ∈ Ioo 0 period := by
    rw [intervalMeasure, zero_add, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact ae_restrict_mem measurableSet_Ioo
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  rw [MeasureTheory.L2.inner_def, AddCircle.integral_haarAddCircle,
    ← AddCircle.integral_preimage period 0]
  have he : ∫ t, inner ℂ (F t) (F t) ∂intervalMeasure = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [hz, hinside] with t ht ht'
    simp [ht ht']
  rw [show (∫ t in Ioc 0 (0+period), inner ℂ (y (t : AddCircle period)) (y t)) = 0 from he,
    smul_zero]

/-- The infinitesimal Schrödinger flow acts on any packet by `i(-d²/dx²)`,
independently of the boundary twist in the Fourier representation. -/
def schrodingerStep (f : CirclePacket) : CirclePacket := Complex.I • negSecond f

/-- The normalized shifted Fourier transform of the generator of a packet.
The coefficient functional can be taken from either periodic or twisted basis. -/
theorem shifted_generator_coeff (s : ℝ) (L : K → ℤ → ℂ)
    (hL : ∀ (f : CirclePacket) (n : ℤ),
      L (packetOnCircle f) n =
        (period : ℂ)⁻¹ * coefficient (-Complex.I * ((n : ℝ) + s)) f)
    (f : CirclePacket) (n : ℤ) :
    L (packetOnCircle (schrodingerStep f)) n =
      (Complex.I * ((((n : ℝ) + s) ^ 2 : ℝ) : ℂ)) • L (packetOnCircle f) n := by
  have h := coefficient_negSecond (-((n : ℝ) + s)) f
  push_cast at h ⊢
  rw [hL, hL, schrodingerStep, coefficient_smul]
  push_cast
  simp only [mul_neg, neg_mul, neg_sq] at h ⊢
  rw [h]
  simp only [smul_eq_mul]
  ring

/-- The zeroth Fourier mode supplies a nonzero pure tensor in the physical
two-coordinate Hilbert space. -/
theorem completed_tensor_nontrivial : Nontrivial (UniformSpace.Completion (TensorProduct ℂ K K)) := by
  let e : K := fourierLp 2 (0 : ℤ)
  have he : e ≠ 0 := (orthonormal_fourier (T := period)).ne_zero 0
  apply nontrivial_of_ne ((TensorProduct.tmul ℂ e e : TensorProduct ℂ K K) : UniformSpace.Completion _) 0
  intro h
  have hn := congrArg norm h
  simp [he] at hn

end UnitaryPackets

end

end

section

/-!
# Twisted Schrödinger groups on the physical circle
-/

open Set MeasureTheory Complex
open scoped lp ENNReal

namespace CircleDynamics
noncomputable section

open FourierFiber (K twistedRepr)
open UnitaryPackets (CirclePacket packetOnCircle schrodingerStep)

def frequency (a : ℝ) (n : ℤ) := ((n : ℝ) + a) ^ 2

def flow (a t : ℝ) : K ≃ₗᵢ[ℂ] K :=
  ((twistedRepr a).trans (DiagonalSchrodinger.action (fun _ : ℤ ↦ ℂ) (frequency a) t)).trans
    (twistedRepr a).symm

@[simp] theorem repr_flow (a t : ℝ) (x : K) :
    twistedRepr a (flow a t x) =
      DiagonalSchrodinger.action (fun _ : ℤ ↦ ℂ) (frequency a) t (twistedRepr a x) := by
  simp [flow]

@[simp] theorem flow_zero (a : ℝ) : flow a 0 = LinearIsometryEquiv.refl ℂ K := by
  ext1 x
  apply (twistedRepr a).injective
  simp

theorem flow_add (a t s : ℝ) (x : K) : flow a (t+s) x = flow a t (flow a s x) := by
  apply (twistedRepr a).injective
  simp [DiagonalSchrodinger.action_add]

theorem continuous_flow (a : ℝ) (x : K) : Continuous fun t ↦ flow a t x :=
  (twistedRepr a).symm.continuous.comp
    (DiagonalSchrodinger.continuous_action (fun _ : ℤ ↦ ℂ) (frequency a) (twistedRepr a x))

theorem flow_deriv_of_coeff (a : ℝ) (x y : K)
    (h : ∀ n : ℤ, twistedRepr a y n =
      (I * (frequency a n : ℂ)) • twistedRepr a x n) :
    HasDerivAt (fun t ↦ flow a t x) y 0 := by
  have hd := (DiagonalSchrodinger.hasDerivAt_action_iff (fun _ : ℤ ↦ ℂ) (frequency a)
    (twistedRepr a x) (twistedRepr a y)).mpr h
  let L := (twistedRepr a).symm.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ
  have hd' := L.hasFDerivAt.comp_hasDerivAt 0 hd
  simpa [L, Function.comp_def, flow] using hd'

theorem repr_packet_coeff (a : ℝ) (f : CirclePacket) (n : ℤ) :
    twistedRepr a (packetOnCircle f) n = (UnitaryPackets.period : ℂ)⁻¹ *
      UnitaryPackets.coefficient (-I * ((n : ℝ) + a)) f := by
  rw [FourierFiber.twistedRepr_coeff]
  congr 1
  apply intervalIntegral.integral_congr_ae_restrict
  rw [uIoc_of_le Real.two_pi_pos.le]
  have hf := UnitaryPackets.packetOnCircle_coe f
  simp only [UnitaryPackets.intervalMeasure, zero_add] at hf
  filter_upwards [hf] with t ht
  rw [ht]

theorem flow_packet_deriv (a : ℝ) (f : CirclePacket) :
    HasDerivAt (fun t ↦ flow a t (packetOnCircle f)) (packetOnCircle (schrodingerStep f)) 0 := by
  apply flow_deriv_of_coeff
  exact UnitaryPackets.shifted_generator_coeff a
    (fun x n ↦ twistedRepr a x n) (repr_packet_coeff a) f

def basis (a : ℝ) : HilbertBasis ℤ ℂ K := .ofRepr (twistedRepr a)
def mode (a : ℝ) (n : ℤ) : K := basis a n

theorem mode_span_dense (a : ℝ) : Dense (Submodule.span ℂ (range (mode a)) : Set K) :=
  Submodule.dense_iff_topologicalClosure_eq_top.mpr (basis a).dense_span

@[simp] theorem repr_mode (a : ℝ) (n : ℤ) :
    twistedRepr a (mode a n) = lp.single 2 n (1 : ℂ) := (basis a).repr_self n

theorem flow_mode (a t : ℝ) (n : ℤ) : flow a t (mode a n) =
    DiagonalSchrodinger.phase (frequency a n) t • mode a n := by
  apply (twistedRepr a).injective
  rw [repr_flow, map_smul, repr_mode]
  ext m
  by_cases hm : m = n
  · subst m; simp
  · simp [Pi.single_eq_of_ne hm]

theorem flow_mode_deriv (a : ℝ) (n : ℤ) :
    HasDerivAt (fun t ↦ flow a t (mode a n)) ((I * (frequency a n : ℂ)) • mode a n) 0 := by
  simp only [flow_mode]
  simpa using (DiagonalSchrodinger.phase_hasDerivAt (frequency a n) 0).smul_const (mode a n)

theorem flow_period (x : K) : flow 0 UnitaryPackets.period x = x := by
  apply (twistedRepr 0).injective
  rw [repr_flow]
  ext n
  simp [frequency, DiagonalSchrodinger.phase_period, UnitaryPackets.period]

theorem flow_half_period (x : K) : flow (1/2) UnitaryPackets.period x = I • x := by
  apply (twistedRepr (1/2)).injective
  rw [repr_flow, map_smul]
  ext n
  change DiagonalSchrodinger.phase (((n : ℝ) + 1/2)^2) (2 * Real.pi) •
    (twistedRepr (1/2) x n) = I • (twistedRepr (1/2) x n)
  rw [DiagonalSchrodinger.phase_half_period]

end
end CircleDynamics

end

section

/-!
# A core criterion for a strongly continuous unitary group
-/

open Set MeasureTheory Filter
open scoped Topology

namespace OMA.S_mo_386622

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

section Generator

variable {U : ℝ → H ≃ₗᵢ[ℂ] H}

omit [CompleteSpace H] in
theorem orbit_hasDerivAt_all
    (hmul : ∀ t s : ℝ, ∀ x : H, U (t + s) x = U t (U s x)) {x y : H}
    (hxy : HasDerivAt (fun t : ℝ ↦ U t x) y 0) (t : ℝ) :
    HasDerivAt (fun r : ℝ ↦ U r x) (U t y) t := by
  let L : H →L[ℝ] H := (U t).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ
  have h : HasDerivAt (fun r ↦ U t (U r x)) (U t y) (t - t) := by
    simpa [L, Function.comp_def] using L.hasFDerivAt.comp_hasDerivAt 0 hxy
  convert h.comp_sub_const t t using 1
  ext r
  rw [← hmul, add_comm, sub_add_cancel]

theorem orbit_hasDerivAt_iff_integral
    (hzero : U 0 = LinearIsometryEquiv.refl ℂ H)
    (hmul : ∀ t s : ℝ, ∀ x : H, U (t + s) x = U t (U s x))
    (hcont : ∀ x : H, Continuous fun t ↦ U t x) {x y : H} :
    HasDerivAt (fun t : ℝ ↦ U t x) y 0 ↔
      ∀ t : ℝ, U t x - x = ∫ s in 0..t, U s y := by
  constructor
  · intro h t
    simpa [hzero] using (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun r _ ↦ orbit_hasDerivAt_all hmul h r) ((hcont y).intervalIntegrable 0 t)).symm
  · intro h
    have h' : HasDerivAt (fun t : ℝ ↦ ∫ s in 0..t, U s y) (U 0 y) 0 :=
      intervalIntegral.integral_hasDerivAt_right ((hcont y).intervalIntegrable _ _)
        (hcont y).aestronglyMeasurable.stronglyMeasurableAtFilter (hcont y).continuousAt
    have heq : (fun t : ℝ ↦ (∫ s in 0..t, U s y) + x) = fun t ↦ U t x := by
      ext t
      rw [← h, sub_add_cancel]
    simpa only [heq, hzero, LinearIsometryEquiv.coe_refl, id_eq] using h'.add_const x

omit [CompleteSpace H] in
private theorem continuous_integrated_orbit (hcont : ∀ x : H, Continuous fun t ↦ U t x) (t : ℝ) :
    Continuous (fun x : H ↦ ∫ s in 0..t, U s x) := by
  apply LipschitzWith.continuous (K := ‖t‖₊)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_eq_norm, dist_eq_norm, ← intervalIntegral.integral_sub
    ((hcont x).intervalIntegrable _ _) ((hcont y).intervalIntegrable _ _)]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t)
    (f := fun s ↦ U s x - U s y) (C := ‖x - y‖) (fun s _ ↦ by
      simpa only [dist_eq_norm] using ((U s).isometry.dist_eq x y).le)
  simpa [Real.norm_eq_abs, mul_comm] using h

theorem isClosed_orbit_generator_graph
    (hzero : U 0 = LinearIsometryEquiv.refl ℂ H)
    (hmul : ∀ t s : ℝ, ∀ x : H, U (t + s) x = U t (U s x))
    (hcont : ∀ x : H, Continuous fun t ↦ U t x) :
    IsClosed {p : H × H | HasDerivAt (fun t : ℝ ↦ U t p.1) p.2 0} := by
  have heq : {p : H × H | HasDerivAt (fun t : ℝ ↦ U t p.1) p.2 0} =
      ⋂ t : ℝ, {p : H × H | U t p.1 - p.1 = ∫ s in 0..t, U s p.2} := by
    ext p
    simpa only [Set.mem_ofPred_eq, Set.mem_iInter] using
      (orbit_hasDerivAt_iff_integral hzero hmul hcont (x := p.1) (y := p.2))
  rw [heq]
  exact isClosed_iInter fun t ↦ isClosed_eq (((U t).continuous.comp continuous_fst).sub
    continuous_fst) ((continuous_integrated_orbit hcont t).comp continuous_snd)

omit [CompleteSpace H] in
theorem orbit_generator_norm_sub_sq (hzero : U 0 = LinearIsometryEquiv.refl ℂ H)
    {x y : H} (h : HasDerivAt (fun t : ℝ ↦ U t x) y 0) : ‖x - y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  let := InnerProductSpace.rclikeToReal ℂ H
  rw [norm_sub_sq_real]
  have hd := h.norm_sq
  have hc : HasDerivAt (fun _ : ℝ ↦ ‖x‖ ^ 2) 0 0 := hasDerivAt_const _ _
  simp only [LinearIsometryEquiv.norm_map, hzero, LinearIsometryEquiv.coe_refl, id_eq] at hd
  have he := hd.unique hc
  linarith

omit [CompleteSpace H] in
theorem orbit_generator_re_inner_eq_zero (hzero : U 0 = LinearIsometryEquiv.refl ℂ H)
    {x y : H} (h : HasDerivAt (fun t : ℝ ↦ U t x) y 0) : (inner ℂ x y).re = 0 := by
  have he := orbit_generator_norm_sub_sq hzero h
  rw [norm_sub_sq (𝕜 := ℂ)] at he
  change RCLike.re (inner ℂ x y) = 0
  linarith

theorem isCoreGroup_of_dense_sub_generator (D : Submodule ℂ H) (a : D →ₗ[ℂ] D)
    (hzero : U 0 = LinearIsometryEquiv.refl ℂ H)
    (hmul : ∀ t s : ℝ, ∀ x : H, U (t + s) x = U t (U s x))
    (hcont : ∀ x : H, Continuous fun t ↦ U t x)
    (ha : ∀ x : D, HasDerivAt (fun t : ℝ ↦ U t (x : H)) (a x : H) 0)
    (hd : Dense (Set.range fun x : D ↦ (x : H) - (a x : H))) : IsCoreGroup D a U := by
  refine ⟨hzero, hmul, hcont, Set.Subset.antisymm ?_ ?_⟩
  · apply closure_minimal _ (isClosed_orbit_generator_graph hzero hmul hcont)
    rintro _ ⟨x, rfl⟩
    exact ha x
  · rintro ⟨x, y⟩ hxy
    change HasDerivAt (fun t : ℝ ↦ U t x) y 0 at hxy
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨_, ⟨v, rfl⟩, hv⟩ := Metric.mem_closure_iff.1 (hd (x - y)) ε hε
    refine ⟨_, ⟨v, rfl⟩, ?_⟩
    have hdiff : HasDerivAt (fun t : ℝ ↦ U t (x - (v : H))) (y - (a v : H)) 0 := by
      simpa only [map_sub, Pi.sub_def] using hxy.sub (ha v)
    have hsq := orbit_generator_norm_sub_sq hzero hdiff
    have heq : x - (v : H) - (y - (a v : H)) = x - y - ((v : H) - (a v : H)) := by abel
    rw [heq] at hsq
    rw [dist_eq_norm] at hv
    rw [Prod.dist_eq, max_lt_iff]
    change dist x (v : H) < ε ∧ dist y (a v : H) < ε
    rw [dist_eq_norm, dist_eq_norm]
    constructor <;> nlinarith [sq_nonneg ‖x - (v : H)‖, sq_nonneg ‖y - (a v : H)‖,
      norm_nonneg (x - y - ((v : H) - (a v : H)))]

omit [CompleteSpace H] in
/-- A dense span of eigenvectors in the chosen domain suffices for the
range condition, when the eigenvalues of the skew generator are imaginary. -/
theorem dense_sub_generator_of_dense_eigenvectors (D : Submodule ℂ H) (a : D →ₗ[ℂ] D)
    (S : Set D) (hs : Dense (Submodule.span ℂ (D.subtype '' S) : Set H))
    (heig : ∀ v ∈ S, ∃ r : ℝ, a v = (Complex.I * (r : ℂ)) • v) :
    Dense (Set.range fun x : D ↦ (x : H) - (a x : H)) := by
  let F : D →ₗ[ℂ] H := D.subtype.comp (LinearMap.id - a)
  change Dense (F.range : Set H)
  apply hs.mono
  change Submodule.span ℂ (D.subtype '' S) ≤ F.range
  apply Submodule.span_le.2
  rintro _ ⟨v, hv, rfl⟩
  obtain ⟨r, hr⟩ := heig v hv
  have hn : (1 - Complex.I * (r : ℂ)) ≠ 0 := by
    intro h
    have h' := congrArg Complex.re h
    simp [Complex.mul_re] at h'
  have hF : F v = (1 - Complex.I * (r : ℂ)) • (v : H) := by
    change (v : H) - (a v : H) = _
    rw [hr, sub_smul, one_smul]
    rfl
  refine ⟨(1 - Complex.I * (r : ℂ))⁻¹ • v, ?_⟩
  rw [map_smul, hF, smul_smul, inv_mul_cancel₀ hn, one_smul]
  rfl

end Generator
end OMA.S_mo_386622

end

section

/-!
# Density of coordinate eigenvectors in two spin bases
-/

open Set

namespace SpinPackets

variable {T : Type*} [NormedAddCommGroup T] [InnerProductSpace ℂ T]

abbrev Space (T : Type*) := PiLp 2 (fun _ : Fin 2 ↦ T)

def singleCLM (i : Fin 2) : T →L[ℂ] Space T where
  toFun := PiLp.single (β := fun _ : Fin 2 ↦ T) 2 i
  map_add' _ _ := PiLp.single_add (β := fun _ : Fin 2 ↦ T) _ _
  map_smul' c x := by
    ext j
    by_cases h : j = i <;> simp [h]
  cont := (show Isometry (PiLp.single (β := fun _ : Fin 2 ↦ T) 2 i) from
    Isometry.of_dist_eq (PiLp.dist_single_same 2 (fun _ : Fin 2 ↦ T) i)).continuous

@[simp] theorem singleCLM_apply (i : Fin 2) (x : T) : singleCLM i x = PiLp.single 2 i x := rfl

/-- Vectors supported in one spin component, with a different allowable set
of component amplitudes in each coordinate. -/
def singles (S : Fin 2 → Set T) : Set (Space T) :=
  ⋃ i, (singleCLM i) '' S i

theorem dense_span_singles (S : Fin 2 → Set T)
    (hS : ∀ i, Dense (Submodule.span ℂ (S i) : Set T)) :
    Dense (Submodule.span ℂ (singles S) : Set (Space T)) := by
  let C := (Submodule.span ℂ (singles S)).topologicalClosure
  have hclosed : IsClosed (C : Set (Space T)) := Submodule.isClosed_topologicalClosure _
  have hall (i : Fin 2) (z : T) : singleCLM i z ∈ C := by
    have hsub : Submodule.span ℂ (S i) ≤ C.comap (singleCLM i).toLinearMap := by
      apply Submodule.span_le.mpr
      intro x hx
      apply Submodule.le_topologicalClosure
      apply Submodule.subset_span
      exact mem_iUnion.mpr ⟨i, ⟨x, hx, rfl⟩⟩
    exact (hclosed.preimage (singleCLM i).continuous).closure_subset_iff.mpr hsub (hS i z)
  intro x
  have he : x = singleCLM 0 (x 0) + singleCLM 1 (x 1) := by
    ext i
    fin_cases i <;> simp
  rw [he]
  exact C.add_mem (hall 0 _) (hall 1 _)

theorem dense_span_rotated_singles (Q : Space T ≃ₗᵢ[ℂ] Space T) (S : Fin 2 → Set T)
    (hS : ∀ i, Dense (Submodule.span ℂ (S i) : Set T)) :
    Dense (Submodule.span ℂ (Q '' singles S) : Set (Space T)) := by
  apply (Q.surjective.denseRange.dense_image Q.continuous (dense_span_singles S hS)).mono
  rintro _ ⟨x, hx, rfl⟩
  exact Submodule.apply_mem_span_image_of_mem_span Q.toLinearEquiv.toLinearMap hx

theorem dense_domain (Q : Space T ≃ₗᵢ[ℂ] Space T) (S : Fin 2 → Set T)
    (hS : ∀ i, Dense (Submodule.span ℂ (S i) : Set T)) (D : Submodule ℂ (Space T))
    (hdom : ∀ i x, x ∈ S i → Q (singleCLM i x) ∈ D) : Dense (D : Set (Space T)) := by
  apply (dense_span_rotated_singles Q S hS).mono
  apply Submodule.span_le.mpr
  rintro _ ⟨v, hv, rfl⟩
  obtain ⟨i, x, hx, rfl⟩ := mem_iUnion.mp hv
  exact hdom i x hx

/-- A domain containing total imaginary eigenvector families in the two
coordinates of any fixed spin basis satisfies the generator range criterion. -/
theorem dense_sub_generator (Q : Space T ≃ₗᵢ[ℂ] Space T) (S : Fin 2 → Set T)
    (hS : ∀ i, Dense (Submodule.span ℂ (S i) : Set T))
    (D : Submodule ℂ (Space T)) (A : D →ₗ[ℂ] D)
    (hdom : ∀ i x, x ∈ S i → Q (singleCLM i x) ∈ D)
    (heig : ∀ i x (hx : x ∈ S i), ∃ r : ℝ,
      (A ⟨Q (singleCLM i x), hdom i x hx⟩ : Space T) =
        (Complex.I * (r : ℂ)) • Q (singleCLM i x)) :
    Dense (range fun x : D ↦ (x : Space T) - (A x : Space T)) := by
  let V := Q '' singles S
  let E : Set D := D.subtype ⁻¹' V
  have hd : V ⊆ D := by
    rintro _ ⟨v, hv, rfl⟩
    obtain ⟨i, x, hx, rfl⟩ := mem_iUnion.mp hv
    exact hdom i x hx
  have he : D.subtype '' E = V := by
    ext v
    exact ⟨fun ⟨x, hx, heq⟩ ↦ heq ▸ hx, fun hv ↦ ⟨⟨v, hd hv⟩, hv, rfl⟩⟩
  apply OMA.S_mo_386622.dense_sub_generator_of_dense_eigenvectors D A E
  · rw [he]
    exact dense_span_rotated_singles Q S hS
  · rintro ⟨v, hv⟩ ⟨w, hw, rfl⟩
    obtain ⟨i, x, hx, rfl⟩ := mem_iUnion.mp hw
    obtain ⟨r, hr⟩ := heig i x hx
    exact ⟨r, Subtype.ext hr⟩

/-- Verifying ambient orbit derivatives on a total eigenvector family makes
the whole prescribed invariant domain a graph core for the group. -/
theorem isCoreGroup_of_spin_eigen_orbits [CompleteSpace T]
    (Q : Space T ≃ₗᵢ[ℂ] Space T) (S : Fin 2 → Set T)
    (hS : ∀ i, Dense (Submodule.span ℂ (S i) : Set T))
    (D : Submodule ℂ (Space T)) (A : D →ₗ[ℂ] D)
    (U : ℝ → Space T ≃ₗᵢ[ℂ] Space T) (h0 : U 0 = LinearIsometryEquiv.refl ℂ _)
    (hmul : ∀ t s : ℝ, ∀ x, U (t+s) x = U t (U s x))
    (hcont : ∀ x, Continuous fun t ↦ U t x)
    (hA : ∀ x : D, HasDerivAt (fun t ↦ U t (x : Space T)) (A x : Space T) 0)
    (hdom : ∀ i x, x ∈ S i → Q (singleCLM i x) ∈ D)
    (heig : ∀ i x, x ∈ S i → ∃ r : ℝ, HasDerivAt (fun t ↦ U t (Q (singleCLM i x)))
      ((Complex.I * (r : ℂ)) • Q (singleCLM i x)) 0) :
    OMA.S_mo_386622.IsCoreGroup D A U := by
  apply OMA.S_mo_386622.isCoreGroup_of_dense_sub_generator D A h0 hmul hcont hA
  apply dense_sub_generator Q S hS D A hdom
  intro i x hx
  obtain ⟨r, hr⟩ := heig i x hx
  exact ⟨r, (hA ⟨_, hdom i x hx⟩).unique hr⟩

end SpinPackets

end

section

/-!
# An invariant core from a spanning family of differentiable vectors
-/

open Set

namespace UnitaryFrame

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {ι : Type*}

/-- Orbit differentiation on a span. The derivative is taken in the ambient
Hilbert norm, regardless of whether the span is closed. -/
theorem span_action (W : ℝ → H ≃ₗᵢ[ℂ] H) (g : ι → H) (step : ι → ι)
    (hstep : ∀ i, HasDerivAt (fun t ↦ W t (g i)) (g (step i)) 0) :
    let D := Submodule.span ℂ (range g)
    ∃ a : D →ₗ[ℂ] D, ∀ x : D, HasDerivAt (fun t ↦ W t (x : H)) (a x : H) 0 := by
  let D := Submodule.span ℂ (range g)
  have stable (x : H) (hx : x ∈ D) :
      ∃ y ∈ D, HasDerivAt (fun t ↦ W t x) y 0 := by
    induction hx using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨i, rfl⟩ := hz
      exact ⟨_, Submodule.subset_span (mem_range_self (step i)), hstep i⟩
    | zero => exact ⟨0, D.zero_mem, by simpa using hasDerivAt_const (0 : ℝ) (0 : H)⟩
    | add z₁ z₂ _ _ ih₁ ih₂ =>
      obtain ⟨y₁, h₁, d₁⟩ := ih₁
      obtain ⟨y₂, h₂, d₂⟩ := ih₂
      exact ⟨_, D.add_mem h₁ h₂, by simpa only [map_add] using d₁.fun_add d₂⟩
    | smul c z _ ih =>
      obtain ⟨y, hy, dy⟩ := ih
      exact ⟨_, D.smul_mem c hy, by simpa only [map_smul, Pi.smul_def] using dy.const_smul c⟩
  choose v hv dv using stable
  let a : D →ₗ[ℂ] D :=
    { toFun := fun x ↦ ⟨v x x.property, hv x x.property⟩
      map_add' := by
        intro x y
        apply Subtype.ext
        change v ((x : H) + y) _ = v x x.property + v y y.property
        apply (dv (x + y) _).unique
        simpa only [map_add] using ((dv x x.property).fun_add (dv y y.property))
      map_smul' := by
        intro c x
        apply Subtype.ext
        change v (c • (x : H)) _ = c • v x x.property
        apply (dv (c • x) _).unique
        simpa only [map_smul, Pi.smul_def] using (dv x x.property).const_smul c }
  exact ⟨a, fun x ↦ dv x x.property⟩

/-- Two actions commuting on the labels commute on their entire span. -/
theorem span_commutation (U V : ℝ → H ≃ₗᵢ[ℂ] H) (g : ι → H) (l r : ι → ι)
    (dl : ∀ i, HasDerivAt (fun t ↦ U t (g i)) (g (l i)) 0)
    (dr : ∀ i, HasDerivAt (fun t ↦ V t (g i)) (g (r i)) 0)
    (hc : ∀ i, g (l (r i)) = g (r (l i))) :
    let D := Submodule.span ℂ (range g)
    ∃ a b : D →ₗ[ℂ] D,
      (∀ x : D, HasDerivAt (fun t ↦ U t (x : H)) (a x : H) 0) ∧
      (∀ x : D, HasDerivAt (fun t ↦ V t (x : H)) (b x : H) 0) ∧
      (∀ x : D, a (b x) = b (a x)) := by
  let D := Submodule.span ℂ (range g)
  let e (i : ι) : D := ⟨g i, Submodule.subset_span (mem_range_self i)⟩
  obtain ⟨a, ha⟩ := span_action U g l dl
  obtain ⟨b, hb⟩ := span_action V g r dr
  have ea (i : ι) : a (e i) = e (l i) := Subtype.ext ((ha (e i)).unique (dl i))
  have eb (i : ι) : b (e i) = e (r i) := Subtype.ext ((hb (e i)).unique (dr i))
  have ht : Submodule.span ℂ (range e) = ⊤ := (Submodule.span_range_subtype_eq_top_iff
    D (fun i ↦ (e i).property)).mpr rfl
  have hab : a.comp b = b.comp a := by
    apply LinearMap.ext_on (s := range e) ht
    rintro z ⟨i, rfl⟩
    simp only [LinearMap.comp_apply, eb, ea]
    exact Subtype.ext (hc i)
  exact ⟨a, b, ha, hb, fun x ↦ DFunLike.congr_fun hab x⟩

end UnitaryFrame

end

section

/-!
# Tensor packets and unitary actions on a completed Hilbert tensor product
-/

open TensorProduct Set UniformSpace
open scoped TensorProduct InnerProductSpace

namespace UnitaryPackets

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]

abbrev Tensor (K : Type*) [NormedAddCommGroup K] [InnerProductSpace ℂ K] :=
  Completion (K ⊗[ℂ] K)

noncomputable def packet (x y : K) : Tensor K :=
  ((x ⊗ₜ[ℂ] y : K ⊗[ℂ] K) : Completion _)

noncomputable def tensorUnitary (A B : K ≃ₗᵢ[ℂ] K) : Tensor K ≃ₗᵢ[ℂ] Tensor K := by
  let e := TensorProduct.congrIsometry A B
  let L := e.toLinearIsometry.toContinuousLinearMap.completion
  let R := e.symm.toLinearIsometry.toContinuousLinearMap.completion
  refine LinearIsometryEquiv.ofSurjective
    ({ L.toLinearMap with norm_map' := ?_ } : Tensor K →ₗᵢ[ℂ] Tensor K) ?_
  · intro x
    induction x using Completion.induction_on with
    | hp => exact isClosed_eq L.continuous.norm continuous_norm
    | ih z => simp [L]
  · intro x
    refine ⟨R x, ?_⟩
    change L (R x) = x
    induction x using Completion.induction_on with
    | hp => exact isClosed_eq (L.continuous.comp R.continuous) continuous_id
    | ih z => simp [L, R]

theorem tensorUnitary_packet (A B : K ≃ₗᵢ[ℂ] K) (x y : K) :
    tensorUnitary A B (packet x y) = packet (A x) (B y) := by
  change ((TensorProduct.congrIsometry A B).toLinearIsometry.toContinuousLinearMap.completion
    ((x ⊗ₜ[ℂ] y : K ⊗[ℂ] K) : Completion _)) = _
  rw [ContinuousLinearMap.completion_apply_coe]
  rfl

theorem packet_span_dense :
    Dense ((Submodule.span ℂ (range (fun p : K × K ↦ packet p.1 p.2))) : Set (Tensor K)) := by
  let S := Submodule.span ℂ (range (fun p : K × K ↦ packet p.1 p.2))
  apply Completion.denseRange_coe.mono
  rintro _ ⟨z, rfl⟩
  induction z using TensorProduct.induction_on with
  | zero => rw [Completion.coe_zero]; exact S.zero_mem
  | tmul x y => exact Submodule.subset_span ⟨(x,y), rfl⟩
  | add z w hz hw => rw [Completion.coe_add]; exact S.add_mem hz hw

/-- Pure tensors of two total families form a total family in the completion.
The second family may be given by a dense subspace of test functions. -/
theorem packet_span_dense_of_dense {s t : Set K}
    (hs : Dense (Submodule.span ℂ s : Set K)) (ht : Dense (Submodule.span ℂ t : Set K)) :
    Dense (Submodule.span ℂ (image2 packet s t) : Set (Tensor K)) := by
  let S := (Submodule.span ℂ (image2 packet s t)).topologicalClosure
  have hclosed : IsClosed (S : Set (Tensor K)) := Submodule.isClosed_topologicalClosure _
  have hxy (x : K) (hx : x ∈ s) (y : K) : packet x y ∈ S := by
    let L : K →L[ℂ] Tensor K := Completion.toComplL.comp (TensorProduct.mkL ℂ K K x)
    have hsub : Submodule.span ℂ t ≤ S.comap L.toLinearMap := by
      apply Submodule.span_le.mpr
      intro v hv
      exact (Submodule.le_topologicalClosure _) (Submodule.subset_span ⟨x, hx, v, hv, rfl⟩)
    exact (hclosed.preimage L.continuous).closure_subset_iff.mpr hsub (ht y)
  have htotal (x y : K) : packet x y ∈ S := by
    let L : K →L[ℂ] Tensor K := Completion.toComplL.comp ((TensorProduct.mkL ℂ K K).flip y)
    have hsub : Submodule.span ℂ s ≤ S.comap L.toLinearMap := by
      apply Submodule.span_le.mpr
      exact fun v hv ↦ hxy v hv y
    exact (hclosed.preimage L.continuous).closure_subset_iff.mpr hsub (hs x)
  have hsub : Submodule.span ℂ (range (fun p : K × K ↦ packet p.1 p.2)) ≤ S := by
    apply Submodule.span_le.mpr
    rintro z ⟨⟨x,y⟩, rfl⟩
    exact htotal x y
  exact fun z ↦ (hclosed.closure_subset_iff.mpr hsub) (packet_span_dense z)

theorem packet_smul_left (c : ℂ) (v w : K) :
    packet (c • v) w = c • packet v w := by
  simp only [packet, ← TensorProduct.smul_tmul', Completion.coe_smul]

theorem packet_smul_right (c : ℂ) (v w : K) :
    packet v (c • w) = c • packet v w := by
  simp only [packet, TensorProduct.tmul_smul, Completion.coe_smul]

theorem packet_deriv_left {f : ℝ → K} {v : K} (h : HasDerivAt f v 0) (w : K) :
    HasDerivAt (fun t ↦ packet (f t) w) (packet v w) 0 :=
  ((Completion.toComplL.comp ((TensorProduct.mkL ℂ K K).flip w)).restrictScalars ℝ
    |>.hasFDerivAt).comp_hasDerivAt 0 h

theorem packet_deriv_right {f : ℝ → K} {w : K} (h : HasDerivAt f w 0) (v : K) :
    HasDerivAt (fun t ↦ packet v (f t)) (packet v w) 0 :=
  ((Completion.toComplL.comp (TensorProduct.mkL ℂ K K v)).restrictScalars ℝ
    |>.hasFDerivAt).comp_hasDerivAt 0 h

theorem tensorUnitary_ext {A B : Tensor K ≃ₗᵢ[ℂ] Tensor K}
    (h : ∀ x y, A (packet x y) = B (packet x y)) : A = B := by
  have he : A.toLinearIsometry.toContinuousLinearMap = B.toLinearIsometry.toContinuousLinearMap :=
    ContinuousLinearMap.ext_on packet_span_dense (by rintro _ ⟨⟨x,y⟩, rfl⟩; exact h x y)
  exact DFunLike.ext _ _ (fun x ↦ congrArg (fun L : Tensor K →L[ℂ] Tensor K ↦ L x) he)

theorem tensorUnitary_refl : tensorUnitary (.refl ℂ K) (.refl ℂ K) = .refl ℂ (Tensor K) :=
  tensorUnitary_ext (fun x y ↦ tensorUnitary_packet _ _ x y)

theorem tensorUnitary_trans (A B C D : K ≃ₗᵢ[ℂ] K) :
    (tensorUnitary A B).trans (tensorUnitary C D) =
      tensorUnitary (A.trans C) (B.trans D) := by
  apply tensorUnitary_ext
  intro x y
  simp only [LinearIsometryEquiv.trans_apply, tensorUnitary_packet]

theorem tensorUnitary_add (A B : ℝ → K ≃ₗᵢ[ℂ] K)
    (ha : ∀ t s x, A (t+s) x = A t (A s x)) (hb : ∀ t s x, B (t+s) x = B t (B s x))
    (t s : ℝ) (x : Tensor K) :
    tensorUnitary (A (t+s)) (B (t+s)) x =
      tensorUnitary (A t) (B t) (tensorUnitary (A s) (B s) x) := by
  have ha' : A (t+s) = (A s).trans (A t) := DFunLike.ext _ _ (ha t s)
  have hb' : B (t+s) = (B s).trans (B t) := DFunLike.ext _ _ (hb t s)
  rw [ha', hb', ← tensorUnitary_trans]
  rfl

theorem tensorUnitary_phase (A B : K ≃ₗᵢ[ℂ] K) (a b : ℂ)
    (ha : ∀ x, A x = a • x) (hb : ∀ x, B x = b • x) (x : Tensor K) :
    tensorUnitary A B x = (a*b) • x := by
  let F := (tensorUnitary A B).toLinearIsometry.toContinuousLinearMap
  let G := (a*b) • (ContinuousLinearMap.id ℂ (Tensor K))
  have he : F = G := by
    apply ContinuousLinearMap.ext_on packet_span_dense
    rintro _ ⟨⟨v,w⟩, rfl⟩
    change tensorUnitary A B (packet v w) = (a*b) • packet v w
    rw [tensorUnitary_packet, ha, hb, packet_smul_left, packet_smul_right, smul_smul]
  exact congrArg (fun L : Tensor K →L[ℂ] Tensor K ↦ L x) he

end UnitaryPackets

end

section

/-!
# Two spin bases and their special-time phase operators
-/

open WithLp
open scoped InnerProductSpace

namespace UnitarySpin

variable {T : Type*} [NormedAddCommGroup T] [InnerProductSpace ℂ T]

abbrev Spin (T : Type*) := PiLp 2 (fun _ : Fin 2 ↦ T)

/-- A real orthogonal change of spin basis with rational entries. -/
noncomputable def mixL : Spin T →ₗ[ℂ] Spin T where
  toFun x := toLp 2 ![(3/5 : ℂ) • x 0 + (4/5 : ℂ) • x 1,
                      (4/5 : ℂ) • x 0 - (3/5 : ℂ) • x 1]
  map_add' x y := by
    ext i
    fin_cases i <;> simp [smul_add] <;> abel
  map_smul' c x := by
    ext i
    fin_cases i <;> simp [smul_add, smul_sub, smul_smul, mul_comm c]

theorem mixL_inner (x y : Spin T) : ⟪mixL x, mixL y⟫_ℂ = ⟪x, y⟫_ℂ := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, mixL, inner_add_left, inner_add_right,
    inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right]
  simp only [map_ofNat]
  ring

theorem mixL_twice (x : Spin T) : mixL (mixL x) = x := by
  ext i
  fin_cases i <;> simp [mixL, smul_add, smul_sub, smul_smul] <;> module

noncomputable def mix : Spin T ≃ₗᵢ[ℂ] Spin T :=
  LinearIsometryEquiv.ofSurjective (mixL.isometryOfInner mixL_inner)
    (fun x ↦ ⟨mixL x, mixL_twice x⟩)

theorem mix_symm : (mix : Spin T ≃ₗᵢ[ℂ] Spin T).symm = mix := by
  apply DFunLike.ext
  intro x
  apply mix.injective
  rw [LinearIsometryEquiv.apply_symm_apply]
  exact (mixL_twice x).symm

noncomputable def diagonal (E : Fin 2 → T ≃ₗᵢ[ℂ] T) : Spin T ≃ₗᵢ[ℂ] Spin T :=
  LinearIsometryEquiv.piLpCongrRight 2 E

noncomputable def rotated (E : Fin 2 → T ≃ₗᵢ[ℂ] T) : Spin T ≃ₗᵢ[ℂ] Spin T :=
  (mix.trans (diagonal E)).trans mix.symm

theorem diagonal_apply (E : Fin 2 → T ≃ₗᵢ[ℂ] T) (x : Spin T) (i : Fin 2) :
    diagonal E x i = E i (x i) := rfl

noncomputable def pure (c : Spin ℂ) (v : T) : Spin T := toLp 2 (fun i ↦ c i • v)

theorem mix_pure (c : Spin ℂ) (v : T) : mix (pure c v) = pure (mix c) v := by
  change mixL (pure c v) = pure (mixL c) v
  ext i
  fin_cases i <;> simp [mixL, pure, add_smul, sub_smul, smul_smul]

theorem pure_single (i : Fin 2) (v : T) :
    pure (PiLp.single 2 i 1) v = PiLp.single 2 i v := by
  ext j
  by_cases h : j = i <;> simp [pure, h]

theorem diagonal_single (E : Fin 2 → T ≃ₗᵢ[ℂ] T) (i : Fin 2) (x : T) :
    diagonal E (PiLp.single 2 i x) = PiLp.single 2 i (E i x) := by
  ext j
  by_cases h : j = i <;> simp [diagonal_apply, h]

theorem spin_deriv {f : ℝ → Spin T} {v : Spin T}
    (h : ∀ i, HasDerivAt (fun t ↦ f t i) (v i) 0) : HasDerivAt f v 0 := by
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ T)).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt
    0 (hasDerivAt_pi.mpr h)

theorem diagonal_pure_deriv (E : ℝ → Fin 2 → T ≃ₗᵢ[ℂ] T) (c : Spin ℂ) {x y : T}
    (h : ∀ i, HasDerivAt (fun t ↦ E t i x) y 0) :
    HasDerivAt (fun t ↦ diagonal (E t) (pure c x)) (pure c y) 0 := by
  apply spin_deriv
  intro i
  simpa only [diagonal_apply, pure, ofLp_toLp, map_smul, Pi.smul_def] using
    (h i).const_smul (c i)

theorem rotated_pure_deriv (E : ℝ → Fin 2 → T ≃ₗᵢ[ℂ] T) (c : Spin ℂ) {x y : T}
    (h : ∀ i, HasDerivAt (fun t ↦ E t i x) y 0) :
    HasDerivAt (fun t ↦ rotated (E t) (pure c x)) (pure c y) 0 := by
  have d := diagonal_pure_deriv E (mix c) h
  have d' := (mix.symm.toLinearIsometry.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 d
  change HasDerivAt (fun t ↦ mix.symm (diagonal (E t) (mix (pure c x)))) (pure c y) 0
  rw [mix_pure]
  change HasDerivAt (fun t ↦ mix.symm (diagonal (E t) (pure (mix c) x)))
    (mix.symm (pure (mix c) y)) 0 at d'
  rwa [← mix_pure c y, LinearIsometryEquiv.symm_apply_apply] at d'

theorem diagonal_single_deriv (E : ℝ → Fin 2 → T ≃ₗᵢ[ℂ] T) (i : Fin 2) {x y : T}
    (h : HasDerivAt (fun t ↦ E t i x) y 0) :
    HasDerivAt (fun t ↦ diagonal (E t) (PiLp.single 2 i x)) (PiLp.single 2 i y) 0 := by
  simp only [diagonal_single]
  apply spin_deriv
  intro j
  by_cases hji : j = i
  · subst j
    simpa using h
  · simpa [hji] using (hasDerivAt_const (0 : ℝ) (0 : T))

theorem rotated_single_deriv (E : ℝ → Fin 2 → T ≃ₗᵢ[ℂ] T) (i : Fin 2) {x y : T}
    (h : HasDerivAt (fun t ↦ E t i x) y 0) :
    HasDerivAt (fun t ↦ rotated (E t) (mix.symm (PiLp.single 2 i x)))
      (mix.symm (PiLp.single 2 i y)) 0 := by
  have d := diagonal_single_deriv E i h
  simp only [rotated, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.apply_symm_apply]
  exact (mix.symm.toLinearIsometry.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 d

theorem diagonal_rotated_single_deriv (E : ℝ → Fin 2 → T ≃ₗᵢ[ℂ] T) (i : Fin 2) {x y : T}
    (h : ∀ j, HasDerivAt (fun t ↦ E t j x) y 0) :
    HasDerivAt (fun t ↦ diagonal (E t) (mix.symm (PiLp.single 2 i x)))
      (mix.symm (PiLp.single 2 i y)) 0 := by
  rw [mix_symm, ← pure_single i x, ← pure_single i y, mix_pure, mix_pure]
  exact diagonal_pure_deriv E (mix (PiLp.single 2 i 1)) h

theorem rotated_plain_single_deriv (E : ℝ → Fin 2 → T ≃ₗᵢ[ℂ] T) (i : Fin 2) {x y : T}
    (h : ∀ j, HasDerivAt (fun t ↦ E t j x) y 0) :
    HasDerivAt (fun t ↦ rotated (E t) (PiLp.single 2 i x)) (PiLp.single 2 i y) 0 := by
  simpa only [pure_single] using rotated_pure_deriv E (PiLp.single 2 i 1) h

/-- The two period operators fail to commute as soon as the fiber is nonzero.
The periodic branch has phase one, and the antiperiodic branch has phase i. -/
theorem phases_do_not_commute [Nontrivial T] (E F : Fin 2 → T ≃ₗᵢ[ℂ] T)
    (e₀ : ∀ x, E 0 x = x) (e₁ : ∀ x, E 1 x = Complex.I • x)
    (f₀ : ∀ x, F 0 x = x) (f₁ : ∀ x, F 1 x = Complex.I • x) :
    ∃ x : Spin T, diagonal E (rotated F x) ≠ rotated F (diagonal E x) := by
  obtain ⟨v, hv⟩ := exists_ne (0 : T)
  let x : Spin T := toLp 2 ![v, 0]
  have he : diagonal E x = x := by
    ext i
    fin_cases i <;> simp [diagonal_apply, x, e₀, e₁]
  refine ⟨x, ?_⟩
  intro h
  rw [he] at h
  have h₁ := congrArg (fun z : Spin T ↦ z 1) h
  change E 1 ((rotated F x) 1) = (rotated F x) 1 at h₁
  rw [e₁] at h₁
  have hv₁ : (rotated F x) 1 = ((12/25 : ℂ) * (1 - Complex.I)) • v := by
    simp only [rotated, LinearIsometryEquiv.trans_apply, mix_symm]
    change (mixL (diagonal F (mixL x))) 1 = _
    simp [mixL, diagonal_apply, x, f₀, f₁, smul_smul]
    module
  rw [hv₁, smul_smul] at h₁
  have hz : (Complex.I * (12/25 * (1 - Complex.I)) - (12/25 * (1 - Complex.I))) • v = 0 := by
    rw [sub_smul, h₁, sub_self]
  rcases smul_eq_zero.mp hz with hzero | hzero
  · have := congrArg Complex.im hzero
    norm_num [Complex.mul_im, Complex.mul_re] at this
  · exact hv hzero

end UnitarySpin

end

section

/-!
# A common invariant core on the square

The two spin coordinates use periodic and antiperiodic boundary conditions.
One group acts in the first spatial coordinate. The other acts in the second
coordinate after a fixed orthogonal change of spin basis.
-/

open Set

namespace SquareDynamics
noncomputable section

open UnitaryPackets (K Tensor packet tensorUnitary CirclePacket packetOnCircle schrodingerStep)
open UnitarySpin (Spin mix diagonal rotated)
open CircleDynamics (flow mode frequency)
open SpinPackets (singleCLM)

abbrev T := Tensor K
abbrev H := Spin T
def shift (i : Fin 2) : ℝ := ![0, 1/2] i
def E (t : ℝ) (i : Fin 2) := tensorUnitary (flow (shift i) t) (.refl ℂ K)
def F (t : ℝ) (i : Fin 2) := tensorUnitary (.refl ℂ K) (flow (shift i) t)
def U (t : ℝ) := diagonal (E t)
def V (t : ℝ) := rotated (F t)

theorem U_zero : U 0 = .refl ℂ H := by
  apply DFunLike.ext
  intro x
  ext i
  simp [U, E, UnitarySpin.diagonal_apply, UnitaryPackets.tensorUnitary_refl]

theorem V_zero : V 0 = .refl ℂ H := by
  have h : diagonal (F 0) = .refl ℂ H := by
    apply DFunLike.ext
    intro x
    ext i
    simp [F, UnitarySpin.diagonal_apply, UnitaryPackets.tensorUnitary_refl]
  apply DFunLike.ext
  intro x
  simp [V, rotated, h]

theorem U_add (t s : ℝ) (x : H) : U (t+s) x = U t (U s x) := by
  ext i
  exact UnitaryPackets.tensorUnitary_add (flow (shift i)) (fun _ ↦ .refl ℂ K)
    (CircleDynamics.flow_add _) (fun _ _ _ ↦ rfl) t s (x i)

theorem V_add (t s : ℝ) (x : H) : V (t+s) x = V t (V s x) := by
  simp only [V, rotated, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.apply_symm_apply]
  apply congrArg mix.symm
  ext i
  exact UnitaryPackets.tensorUnitary_add (fun _ ↦ .refl ℂ K) (flow (shift i))
    (fun _ _ _ ↦ rfl) (CircleDynamics.flow_add _) t s (mix x i)

def leftPacket (i : Fin 2) (n : ℤ) (f : CirclePacket) : H :=
  singleCLM i (packet (mode (shift i) n) (packetOnCircle f))
def rightPacket (i : Fin 2) (n : ℤ) (f : CirclePacket) : H :=
  mix.symm (singleCLM i (packet (packetOnCircle f) (mode (shift i) n)))
def rate (i : Fin 2) (n : ℤ) : ℂ := Complex.I * (frequency (shift i) n : ℂ)

theorem U_left (i : Fin 2) (n : ℤ) (f : CirclePacket) :
    HasDerivAt (fun t ↦ U t (leftPacket i n f)) (rate i n • leftPacket i n f) 0 := by
  have h := UnitaryPackets.packet_deriv_left (CircleDynamics.flow_mode_deriv (shift i) n)
    (packetOnCircle f)
  have d := UnitarySpin.diagonal_single_deriv E i (x := packet (mode (shift i) n) (packetOnCircle f)) (y := packet
      (rate i n • mode (shift i) n) (packetOnCircle f)) (by
    simp only [E, UnitaryPackets.tensorUnitary_packet]
    exact h)
  change HasDerivAt (fun t ↦ U t (leftPacket i n f))
    (singleCLM i (packet (rate i n • mode (shift i) n) (packetOnCircle f))) 0 at d
  simpa only [UnitaryPackets.packet_smul_left, map_smul, leftPacket] using d

theorem V_left (i : Fin 2) (n : ℤ) (f : CirclePacket) :
    HasDerivAt (fun t ↦ V t (leftPacket i n f)) (leftPacket i n (schrodingerStep f)) 0 := by
  apply UnitarySpin.rotated_plain_single_deriv
  intro j
  simp only [F, UnitaryPackets.tensorUnitary_packet]
  exact UnitaryPackets.packet_deriv_right (CircleDynamics.flow_packet_deriv (shift j) f) (mode (shift i) n)

theorem U_right (i : Fin 2) (n : ℤ) (f : CirclePacket) :
    HasDerivAt (fun t ↦ U t (rightPacket i n f)) (rightPacket i n (schrodingerStep f)) 0 := by
  apply UnitarySpin.diagonal_rotated_single_deriv
  intro j
  simp only [E, UnitaryPackets.tensorUnitary_packet]
  exact UnitaryPackets.packet_deriv_left (CircleDynamics.flow_packet_deriv (shift j) f) (mode (shift i) n)

theorem V_right (i : Fin 2) (n : ℤ) (f : CirclePacket) :
    HasDerivAt (fun t ↦ V t (rightPacket i n f)) (rate i n • rightPacket i n f) 0 := by
  have h := UnitaryPackets.packet_deriv_right (CircleDynamics.flow_mode_deriv (shift i) n)
    (packetOnCircle f)
  have d := UnitarySpin.rotated_single_deriv F i (x := packet (packetOnCircle f) (mode (shift i) n)) (y := packet
      (packetOnCircle f) (rate i n • mode (shift i) n)) (by
    simp only [F, UnitaryPackets.tensorUnitary_packet]
    exact h)
  change HasDerivAt (fun t ↦ V t (rightPacket i n f))
    (mix.symm (singleCLM i (packet (packetOnCircle f) (rate i n • mode (shift i) n)))) 0 at d
  simpa only [UnitaryPackets.packet_smul_right, map_smul, rightPacket] using d

abbrev Labels := Fin 2 × ℤ × CirclePacket × ℂ
def generator : Labels ⊕ Labels → H
  | .inl (i,n,f,c) => c • leftPacket i n f
  | .inr (i,n,f,c) => c • rightPacket i n f
def uStep : Labels ⊕ Labels → Labels ⊕ Labels
  | .inl (i,n,f,c) => .inl (i,n,f,c * rate i n)
  | .inr (i,n,f,c) => .inr (i,n,schrodingerStep f,c)
def vStep : Labels ⊕ Labels → Labels ⊕ Labels
  | .inl (i,n,f,c) => .inl (i,n,schrodingerStep f,c)
  | .inr (i,n,f,c) => .inr (i,n,f,c * rate i n)

def domain := Submodule.span ℂ (range generator)

theorem domain_actions :
    ∃ a b : domain →ₗ[ℂ] domain,
      (∀ x : domain, HasDerivAt (fun t ↦ U t (x : H)) (a x : H) 0) ∧
      (∀ x : domain, HasDerivAt (fun t ↦ V t (x : H)) (b x : H) 0) ∧
      (∀ x : domain, a (b x) = b (a x)) := by
  apply UnitaryFrame.span_commutation U V generator uStep vStep
  · rintro (⟨i,n,f,c⟩ | ⟨i,n,f,c⟩)
    · simpa only [generator, uStep, smul_smul, map_smul, Pi.smul_def] using (U_left i n f).const_smul c
    · simpa only [generator, uStep, map_smul, Pi.smul_def] using (U_right i n f).const_smul c
  · rintro (⟨i,n,f,c⟩ | ⟨i,n,f,c⟩)
    · simpa only [generator, vStep, map_smul, Pi.smul_def] using (V_left i n f).const_smul c
    · simpa only [generator, vStep, smul_smul, map_smul, Pi.smul_def] using (V_right i n f).const_smul c
  · rintro (⟨i,n,f,c⟩ | ⟨i,n,f,c⟩) <;> rfl

def leftSet (i : Fin 2) : Set T :=
  image2 packet (range (mode (shift i))) (range packetOnCircle)
def rightSet (i : Fin 2) : Set T :=
  image2 packet (range packetOnCircle) (range (mode (shift i)))

theorem packetTotal : Dense (Submodule.span ℂ (range packetOnCircle) : Set K) :=
  UnitaryPackets.packetOnCircle_denseRange.mono Submodule.subset_span
theorem leftTotal (i : Fin 2) : Dense (Submodule.span ℂ (leftSet i) : Set T) :=
  UnitaryPackets.packet_span_dense_of_dense (CircleDynamics.mode_span_dense _) packetTotal
theorem rightTotal (i : Fin 2) : Dense (Submodule.span ℂ (rightSet i) : Set T) :=
  UnitaryPackets.packet_span_dense_of_dense packetTotal (CircleDynamics.mode_span_dense _)

theorem left_mem (i : Fin 2) (x : T) (hx : x ∈ leftSet i) : singleCLM i x ∈ domain := by
  obtain ⟨_, ⟨n,rfl⟩, _, ⟨f,rfl⟩, rfl⟩ := hx
  apply Submodule.subset_span
  exact ⟨.inl (i,n,f,1), by simp [generator, leftPacket]⟩

theorem right_mem (i : Fin 2) (x : T) (hx : x ∈ rightSet i) :
    mix.symm (singleCLM i x) ∈ domain := by
  obtain ⟨_, ⟨f,rfl⟩, _, ⟨n,rfl⟩, rfl⟩ := hx
  apply Submodule.subset_span
  exact ⟨.inr (i,n,f,1), by simp [generator, rightPacket]⟩

theorem domain_dense : Dense (domain : Set H) :=
  SpinPackets.dense_domain (.refl ℂ H) leftSet leftTotal domain left_mem

theorem U_core (a : domain →ₗ[ℂ] domain)
    (ha : ∀ x : domain, HasDerivAt (fun t ↦ U t (x : H)) (a x : H) 0)
    (hc : ∀ x : H, Continuous fun t ↦ U t x) : OMA.S_mo_386622.IsCoreGroup domain a U := by
  apply SpinPackets.isCoreGroup_of_spin_eigen_orbits (.refl ℂ H) leftSet leftTotal
    domain a U U_zero U_add hc ha left_mem
  rintro i x ⟨_, ⟨n,rfl⟩, _, ⟨f,rfl⟩, rfl⟩
  exact ⟨frequency (shift i) n, U_left i n f⟩

theorem V_core (a : domain →ₗ[ℂ] domain)
    (ha : ∀ x : domain, HasDerivAt (fun t ↦ V t (x : H)) (a x : H) 0)
    (hc : ∀ x : H, Continuous fun t ↦ V t x) : OMA.S_mo_386622.IsCoreGroup domain a V := by
  apply SpinPackets.isCoreGroup_of_spin_eigen_orbits mix.symm rightSet rightTotal
    domain a V V_zero V_add hc ha right_mem
  rintro i x ⟨_, ⟨f,rfl⟩, _, ⟨n,rfl⟩, rfl⟩
  exact ⟨frequency (shift i) n, V_right i n f⟩

/-- At time 2π the two choices of spin basis give different orders
of applying the phase operators. -/
theorem period_noncommuting :
    ∃ x : H, U UnitaryPackets.period (V UnitaryPackets.period x) ≠
      V UnitaryPackets.period (U UnitaryPackets.period x) := by
  let _ : Nontrivial T := UnitaryPackets.completed_tensor_nontrivial
  let p := UnitaryPackets.period
  apply UnitarySpin.phases_do_not_commute (E p) (F p)
  · intro x
    simpa [E, shift, p] using UnitaryPackets.tensorUnitary_phase (flow 0 p) (.refl ℂ K) 1 1
      (by simpa [p] using CircleDynamics.flow_period) (by simp) x
  · intro x
    simpa [E, shift, p] using UnitaryPackets.tensorUnitary_phase (flow (1/2) p) (.refl ℂ K) Complex.I 1
      CircleDynamics.flow_half_period (by simp) x
  · intro x
    simpa [F, shift, p] using UnitaryPackets.tensorUnitary_phase (.refl ℂ K) (flow 0 p) 1 1
      (by simp) (by simpa [p] using CircleDynamics.flow_period) x
  · intro x
    simpa [F, shift, p] using UnitaryPackets.tensorUnitary_phase (.refl ℂ K) (flow (1/2) p) 1 Complex.I
      (by simp) CircleDynamics.flow_half_period x

end
end SquareDynamics

end

section

open Set Filter Metric Complex
open scoped Topology

namespace OrbitBoundary

private theorem product_regular {ι : Type*} (T : Finset ι) (g : ι → ℂ → ℂ)
    {U : Set ℂ} (hg : ∀ i ∈ T, DiffContOnCl ℂ (g i) U) :
    DiffContOnCl ℂ (fun z ↦ ∏ i ∈ T, g i z) U := by
  classical
  induction T using Finset.induction_on with
  | empty => simpa using (diffContOnCl_const (s := U) (𝕜 := ℂ) (c := (1 : ℂ)))
  | @insert i T hi ih =>
    have ha := hg i (Finset.mem_insert_self i T)
    have hb := ih (fun j hj ↦ hg j (Finset.mem_insert_of_mem hj))
    simp only [Finset.prod_insert hi]
    exact ⟨ha.1.mul hb.1, ha.2.mul hb.2⟩

private theorem product_zero_factor {ι : Type*} (T : Finset ι) (g : ι → ℂ → ℂ)
    (hg : ∀ i ∈ T, DiffContOnCl ℂ (g i) (ball 0 1))
    (hprod : ∀ z ∈ ball (0 : ℂ) 1, (∏ i ∈ T, g i z) = 0) :
    ∃ i ∈ T, ∀ z ∈ ball (0 : ℂ) 1, g i z = 0 := by
  classical
  induction T using Finset.induction_on with
  | empty => simpa using hprod 0 (mem_ball_self one_pos)
  | @insert i T hi ih =>
    have hT := fun j (hj : j ∈ T) ↦ hg j (Finset.mem_insert_of_mem hj)
    have h₁ := (hg i (Finset.mem_insert_self i T)).1.analyticOnNhd isOpen_ball
    have h₂ := (product_regular T g hT).1.analyticOnNhd isOpen_ball
    have h := h₁.eq_zero_or_eq_zero_of_mul_eq_zero h₂
      (by simpa only [Finset.prod_insert hi] using hprod)
      (convex_ball (0 : ℂ) 1).isPreconnected
    rcases h with ha | hb
    · exact ⟨i, Finset.mem_insert_self i T, ha⟩
    · obtain ⟨j, hj, hj'⟩ := ih hT hb
      exact ⟨j, Finset.mem_insert_of_mem hj, hj'⟩

/-- A disk-algebra function whose boundary values vanish on an arc about 1
vanishes throughout the closed unit disk. -/
theorem disk_zero_of_arc {f : ℂ → ℂ} (hc : ContinuousOn f (closedBall 0 1))
    (hd : DifferentiableOn ℂ f (ball 0 1))
    (harc : ∀ᶠ t : ℝ in 𝓝 0, f (exp ((t : ℂ) * I)) = 0) :
    EqOn f 0 (closedBall (0 : ℂ) 1) := by
  classical
  have harg : Tendsto arg (𝓝 (1 : ℂ)) (𝓝 0) := by
    simpa [ContinuousAt] using continuousAt_arg one_mem_slitPlane
  have hlocal : ∀ᶠ z : ℂ in 𝓝 1, ‖z‖ = 1 → f z = 0 := by
    filter_upwards [harg.eventually harc] with z hz hz'
    have he := norm_mul_exp_arg_mul_I z
    simp only [hz', ofReal_one, one_mul] at he
    simpa only [he] using hz
  let g (c z : ℂ) := f (c⁻¹ * z)
  let V (c : ℂ) := {z : ℂ | ‖z‖ = 1 → g c z = 0}
  have hV (c : ℂ) (hc' : c ∈ sphere (0 : ℂ) 1) : V c ∈ 𝓝 c := by
    have hcn : ‖c‖ = 1 := mem_sphere_zero_iff_norm.mp hc'
    have hne : c ≠ 0 := by intro h; simp [h] at hcn
    have htc : Tendsto (fun z : ℂ ↦ c⁻¹ * z) (𝓝 c) (𝓝 1) := by
      simpa only [inv_mul_cancel₀ hne, id_eq] using
        (tendsto_const_nhds (x := c⁻¹)).mul (tendsto_id (x := 𝓝 c))
    filter_upwards [htc.eventually hlocal] with z hz
    exact fun hn ↦ hz (by simp [hcn, hn])
  obtain ⟨T, hTs, hcover⟩ := (isCompact_sphere (0 : ℂ) 1).elim_nhds_subcover V hV
  have hg (c : ℂ) (hc' : c ∈ T) : DiffContOnCl ℂ (g c) (ball 0 1) := by
    have hcn := mem_sphere_zero_iff_norm.mp (hTs c hc')
    apply (DiffContOnCl.mk_ball hd hc).comp (differentiable_id.const_mul c⁻¹).diffContOnCl
    intro z hz
    simpa [mem_ball_zero_iff, norm_mul, hcn] using hz
  have hzero : EqOn (fun z ↦ ∏ c ∈ T, g c z) 0 (ball (0 : ℂ) 1) := by
    apply Complex.eqOn_of_eqOn_frontier (isBounded_ball (x := (0 : ℂ)) (r := 1))
      (product_regular T g hg) diffContOnCl_const
    rw [frontier_ball (0 : ℂ) one_ne_zero]
    intro z hz
    obtain ⟨c, hc', hz'⟩ := mem_iUnion₂.mp (hcover hz)
    exact Finset.prod_eq_zero_iff.mpr ⟨c, hc', hz' (mem_sphere_zero_iff_norm.mp hz)⟩
  obtain ⟨c, hc', hfactor⟩ := product_zero_factor T g hg (fun z hz ↦ hzero hz)
  have hcn := mem_sphere_zero_iff_norm.mp (hTs c hc')
  have hne : c ≠ 0 := by intro h; simp [h] at hcn
  have hi : EqOn f 0 (ball (0 : ℂ) 1) := by
    intro z hz
    have hz' : c * z ∈ ball (0 : ℂ) 1 := by simpa [mem_ball_zero_iff, norm_mul, hcn] using hz
    simpa [g, ← mul_assoc, hne] using hfactor (c * z) hz'
  exact hi.of_subset_closure hc continuousOn_const ball_subset_closedBall
    (by rw [closure_ball (0 : ℂ) one_ne_zero])

/-- Boundary values of a function in the disk algebra. -/
def PositiveBoundary (g : ℝ → ℂ) : Prop :=
  ∃ f : ℂ → ℂ, DiffContOnCl ℂ f (ball 0 1) ∧ ∀ t : ℝ, g t = f (exp ((t : ℂ) * I))

/-- Absolute summability permits any indexing and repeated nonnegative frequencies. -/
theorem positiveBoundary_of_series {ι : Type*} (k : ι → ℕ) (c : ι → ℂ)
    (hs : Summable (fun i ↦ ‖c i‖)) :
    PositiveBoundary (fun t : ℝ ↦ ∑' i, c i * exp ((t : ℂ) * I) ^ k i) := by
  let F (i : ι) (z : ℂ) := c i * z ^ k i
  have hbound (i : ι) (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) 1) : ‖F i z‖ ≤ ‖c i‖ := by
    rw [mem_closedBall_zero_iff] at hz
    simpa [F, norm_mul, norm_pow] using
      mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg z) hz : ‖z‖ ^ k i ≤ 1) (norm_nonneg (c i))
  refine ⟨fun z ↦ ∑' i, F i z, DiffContOnCl.mk_ball ?_ ?_, fun _ ↦ rfl⟩
  · apply differentiableOn_tsum_of_summable_norm hs _ isOpen_ball
      (fun i z hz ↦ hbound i z (ball_subset_closedBall hz))
    intro i
    dsimp [F]
    fun_prop
  · apply continuousOn_tsum _ hs hbound
    intro i
    dsimp [F]
    fun_prop

/-- Two positive-frequency boundary values agreeing around time zero agree everywhere. -/
theorem PositiveBoundary.eq_of_eventuallyEq {g h : ℝ → ℂ}
    (hg : PositiveBoundary g) (hh : PositiveBoundary h) (he : g =ᶠ[𝓝 0] h) :
    g = h := by
  obtain ⟨f, hf, hgf⟩ := hg
  obtain ⟨q, hq, hhq⟩ := hh
  have hlocal : ∀ᶠ t : ℝ in 𝓝 0, (f - q) (exp ((t : ℂ) * I)) = 0 := by
    filter_upwards [he] with t ht
    simpa [hgf, hhq, sub_eq_zero] using ht
  have hzero := disk_zero_of_arc (hf.sub hq).continuousOn_ball (hf.sub hq).1 hlocal
  funext t
  rw [hgf, hhq, ← sub_eq_zero]
  apply hzero
  simp [norm_exp]

end OrbitBoundary

end

section

open Set Filter Metric Complex
open scoped Topology

namespace OrbitBoundary

open OMA.S_mo_386622

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Every continuous linear scalar observation of an orbit extends to the disk algebra. -/
def PositiveOrbits (U : ℝ → H ≃ₗᵢ[ℂ] H) : Prop :=
  ∀ (L : H →L[ℂ] ℂ) (x : H), PositiveBoundary (fun t ↦ L (U t x))

private theorem projected_global {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {U V : ℝ → H ≃ₗᵢ[ℂ] H} (hU : PositiveOrbits U) (hV : PositiveOrbits V)
    (p : H →L[ℂ] E) {ε : ℝ} (hε : 0 < ε)
    (hsmall : ∀ t s : ℝ, |t| < ε → |s| < ε → ∀ x : H,
      p (U t (V s x)) = p (V s (U t x))) (t s : ℝ) (x : H) :
    p (U t (V s x)) = p (V s (U t x)) := by
  apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).2
  intro e
  let L := e.comp p
  have hnear : ∀ᶠ u : ℝ in 𝓝 0, |u| < ε := by
    filter_upwards [ball_mem_nhds (0 : ℝ) hε] with u hu
    simpa [Real.dist_eq] using hu
  have hfirst (v : ℝ) (hv : |v| < ε) :
      ∀ u : ℝ, L (U u (V v x)) = L (V v (U u x)) := by
    let M := L.comp (V v).toLinearIsometry.toContinuousLinearMap
    have h := (hU L (V v x)).eq_of_eventuallyEq (hU M x) (by
      filter_upwards [hnear] with u hu
      exact congrArg e (hsmall u v hu hv x))
    exact congrFun h
  let M := L.comp (U t).toLinearIsometry.toContinuousLinearMap
  have h := (hV M x).eq_of_eventuallyEq (hV L (U t x)) (by
    filter_upwards [hnear] with v hv
    exact hfirst v hv t)
  exact congrFun h s

/-- Local tests by isometric direct-sum coordinates force global commutation
for unitary groups with positive-frequency boundary values. -/
theorem global_of_local_positive {U V : ℝ → H ≃ₗᵢ[ℂ] H}
    (hU : PositiveOrbits U) (hV : PositiveOrbits V) (hloc : IsLocallyCommuting U V)
    (t s : ℝ) (x : H) : U t (V s x) = V s (U t x) := by
  obtain ⟨q, hsum, hlocal⟩ := hloc
  let d := U t (V s x) - V s (U t x)
  have hz (n : ℕ) : @norm _ (q n).normedTarget.toNorm ((q n).project d) ^ 2 = 0 := by
    let _ := (q n).normedTarget
    let _ := (q n).innerTarget
    obtain ⟨ε, hε, hs⟩ := hlocal n
    have hp := projected_global hU hV (q n).project hε hs t s x
    simp [d, map_sub, hp]
  have h := hsum d
  simp_rw [hz] at h
  have hd : ‖d‖^2 = 0 := h.unique (hasSum_zero (β := ℕ) (α := ℝ))
  exact sub_eq_zero.mp (show d = 0 by simpa using hd)

end OrbitBoundary

end

section

open Set Filter Metric Complex
open scoped Topology

namespace OrbitBoundary

/-- Uniform limits of positive-frequency boundary traces still admit a
disk-algebra extension. Maximum modulus gives the interior Cauchy estimate. -/
theorem positiveBoundary_of_tendstoUniformly {f : ℕ → ℝ → ℂ} {g : ℝ → ℂ}
    (hf : ∀ n, PositiveBoundary (f n)) (ht : TendstoUniformly f g atTop) :
    PositiveBoundary g := by
  classical
  choose F hF htrace using hf
  have ht' := (tendstoUniformlyOn_univ.mpr ht).uniformCauchySeqOn
  have hC : UniformCauchySeqOn F atTop (closedBall (0 : ℂ) 1) := by
    rw [Metric.uniformCauchySeqOn_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.uniformCauchySeqOn_iff.mp ht' (ε / 2) (half_pos hε)
    refine ⟨N, fun m hm n hn z hz ↦ ?_⟩
    rw [dist_eq_norm]
    apply lt_of_le_of_lt _ (half_lt_self hε)
    apply Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball ((hF m).sub (hF n))
    · rw [frontier_ball (0 : ℂ) one_ne_zero]
      intro w hw
      have hrepr := norm_mul_exp_arg_mul_I w
      simp only [mem_sphere_zero_iff_norm.mp hw, ofReal_one, one_mul] at hrepr
      have hd := hN m hm n hn (arg w) (mem_univ _)
      simpa only [dist_eq_norm, htrace, hrepr, Pi.sub_apply] using hd.le
    · rwa [closure_ball (0 : ℂ) one_ne_zero]
  have hlim (z : ℂ) : ∃ w : ℂ, z ∈ closedBall (0 : ℂ) 1 →
      Tendsto (fun n ↦ F n z) atTop (𝓝 w) := by
    by_cases hz : z ∈ closedBall (0 : ℂ) 1
    · obtain ⟨w, hw⟩ := cauchySeq_tendsto_of_complete (hC.cauchySeq hz)
      exact ⟨w, fun _ ↦ hw⟩
    · exact ⟨0, fun h ↦ False.elim (hz h)⟩
  choose G hG using hlim
  have hUG := hC.tendstoUniformlyOn_of_tendsto hG
  refine ⟨G, DiffContOnCl.mk_ball ?_ ?_, ?_⟩
  · exact (hUG.mono ball_subset_closedBall).tendstoLocallyUniformlyOn.differentiableOn
      (Eventually.of_forall fun n ↦ (hF n).1) isOpen_ball
  · exact hUG.continuousOn (Frequently.of_forall fun n ↦ (hF n).continuousOn_ball)
  · intro t
    have ht₁ := ht.tendsto_at t
    have ht₂ := hG (exp ((t : ℂ) * I)) (by simp [norm_exp])
    simpa only [← htrace] using tendsto_nhds_unique ht₁ (by simpa only [← htrace] using ht₂)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Positivity of every scalar orbit on a total family implies positivity throughout. -/
theorem positiveOrbits_of_dense_family (U : ℝ → H ≃ₗᵢ[ℂ] H) (S : Set H)
    (hS : Dense (↑(Submodule.span ℂ S) : Set H))
    (hpos : ∀ x ∈ S, ∀ L : H →L[ℂ] ℂ, PositiveBoundary (fun t ↦ L (U t x))) :
    PositiveOrbits U := by
  intro L x
  have hspan (y : H) (hy : y ∈ Submodule.span ℂ S) :
      PositiveBoundary (fun t ↦ L (U t y)) := by
    induction hy using Submodule.span_induction with
    | mem y hy => exact hpos y hy L
    | zero => exact ⟨0, diffContOnCl_const, by simp⟩
    | add y w _ _ hy hw =>
      obtain ⟨F, hF, hf⟩ := hy
      obtain ⟨G, hG, hg⟩ := hw
      exact ⟨F + G, hF.add hG, by simp [hf, hg]⟩
    | smul a y _ hy =>
      obtain ⟨F, hF, hf⟩ := hy
      exact ⟨a • F, hF.const_smul a, by simp [hf]⟩
  obtain ⟨y, hy, hyt⟩ := mem_closure_iff_seq_limit.mp (hS x)
  apply positiveBoundary_of_tendstoUniformly (fun n ↦ hspan (y n) (hy n))
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  have hd : Tendsto (fun n ↦ ‖L‖ * dist x (y n)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := ‖L‖)).mul ((tendsto_const_nhds (x := x)).dist hyt)
  filter_upwards [hd.eventually_lt_const hε] with n hn
  intro t
  have hbound : dist (L (U t x)) (L (U t (y n))) ≤ ‖L‖ * dist x (y n) := by
    simpa [dist_eq_norm, ← map_sub] using L.le_opNorm (U t (x - y n))
  exact hbound.trans_lt hn

end OrbitBoundary

end

section

open Set Filter Complex
open scoped Topology ENNReal lp

namespace OrbitBoundary

open OMA.S_mo_386622

/-- Local commutation is preserved by multiplying the time parameter by four. -/
theorem locallyCommuting_four {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {U V : ℝ → H ≃ₗᵢ[ℂ] H} (h : IsLocallyCommuting U V) :
    IsLocallyCommuting (fun t ↦ U (4*t)) (fun t ↦ V (4*t)) := by
  obtain ⟨q, hq, hloc⟩ := h
  refine ⟨q, hq, fun n ↦ ?_⟩
  obtain ⟨ε, hε, hs⟩ := hloc n
  refine ⟨ε/4, by positivity, fun t s ht hs' x ↦ hs _ _ ?_ ?_ x⟩ <;>
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)] <;> linarith

theorem global_of_local_four {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {U V : ℝ → H ≃ₗᵢ[ℂ] H} (hU : PositiveOrbits (fun t ↦ U (4*t)))
    (hV : PositiveOrbits (fun t ↦ V (4*t))) (h : IsLocallyCommuting U V)
    (t s : ℝ) (x : H) : U t (V s x) = V s (U t x) := by
  simpa only [show 4*(t/4) = t by ring, show 4*(s/4) = s by ring] using
    global_of_local_positive hU hV (locallyCommuting_four h) (t/4) (s/4) x

theorem positiveOrbits_of_intertwining {H K : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    {U : ℝ → H ≃ₗᵢ[ℂ] H} {W : ℝ → K ≃ₗᵢ[ℂ] K}
    (e : H ≃ₗᵢ[ℂ] K) (hW : PositiveOrbits W)
    (he : ∀ t x, e (U t x) = W t (e x)) : PositiveOrbits U := by
  intro L x
  let M := L.comp e.symm.toLinearIsometry.toContinuousLinearMap
  have h := hW M (e x)
  simpa [M, ← he] using h

/-- No orthonormal basis for the individual fibers is needed for positivity.
Unconditional convergence of the single-coordinate expansion, followed by
a complex-valued functional, already implies absolute convergence. -/
theorem positiveOrbits_diagonal_four {ι : Type*} (B : ι → Type*)
    [∀ i, NormedAddCommGroup (B i)] [∀ i, InnerProductSpace ℂ (B i)]
    (a : ι → ℝ) (k : ι → ℕ) (hk : ∀ i, 4 * a i = k i) :
    PositiveOrbits (fun t ↦ DiagonalSchrodinger.action B a (4*t)) := by
  classical
  intro L x
  let c (i : ι) := L (lp.single 2 i (x i))
  have hs : Summable (fun i ↦ ‖c i‖) :=
    ((lp.hasSum_single (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) x).mapL L).summable.norm
  have hp (i : ι) (t : ℝ) :
      DiagonalSchrodinger.phase (a i) (4*t) = exp ((t : ℂ) * I) ^ k i := by
    rw [← Complex.exp_nat_mul]
    unfold DiagonalSchrodinger.phase
    congr 1
    have h' : (4 : ℂ) * (a i : ℂ) = (k i : ℂ) := by exact_mod_cast hk i
    push_cast
    rw [← h']
    ring
  have he (t : ℝ) : ∑' i, c i * exp ((t : ℂ) * I)^k i =
      L (DiagonalSchrodinger.action B a (4*t) x) := by
    have h := (lp.hasSum_single (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
      (DiagonalSchrodinger.action B a (4*t) x)).mapL L
    simp only [DiagonalSchrodinger.action_apply, lp.single_smul, map_smul, hp, smul_eq_mul] at h
    simpa [c, mul_comm] using h.tsum_eq
  simpa only [he] using positiveBoundary_of_series k c hs

end OrbitBoundary

end

section

namespace OrbitBoundary

/-- Every integral half-shift gives nonnegative integer frequencies after
the fourfold time change, in particular both boundary conditions. -/
theorem positiveOrbits_shifted_four (B : ℤ → Type*) [∀ n, NormedAddCommGroup (B n)]
    [∀ n, InnerProductSpace ℂ (B n)] (m : ℤ) :
    PositiveOrbits (fun t ↦ DiagonalSchrodinger.action B
      (fun n ↦ ((n : ℝ) + (m : ℝ)/2)^2) (4*t)) := by
  apply positiveOrbits_diagonal_four B _ (fun n ↦ ((2*n + m)^2).toNat)
  intro n
  have h : (0 : ℤ) ≤ (2*n + m)^2 := sq_nonneg _
  rw [← Int.cast_natCast, Int.toNat_of_nonneg h]
  push_cast
  ring

end OrbitBoundary

end

section

namespace OrbitBoundary

theorem positiveOrbits_circle_four (m : ℤ) :
    PositiveOrbits (fun t ↦ CircleDynamics.flow ((m : ℝ)/2) (4*t)) :=
  positiveOrbits_of_intertwining (FourierFiber.twistedRepr ((m : ℝ)/2))
    (positiveOrbits_shifted_four (fun _ : ℤ ↦ ℂ) m)
    (fun t x ↦ CircleDynamics.repr_flow _ (4*t) x)

theorem positiveOrbits_circle_periodic :
    PositiveOrbits (fun t ↦ CircleDynamics.flow 0 (4*t)) := by
  simpa using positiveOrbits_circle_four 0

theorem positiveOrbits_circle_antiperiodic :
    PositiveOrbits (fun t ↦ CircleDynamics.flow (1/2) (4*t)) := by
  simpa using positiveOrbits_circle_four 1

end OrbitBoundary

end

section

open Set UniformSpace
open scoped TensorProduct

namespace OrbitBoundary

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]

open UnitaryPackets

theorem positiveOrbits_tensor_left {U : ℝ → K ≃ₗᵢ[ℂ] K} (hU : PositiveOrbits U) :
    PositiveOrbits (fun t ↦ tensorUnitary (U t) (.refl ℂ K)) := by
  apply positiveOrbits_of_dense_family _ _ packet_span_dense
  rintro z ⟨⟨x, y⟩, rfl⟩ L
  let J : K →L[ℂ] Tensor K :=
    Completion.toComplL.comp ((TensorProduct.mkL ℂ K K).flip y)
  simp only [tensorUnitary_packet]
  exact hU (L.comp J) x

theorem positiveOrbits_tensor_right {U : ℝ → K ≃ₗᵢ[ℂ] K} (hU : PositiveOrbits U) :
    PositiveOrbits (fun t ↦ tensorUnitary (.refl ℂ K) (U t)) := by
  apply positiveOrbits_of_dense_family _ _ packet_span_dense
  rintro z ⟨⟨x, y⟩, rfl⟩ L
  let J : K →L[ℂ] Tensor K := Completion.toComplL.comp (TensorProduct.mkL ℂ K K x)
  simp only [tensorUnitary_packet]
  exact hU (L.comp J) y

open UnitarySpin

theorem positiveOrbits_spin_diagonal {U : Fin 2 → ℝ → K ≃ₗᵢ[ℂ] K}
    (hU : ∀ i, PositiveOrbits (U i)) :
    PositiveOrbits (fun t ↦ diagonal (fun i ↦ U i t)) := by
  intro L x
  let J (i : Fin 2) : K →L[ℂ] Spin K := SpinPackets.singleCLM i
  obtain ⟨F, hF, hf⟩ := hU 0 (L.comp (J 0)) (x 0)
  obtain ⟨G, hG, hg⟩ := hU 1 (L.comp (J 1)) (x 1)
  refine ⟨F + G, hF.add hG, fun t ↦ ?_⟩
  have he : diagonal (fun i ↦ U i t) x = J 0 (U 0 t (x 0)) + J 1 (U 1 t (x 1)) := by
    ext i
    fin_cases i <;> simp [J, diagonal_apply]
  simp only [he, map_add, Pi.add_apply]
  exact congrArg₂ (· + ·) (hf t) (hg t)

theorem positiveOrbits_spin_rotated {U : Fin 2 → ℝ → K ≃ₗᵢ[ℂ] K}
    (hU : ∀ i, PositiveOrbits (U i)) :
    PositiveOrbits (fun t ↦ rotated (fun i ↦ U i t)) := by
  apply positiveOrbits_of_intertwining mix (positiveOrbits_spin_diagonal hU)
  intro t x
  simp [rotated]

end OrbitBoundary

end

section

open Set Filter UniformSpace
open scoped Topology TensorProduct

namespace OrbitBoundary

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]

/-- Continuity of unitary orbits can be checked on any total family. -/
theorem continuous_orbits_of_dense_family (U : ℝ → K ≃ₗᵢ[ℂ] K) (S : Set K)
    (hS : Dense (Submodule.span ℂ S : Set K))
    (h : ∀ x ∈ S, Continuous (fun t ↦ U t x)) (x : K) :
    Continuous (fun t ↦ U t x) := by
  have hspan (y : K) (hy : y ∈ Submodule.span ℂ S) : Continuous (fun t ↦ U t y) := by
    induction hy using Submodule.span_induction with
    | mem y hy => exact h y hy
    | zero => simpa only [map_zero] using (continuous_const (y := (0 : K)) (X := ℝ))
    | add z w _ _ hz hw => simpa only [map_add, Pi.add_def] using hz.add hw
    | smul a z _ hz => simpa only [map_smul, Pi.smul_def] using hz.const_smul a
  obtain ⟨y, hy, hyt⟩ := mem_closure_iff_seq_limit.mp (hS x)
  have hu : TendstoUniformly (fun n t ↦ U t (y n)) (fun t ↦ U t x) atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    have hd := ((tendsto_const_nhds (x := x)).dist hyt)
    rw [dist_self] at hd
    filter_upwards [hd.eventually_lt_const hε] with n hn
    exact fun t ↦ by rwa [(U t).dist_map]
  exact hu.continuous (Frequently.of_forall fun n ↦ hspan (y n) (hy n))

open UnitaryPackets

theorem continuous_orbits_tensor_left {U : ℝ → K ≃ₗᵢ[ℂ] K}
    (hU : ∀ x, Continuous (fun t ↦ U t x)) (z : Tensor K) :
    Continuous (fun t ↦ tensorUnitary (U t) (.refl ℂ K) z) := by
  apply continuous_orbits_of_dense_family _ _ packet_span_dense _ z
  rintro _ ⟨⟨x, y⟩, rfl⟩
  let J : K →L[ℂ] Tensor K :=
    Completion.toComplL.comp ((TensorProduct.mkL ℂ K K).flip y)
  simp only [tensorUnitary_packet]
  exact J.continuous.comp (hU x)

theorem continuous_orbits_tensor_right {U : ℝ → K ≃ₗᵢ[ℂ] K}
    (hU : ∀ x, Continuous (fun t ↦ U t x)) (z : Tensor K) :
    Continuous (fun t ↦ tensorUnitary (.refl ℂ K) (U t) z) := by
  apply continuous_orbits_of_dense_family _ _ packet_span_dense _ z
  rintro _ ⟨⟨x, y⟩, rfl⟩
  let J : K →L[ℂ] Tensor K := Completion.toComplL.comp (TensorProduct.mkL ℂ K K x)
  simp only [tensorUnitary_packet]
  exact J.continuous.comp (hU y)

open UnitarySpin

theorem continuous_orbits_spin_diagonal {U : Fin 2 → ℝ → K ≃ₗᵢ[ℂ] K}
    (hU : ∀ i x, Continuous (fun t ↦ U i t x)) (x : Spin K) :
    Continuous (fun t ↦ diagonal (fun i ↦ U i t) x) := by
  let J (i : Fin 2) : K →L[ℂ] Spin K := SpinPackets.singleCLM i
  have he (t : ℝ) : diagonal (fun i ↦ U i t) x = J 0 (U 0 t (x 0)) + J 1 (U 1 t (x 1)) := by
    ext i
    fin_cases i <;> simp [J, diagonal_apply]
  simpa only [he, Pi.add_def, Function.comp_def] using
    ((J 0).continuous.comp (hU 0 (x 0))).add ((J 1).continuous.comp (hU 1 (x 1)))

theorem continuous_orbits_spin_rotated {U : Fin 2 → ℝ → K ≃ₗᵢ[ℂ] K}
    (hU : ∀ i x, Continuous (fun t ↦ U i t x)) (x : Spin K) :
    Continuous (fun t ↦ rotated (fun i ↦ U i t) x) :=
  mix.symm.continuous.comp (continuous_orbits_spin_diagonal hU (mix x))

end OrbitBoundary

end

section

namespace SquareDynamics

theorem U_continuous (x : H) : Continuous (fun t ↦ U t x) :=
  OrbitBoundary.continuous_orbits_spin_diagonal
    (fun i ↦ OrbitBoundary.continuous_orbits_tensor_left (CircleDynamics.continuous_flow (shift i))) x

theorem V_continuous (x : H) : Continuous (fun t ↦ V t x) :=
  OrbitBoundary.continuous_orbits_spin_rotated
    (fun i ↦ OrbitBoundary.continuous_orbits_tensor_right (CircleDynamics.continuous_flow (shift i))) x

theorem flow_positive (i : Fin 2) :
    OrbitBoundary.PositiveOrbits (fun t ↦ CircleDynamics.flow (shift i) (4*t)) := by
  fin_cases i
  · exact OrbitBoundary.positiveOrbits_circle_periodic
  · exact OrbitBoundary.positiveOrbits_circle_antiperiodic

theorem U_positive : OrbitBoundary.PositiveOrbits (fun t ↦ U (4*t)) :=
  OrbitBoundary.positiveOrbits_spin_diagonal (fun i ↦ OrbitBoundary.positiveOrbits_tensor_left
    (flow_positive i))

theorem V_positive : OrbitBoundary.PositiveOrbits (fun t ↦ V (4*t)) :=
  OrbitBoundary.positiveOrbits_spin_rotated (fun i ↦ OrbitBoundary.positiveOrbits_tensor_right
    (flow_positive i))

end SquareDynamics

end

section

namespace UnitaryCounterexample

open Set OMA.S_mo_386622 OrbitBoundary

universe v

private noncomputable abbrev liftInner (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] :
    InnerProductSpace ℂ (ULift.{v} H) where
  inner x y := inner ℂ x.down y.down
  norm_sq_eq_re_inner x := InnerProductSpace.norm_sq_eq_re_inner x.down
  conj_inner_symm x y := InnerProductSpace.conj_inner_symm x.down y.down
  add_left x y z := InnerProductSpace.add_left x.down y.down z.down
  smul_left x y r := InnerProductSpace.smul_left x.down y.down r

/-- A concrete counterexample in a small Hilbert space refutes the proposed
universal assertion in every universe. -/
theorem refute_of_small.{u} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (D : Submodule ℂ H) (a b : D →ₗ[ℂ] D)
    (U V : ℝ → H ≃ₗᵢ[ℂ] H) (hD : Dense (D : Set H))
    (hU : IsCoreGroup D a U) (hV : IsCoreGroup D b V)
    (hab : ∀ x : D, a (b x) = b (a x))
    (pU : PositiveOrbits (fun t ↦ U (4*t))) (pV : PositiveOrbits (fun t ↦ V (4*t)))
    (t s : ℝ) (x : H) (hne : U t (V s x) ≠ V s (U t x)) :
    ¬ (type_of% @OMA.S_mo_386622.main.{u}) := by
  let _ : InnerProductSpace ℂ (ULift.{u} H) := liftInner H
  let e : ULift.{u} H ≃ₗᵢ[ℂ] H := LinearIsometryEquiv.ulift ℂ H
  let D' := D.comap e.toLinearEquiv.toLinearMap
  let downD (z : D') : D := ⟨z.val.down, z.property⟩
  let liftA (A : D →ₗ[ℂ] D) : D' →ₗ[ℂ] D' :=
    { toFun := fun z => ⟨ULift.up (A (downD z) : H), (A (downD z)).property⟩
      map_add' := fun z w => Subtype.ext (congrArg ULift.up (congrArg Subtype.val (A.map_add (downD z) (downD w))))
      map_smul' := fun c z => Subtype.ext (congrArg ULift.up (congrArg Subtype.val (A.map_smul c (downD z)))) }
  let liftU (W : ℝ → H ≃ₗᵢ[ℂ] H) (r : ℝ) := (e.trans (W r)).trans e.symm
  have hD' : Dense (D' : Set (ULift.{u} H)) := by
    change Dense (e.toHomeomorph ⁻¹' (D : Set H))
    rw [dense_iff_closure_eq, ← e.toHomeomorph.preimage_closure, hD.closure_eq, preimage_univ]
  have hG (A : D →ₗ[ℂ] D) (W : ℝ → H ≃ₗᵢ[ℂ] H) (h : IsCoreGroup D A W) :
      IsCoreGroup D' (liftA A) (liftU W) := by
    obtain ⟨h0, hadd, hc, hgraph⟩ := h
    refine ⟨?_, ?_, ?_, ?_⟩
    · ext z
      change W 0 z.down = z.down
      rw [h0]
      rfl
    · intro r q z
      exact congrArg ULift.up (hadd r q z.down)
    · intro z
      exact e.symm.continuous.comp (hc z.down)
    · let E := e.toHomeomorph.prodCongr e.toHomeomorph
      have hset : E ⁻¹' (range fun z : D => ((z : H), (A z : H))) =
          range (fun z : D' => ((z : ULift.{u} H), (liftA A z : ULift.{u} H))) := by
        ext p
        constructor
        · rintro ⟨z, hz⟩
          refine ⟨⟨ULift.up (z : H), z.property⟩, E.injective hz⟩
        · rintro ⟨z, rfl⟩
          exact ⟨downD z, rfl⟩
      erw [← hset, ← E.preimage_closure, hgraph]
      ext p
      change HasDerivAt (fun r => W r p.1.down) p.2.down 0 ↔
        HasDerivAt (fun r => ULift.up (W r p.1.down)) p.2 0
      constructor
      · intro hp
        exact (e.symm.toLinearIsometry.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 hp
      · intro hp
        exact (e.toLinearIsometry.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 hp
  have hpos (W : ℝ → H ≃ₗᵢ[ℂ] H) (h : PositiveOrbits fun r => W (4*r)) :
      PositiveOrbits fun r => liftU W (4*r) :=
    positiveOrbits_of_intertwining e h (fun _ _ => rfl)
  intro main
  have hAB : ∀ z : D', liftA a (liftA b z) = liftA b (liftA a z) := fun z =>
    Subtype.ext (congrArg ULift.up (congrArg Subtype.val (hab (downD z))))
  have hlocal := (main D' (liftA a) (liftA b) (liftU U) (liftU V) hD'
    (hG a U hU) (hG b V hV)).mp hAB
  exact hne (congrArg ULift.down (global_of_local_four (hpos U pU) (hpos V pV) hlocal t s (ULift.up x)))

end UnitaryCounterexample

end

open SquareDynamics in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_386622.main) := by
  obtain ⟨a, b, ha, hb, hab⟩ := domain_actions
  obtain ⟨x, hx⟩ := period_noncommuting
  exact UnitaryCounterexample.refute_of_small domain a b U V domain_dense
    (U_core a ha U_continuous) (V_core b hb V_continuous) hab U_positive V_positive
    UnitaryPackets.period UnitaryPackets.period x hx
