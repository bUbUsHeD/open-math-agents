import OMAStatements.S_mo_314495

/-!
# Intersections of initial segments of linear orders

Source: https://mathoverflow.net/questions/314495
Credit: @bUbUsHeD

The maximum number of feasible sets has a positive leading coefficient for
every fixed positive number of orders. For three orders the coefficient is
1/9. For the lower bound we use Bogdan Chornomaz's three-branch configuration,
from "K-Chains Problem and Why it Matters for Extremal Contexts", §4:
https://ceur-ws.org/Vol-2123/paper1.pdf .

Canonical cuts with distinct maxima determine the leading term. Blowing up
each point gives convergence. For three orders, one can transfer weight
between comparable points because no cut with three distinct maxima uses both.
This reduces the upper bound to Pareto antichains. There each point dominates a
given rival in either one or two of the orders. A quadratic inequality for
the three ranks bounds the squares of the two-order domination counts from
below. Summing it bounds the number of ordered triples with distinct winners.
The finite-grid error disappears on taking arbitrarily large block copies.
-/


namespace OMA.S_mo_314495

open Filter
open scoped Topology

/-- In a canonical cut each endpoint is actually contained in the intersection. -/
def Canonical {n k : ℕ} (rank : Fin k → Equiv.Perm (Fin n)) (c : Fin k → Fin n) : Prop :=
  ∀ i j, rank i (c j) ≤ rank i (c i)

noncomputable def distinctCuts {n k : ℕ} (rank : Fin k → Equiv.Perm (Fin n)) :
    Finset (Fin k → Fin n) := by
  classical
  exact Finset.univ.filter fun c => Canonical rank c ∧ Function.Injective c

private theorem mem_distinctCuts {n k : ℕ} (rank : Fin k → Equiv.Perm (Fin n)) (c : Fin k → Fin n) :
    c ∈ distinctCuts rank ↔ Canonical rank c ∧ Function.Injective c := by
  classical
  simp [distinctCuts]

noncomputable def leadingMax (n k : ℕ) : ℕ :=
  Finset.univ.sup fun rank : Fin k → Equiv.Perm (Fin n) => (distinctCuts rank).card

private theorem mem_intersection_iff {n k : ℕ} (rank : Fin k → Equiv.Perm (Fin n))
    (c : Fin k → Fin n) (x : Fin n) :
    x ∈ initialIntersection rank c ↔ ∀ i, rank i x ≤ rank i (c i) := by
  simp [initialIntersection]

private theorem canonical_inj {n k : ℕ} (rank : Fin k → Equiv.Perm (Fin n))
    {a b : Fin k → Fin n} (ha : Canonical rank a) (hb : Canonical rank b)
    (h : initialIntersection rank a = initialIntersection rank b) : a = b := by
  funext i
  apply (rank i).injective
  apply le_antisymm
  · have hm := (mem_intersection_iff rank a (a i)).2 (fun j => ha j i)
    rw [h] at hm
    exact (mem_intersection_iff rank b (a i)).1 hm i
  · have hm := (mem_intersection_iff rank b (b i)).2 (fun j => hb j i)
    rw [← h] at hm
    exact (mem_intersection_iff rank a (b i)).1 hm i

private theorem canonical_of_nonempty {n k : ℕ} (rank : Fin k → Equiv.Perm (Fin n))
    (a : Fin k → Fin n) (h : (initialIntersection rank a).Nonempty) :
    ∃ b, Canonical rank b ∧ initialIntersection rank b = initialIntersection rank a := by
  classical
  choose b hb hmax using fun i => (initialIntersection rank a).exists_max_image (rank i) h
  refine ⟨b, fun i j => hmax i _ (hb j), ?_⟩
  ext x
  rw [mem_intersection_iff, mem_intersection_iff]
  constructor
  · intro hx i
    exact (hx i).trans ((mem_intersection_iff rank a _).1 (hb i) i)
  · intro hx i
    exact hmax i x ((mem_intersection_iff rank a x).2 hx)

private theorem distinctCuts_le_feasible {n k : ℕ} (rank : Fin k → Equiv.Perm (Fin n)) :
    (distinctCuts rank).card ≤ (feasibleSets rank).card := by
  classical
  apply Finset.card_le_card_of_injOn (initialIntersection rank)
  · exact fun a _ => Finset.mem_image_of_mem _ (Finset.mem_univ a)
  · intro a ha b hb
    exact canonical_inj rank ((mem_distinctCuts rank _).1 ha).1 ((mem_distinctCuts rank _).1 hb).1

private theorem noninjective_count (n k : ℕ) :
    (Finset.univ.filter fun c : Fin k → Fin n => ¬Function.Injective c).card =
      n ^ k - n.descFactorial k := by
  classical
  rw [← Fintype.card_subtype, Fintype.card_subtype_compl,
    Fintype.card_congr (Equiv.subtypeInjectiveEquivEmbedding (Fin k) (Fin n))]
  simp

private theorem feasible_le_distinctCuts {n k : ℕ} (rank : Fin k → Equiv.Perm (Fin n)) :
    (feasibleSets rank).card ≤ (distinctCuts rank).card + (n ^ k - n.descFactorial k) + 1 := by
  classical
  let bad := Finset.univ.filter fun c : Fin k → Fin n => ¬ Function.Injective c
  have hsub : feasibleSets rank ⊆
      insert ∅ (((distinctCuts rank) ∪ bad).image (initialIntersection rank)) := by
    intro s hs
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hs
    by_cases h : (initialIntersection rank a).Nonempty
    · obtain ⟨b, hb, he⟩ := canonical_of_nonempty rank a h
      apply Finset.mem_insert_of_mem
      apply Finset.mem_image.mpr
      refine ⟨b, ?_, he⟩
      by_cases hinj : Function.Injective b
      · exact Finset.mem_union_left _ ((mem_distinctCuts rank b).2 ⟨hb, hinj⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinj⟩)
    · simp [Finset.not_nonempty_iff_eq_empty.mp h]
  calc
    _ ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := Finset.card_insert_le _ _
    _ ≤ ((distinctCuts rank) ∪ bad).card + 1 := Nat.add_le_add_right Finset.card_image_le _
    _ ≤ (distinctCuts rank).card + bad.card + 1 := Nat.add_le_add_right (Finset.card_union_le _ _) _
    _ = _ := by rw [show bad.card = _ from noninjective_count n k]

theorem leadingMax_bounds (n k : ℕ) :
    leadingMax n k ≤ maxFeasible n k ∧ maxFeasible n k ≤
      leadingMax n k + (n ^ k - n.descFactorial k) + 1 := by
  classical
  constructor
  · apply Finset.sup_le
    intro rank h
    exact (distinctCuts_le_feasible rank).trans (Finset.le_sup (f := fun r => (feasibleSets r).card) h)
  · apply Finset.sup_le
    intro rank h
    have hr : (distinctCuts rank).card ≤ leadingMax n k := Finset.le_sup (f := fun r => (distinctCuts r).card) h
    exact (feasible_le_distinctCuts rank).trans (by omega)

private theorem leadingMax_le (n k : ℕ) : leadingMax n k ≤ n ^ k := by
  apply Finset.sup_le
  intro r _
  simpa using Finset.card_le_univ (distinctCuts r)

private theorem leadingMax_pos_self {k : ℕ} (hk : 0 < k) : 0 < leadingMax k k := by
  classical
  let t : Fin k := ⟨k - 1, by omega⟩
  let r (i : Fin k) := Equiv.swap i t
  have h : (id : Fin k → Fin k) ∈ distinctCuts r := by
    apply (mem_distinctCuts r _).2
    refine ⟨?_, Function.injective_id⟩
    intro i j
    change (Equiv.swap i t) j ≤ (Equiv.swap i t) i
    rw [Equiv.swap_apply_left]
    have := ((Equiv.swap i t) j).isLt
    change ((Equiv.swap i t) j).val ≤ k - 1
    omega
  exact (Finset.card_pos.mpr ⟨id, h⟩).trans_le
    (Finset.le_sup (f := fun s => (distinctCuts s).card) (Finset.mem_univ r))

/-- Replace each point by a block of b adjacent copies and append any surplus points.
Each distinct-extrema cut has b^k independent lifts. -/
theorem leadingMax_blowup (n b N k : ℕ) (hN : n * b ≤ N) :
    leadingMax n k * b ^ k ≤ leadingMax N k := by
  classical
  obtain ⟨r, _, hr⟩ := Finset.exists_mem_eq_sup
    (Finset.univ : Finset (Fin k → Equiv.Perm (Fin n))) Finset.univ_nonempty
    (fun s => (distinctCuts s).card)
  let e : (Fin n × Fin b) ↪ Fin N := finProdFinEquiv.toEmbedding.trans (Fin.castLEEmb hN)
  let R (i : Fin k) := Equiv.Perm.viaFintypeEmbedding ((r i).prodCongr (Equiv.refl (Fin b))) e
  let lift (u : (Fin k → Fin n) × (Fin k → Fin b)) (i : Fin k) := e (u.1 i, u.2 i)
  have he (i : Fin k) (x : Fin n) (y : Fin b) :
      R i (e (x, y)) = e (r i x, y) := by
    simp [R]
  have hmap : Set.MapsTo lift (↑((distinctCuts r) ×ˢ (Finset.univ : Finset (Fin k → Fin b))))
      (↑(distinctCuts R)) := by
    rintro ⟨c, d⟩ hu
    obtain ⟨hc, hi⟩ := (mem_distinctCuts r c).1 (Finset.mem_product.mp hu).1
    apply (mem_distinctCuts R _).2
    refine ⟨?_, ?_⟩
    · intro i j
      change R i (e (c j, d j)) ≤ R i (e (c i, d i))
      rw [he, he]
      by_cases hij : j = i
      · simp [hij]
      · have hlt : (r i (c j)).val < (r i (c i)).val :=
          lt_of_le_of_ne (hc i j) (fun h => hij (hi ((r i).injective (Fin.ext h))))
        have hmul := Nat.mul_le_mul_left b (Nat.succ_le_of_lt hlt)
        rw [Nat.mul_succ] at hmul
        have hd := (d j).isLt
        change (d j).val + b * (r i (c j)).val ≤ (d i).val + b * (r i (c i)).val
        omega
    · intro i j hij
      exact hi (congrArg Prod.fst (e.injective hij))
  have hinj : Function.Injective lift := by
    intro a b hab
    have hh i := e.injective (congrFun hab i)
    exact Prod.ext (funext fun i => congrArg Prod.fst (hh i))
      (funext fun i => congrArg Prod.snd (hh i))
  have hcount := Finset.card_le_card_of_injOn lift hmap hinj.injOn
  calc
    leadingMax n k * b ^ k = (distinctCuts r).card * b ^ k := by rw [leadingMax, hr]
    _ ≤ (distinctCuts R).card := by simpa using hcount
    _ ≤ leadingMax N k := Finset.le_sup (f := fun s => (distinctCuts s).card) (Finset.mem_univ R)

private theorem quotient_ratio_tendsto {m : ℕ} (hm : 0 < m) :
    Tendsto (fun n : ℕ => ((n / m : ℕ) : ℝ) / n) atTop (𝓝 (1 / (m : ℝ))) := by
  have hl := ((tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_mod_div_atTop_nhds_zero_nat hm)).div_const (m : ℝ)
  simp only [sub_zero] at hl
  apply hl.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have he : (↑(n % m) : ℝ) + (m : ℝ) * (↑(n / m) : ℝ) = n := by exact_mod_cast Nat.mod_add_div n m
  have hnr : (n : ℝ) ≠ 0 := by positivity
  have hmr : (m : ℝ) ≠ 0 := by positivity
  field_simp
  linarith

/-- Every finite family gives a lower bound for the asymptotic coefficient. -/
noncomputable def extremalCoefficient (k : ℕ) : ℝ :=
  ⨆ m : ℕ, (leadingMax (m+1) k : ℝ) / ((m+1 : ℕ) : ℝ) ^ k

private theorem density_bdd (k : ℕ) : BddAbove
    (Set.range fun m : ℕ => (leadingMax (m+1) k : ℝ) / ((m+1 : ℕ) : ℝ) ^ k) := by
  use 1
  rintro _ ⟨m, rfl⟩
  apply (div_le_iff₀ (by positivity)).2
  simpa using (show (leadingMax (m+1) k : ℝ) ≤ ((m+1 : ℕ) : ℝ) ^ k by
    exact_mod_cast leadingMax_le (m+1) k)

theorem tendsto_leadingMax (k : ℕ) :
    Tendsto (fun n : ℕ => (leadingMax n k : ℝ) / (n : ℝ)^k) atTop (𝓝 (extremalCoefficient k)) := by
  apply tendsto_order.2
  constructor
  · intro l hl
    obtain ⟨m, hm⟩ := (lt_ciSup_iff (density_bdd k)).1 hl
    let M := m+1
    have hM : 0 < M := Nat.succ_pos _
    have hlower : Tendsto (fun n : ℕ => (leadingMax M k : ℝ) * (((n / M : ℕ) : ℝ) / n)^k)
        atTop (𝓝 ((leadingMax M k : ℝ) / (M : ℝ)^k)) := by
      simpa [div_pow, div_eq_mul_inv] using
        (tendsto_const_nhds (x := (leadingMax M k : ℝ))).mul ((quotient_ratio_tendsto hM).pow k)
    filter_upwards [(tendsto_order.1 hlower).1 l hm] with n hn
    apply hn.trans_le
    rw [div_pow, ← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast leadingMax_blowup M (n/M) n k (Nat.mul_div_le _ _)
  · intro l hl
    filter_upwards [eventually_gt_atTop 0] with n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    exact (le_ciSup (density_bdd k) m).trans_lt hl

theorem extremalCoefficient_pos {k : ℕ} (hk : 0 < k) : 0 < extremalCoefficient k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have hp := leadingMax_pos_self hk
  exact lt_of_lt_of_le (by positivity) (le_ciSup (density_bdd (m+1)) m)

/-- For every positive number of orders, the maximum has a positive leading coefficient. -/
theorem tendsto_maxFeasible {k : ℕ} (hk : 0 < k) :
    Tendsto (fun n : ℕ => (maxFeasible n k : ℝ) / (n : ℝ)^k) atTop (𝓝 (extremalCoefficient k)) := by
  have hz : ∀ᶠ n : ℕ in atTop, (n : ℝ)^k ≠ 0 := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    positivity
  have hdesc := (Asymptotics.isEquivalent_iff_tendsto_one hz).1 (isEquivalent_descFactorial k)
  have hsmall : Tendsto (fun n : ℕ => (1 : ℝ)/(n:ℝ)^k) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop hk.ne').comp tendsto_natCast_atTop_atTop)
  have hup := (((tendsto_leadingMax k).add (tendsto_const_nhds (x := (1 : ℝ)))).sub hdesc).add hsmall
  simp only [add_sub_cancel_right, add_zero] at hup
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_leadingMax k) hup
  · exact .of_forall fun n => div_le_div_of_nonneg_right (by exact_mod_cast (leadingMax_bounds n k).1) (by positivity)
  · filter_upwards [hz] with n hn
    have hh := (leadingMax_bounds n k).2
    have hh' : (maxFeasible n k : ℝ) ≤ (leadingMax n k : ℝ) +
        ((n : ℝ)^k - (n.descFactorial k : ℝ)) + 1 := by
      have hcast : (maxFeasible n k : ℝ) ≤ (leadingMax n k : ℝ) + (↑(n^k - n.descFactorial k) : ℝ) + 1 := by exact_mod_cast hh
      simpa only [Nat.cast_sub (n.descFactorial_le_pow k), Nat.cast_pow] using hcast
    have hh'' := div_le_div_of_nonneg_right hh' (pow_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n) k)
    dsimp at *
    simpa [add_div, sub_div, div_self hn, add_sub_assoc] using hh''

end OMA.S_mo_314495

namespace OMA.S_mo_314495

open Filter
open scoped Topology

/-- In order i the other two branches alternate by increasing depth. Branch i
comes last, with the opposite depth order. -/
private def branchSlot (i a : Fin 3) : ℕ := if a < i then a.val else a.val - 1

private theorem branchSlot_lt (i a : Fin 3) (_ha : a ≠ i) : branchSlot i a < 2 := by
  have h := a.isLt
  simp only [branchSlot]
  split <;> omega

private def branchScore {m : ℕ} (i a : Fin 3) (t : Fin m) : ℕ :=
  if a = i then 2*m + (m-1-t.val) else 2*t.val + branchSlot i a

private theorem branchScore_lt {m : ℕ} (i a : Fin 3) (t : Fin m) :
    branchScore i a t < 3*m := by
  have ht := t.isLt
  unfold branchScore
  split
  · omega
  · rename_i h
    have := branchSlot_lt i a h
    omega

private theorem branchScore_injective {m : ℕ} (i : Fin 3) :
    Function.Injective (fun p : Fin 3 × Fin m => branchScore i p.1 p.2) := by
  rintro ⟨a,t⟩ ⟨b,u⟩ h
  have ht := t.isLt
  have hu := u.isLt
  fin_cases i <;> fin_cases a <;> fin_cases b <;>
    simp [branchScore, branchSlot] at h ⊢ <;> omega

private noncomputable def branchRank (m : ℕ) (i : Fin 3) : Equiv.Perm (Fin (3*m)) := by
  let score (p : Fin 3 × Fin m) : Fin (3*m) :=
    ⟨branchScore i p.1 p.2, branchScore_lt i p.1 p.2⟩
  let f (z : Fin (3*m)) := score (finProdFinEquiv.symm z)
  have hf : Function.Injective f := by
    intro x y h
    exact finProdFinEquiv.symm.injective (branchScore_injective i (congrArg Fin.val h))
  exact Equiv.ofBijective f ⟨hf, Finite.surjective_of_injective hf⟩

private theorem branchRank_score {m : ℕ} (i a : Fin 3) (t : Fin m) :
    (branchRank m i (finProdFinEquiv (a,t))).val = branchScore i a t := by
  change branchScore i (finProdFinEquiv.symm (finProdFinEquiv (a,t))).1
      (finProdFinEquiv.symm (finProdFinEquiv (a,t))).2 = _
  rw [Equiv.symm_apply_apply]

private theorem branchScore_lift {m : ℕ} (e : Fin 3 ↪o Fin m) (i a b : Fin 3) (t u : Fin 3)
    (h : branchScore i a t ≤ branchScore i b u) :
    branchScore i a (e t) ≤ branchScore i b (e u) := by
  have ht := t.isLt
  have hu := u.isLt
  have het := (e t).isLt
  have heu := (e u).isLt
  by_cases ha : a = i <;> by_cases hb : b = i
  · simp only [branchScore, ha, hb, if_true] at h ⊢
    have : e u ≤ e t := e.monotone (by change u.val ≤ t.val; omega)
    change (e u).val ≤ (e t).val at this
    omega
  · have := branchSlot_lt i b hb
    simp only [branchScore, ha, if_true, hb, if_false] at h
    omega
  · have := branchSlot_lt i a ha
    simp only [branchScore, hb, if_true, ha, if_false]
    omega
  · have has := branchSlot_lt i a ha
    have hbs := branchSlot_lt i b hb
    simp only [branchScore, ha, hb, if_false] at h ⊢
    rcases lt_trichotomy t u with htu | rfl | hut
    · have hlt : (e t).val < (e u).val := e.strictMono htu
      omega
    · omega
    · change u.val < t.val at hut
      omega

private def depthPatterns : Finset (Fin 3 → Fin 3 × Fin 3) :=
  Finset.univ.filter fun p =>
    (∀ i j, branchScore i (p j).1 (p j).2 ≤ branchScore i (p i).1 (p i).2) ∧
      Function.Injective (fun i => (p i).2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 800000 in
private theorem depthPatterns_card : depthPatterns.card = 18 := by decide +kernel

private abbrev DepthSet (m : ℕ) := ↥((Finset.univ : Finset (Fin m)).powersetCard 3)

private def depthEmbedding {m : ℕ} (s : DepthSet m) : Fin 3 ↪o Fin m :=
  s.val.orderEmbOfFin (Finset.mem_powersetCard.mp s.prop).2

private def liftPattern {m : ℕ} (s : DepthSet m) (p : ↥depthPatterns) (i : Fin 3) : Fin (3*m) :=
  finProdFinEquiv ((p.val i).1, depthEmbedding s (p.val i).2)

private theorem liftPattern_mem {m : ℕ} (s : DepthSet m) (p : ↥depthPatterns) :
    liftPattern s p ∈ distinctCuts (branchRank m) := by
  obtain ⟨hp, hinj⟩ := (Finset.mem_filter.mp p.prop).2
  apply (mem_distinctCuts _ _).2
  constructor
  · intro i j
    change (branchRank m i (liftPattern s p j)).val ≤ (branchRank m i (liftPattern s p i)).val
    simpa only [liftPattern, branchRank_score] using
      branchScore_lift (depthEmbedding s) i _ _ _ _ (hp i j)
  · intro i j h
    exact hinj ((depthEmbedding s).injective (congrArg Prod.snd (finProdFinEquiv.injective h)))

private theorem lifted_depth_range {m : ℕ} (s : DepthSet m) (p : ↥depthPatterns) :
    Set.range (fun i => (finProdFinEquiv.symm (liftPattern s p i)).2) = s.val := by
  have hs := Finite.surjective_of_injective (Finset.mem_filter.mp p.prop).2.2
  simp only [liftPattern, Equiv.symm_apply_apply]
  change Set.range ((depthEmbedding s) ∘ (fun i : Fin 3 => (p.val i).2)) = (s.val : Set (Fin m))
  rw [Set.range_comp, hs.range_eq, Set.image_univ]
  exact Finset.range_orderEmbOfFin _ _

private theorem liftPattern_injective (m : ℕ) :
    Function.Injective (fun a : DepthSet m × ↥depthPatterns => liftPattern a.1 a.2) := by
  rintro ⟨s,p⟩ ⟨t,q⟩ h
  have hst : s = t := by
    apply Subtype.ext
    apply Finset.coe_injective
    rw [← lifted_depth_range s p, ← lifted_depth_range t q]
    exact congrArg (fun c : Fin 3 → Fin (3*m) => Set.range (fun i => (finProdFinEquiv.symm (c i)).2)) h
  subst t
  refine Prod.ext (by rfl) ?_
  apply Subtype.ext
  funext i
  have hi := finProdFinEquiv.injective (congrFun h i)
  have hfst := congrArg (fun x : Fin 3 × Fin m => x.1) hi
  have hsnd := congrArg (fun x : Fin 3 × Fin m => x.2) hi
  exact Prod.ext hfst ((depthEmbedding s).injective hsnd)

/-- Chornomaz's three-branch configuration contains at least eighteen
distinct-extrema cuts for each choice of three different depths. -/
theorem leadingMax_three_lower (m : ℕ) : 18 * m.choose 3 ≤ leadingMax (3*m) 3 := by
  classical
  let f (a : DepthSet m × ↥depthPatterns) : ↥(distinctCuts (branchRank m)) :=
    ⟨liftPattern a.1 a.2, liftPattern_mem a.1 a.2⟩
  have hf : Function.Injective f := fun _ _ h => liftPattern_injective m (congrArg Subtype.val h)
  have hcount := Fintype.card_le_of_injective f hf
  calc
    _ ≤ (distinctCuts (branchRank m)).card := by
      simpa only [Fintype.card_prod, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ,
        Fintype.card_fin, depthPatterns_card, Nat.mul_comm] using hcount
    _ ≤ _ := Finset.le_sup (f := fun s => (distinctCuts s).card) (Finset.mem_univ _)

theorem extremalCoefficient_three_lower : (1 : ℝ) / 9 ≤ extremalCoefficient 3 := by
  have hz : ∀ᶠ n : ℕ in atTop, (n : ℝ)^3 ≠ 0 := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    positivity
  have hd := (Asymptotics.isEquivalent_iff_tendsto_one hz).1 (isEquivalent_descFactorial 3)
  have hl : Tendsto (fun n : ℕ => 18 * (n.choose 3 : ℝ) / (3*(n:ℝ))^3)
      atTop (𝓝 (1/9 : ℝ)) := by
    have hscaled : Tendsto (fun n : ℕ => (1/9 : ℝ) * ((n.descFactorial 3 : ℝ) / (n:ℝ)^3))
        atTop (𝓝 (1/9 : ℝ)) := by simpa only [Pi.div_apply, mul_one] using hd.const_mul (1/9 : ℝ)
    apply hscaled.congr'
    filter_upwards [hz] with n hn
    have hm : (n : ℝ) ≠ 0 := by intro h; simp [h] at hn
    simp only [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
    norm_num [Nat.factorial]
    field_simp
    ring
  apply le_of_tendsto hl
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hN : 0 < 3*n := by omega
  have hfinite : (leadingMax (3*n) 3 : ℝ) / ((3*n : ℕ) : ℝ)^3 ≤ extremalCoefficient 3 := by
    obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
    rw [hj]
    exact le_ciSup (density_bdd 3) j
  apply le_trans _ hfinite
  push_cast
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast leadingMax_three_lower n

/-- The source conjecture is equivalent to a single finite counting inequality. -/
theorem main_iff_finite_three : (type_of% @main) ↔
    ∀ (n : ℕ) (r : Fin 3 → Equiv.Perm (Fin (n+1))), 9 * (distinctCuts r).card ≤ (n+1)^3 := by
  constructor
  · rintro ⟨c, hc, h⟩ n r
    have hlim := tendsto_nhds_unique ((h 3 (by decide)).2) (tendsto_maxFeasible (k := 3) (by decide))
    have he : extremalCoefficient 3 = 1/9 := hlim ▸ hc
    have hn : (0 : ℝ) < ((n+1 : ℕ) : ℝ)^3 := by positivity
    have hb : (leadingMax (n+1) 3 : ℝ) / ((n+1 : ℕ) : ℝ)^3 ≤ extremalCoefficient 3 := le_ciSup (density_bdd 3) n
    rw [he] at hb
    have hmul := (div_le_iff₀ hn).1 hb
    have hr : (distinctCuts r).card ≤ leadingMax (n+1) 3 :=
      Finset.le_sup (f := fun s => (distinctCuts s).card) (Finset.mem_univ _)
    have hr' : ((distinctCuts r).card : ℝ) ≤ (leadingMax (n+1) 3 : ℝ) := by exact_mod_cast hr
    exact_mod_cast (show (9:ℝ) * (distinctCuts r).card ≤ ((n+1 : ℕ) : ℝ)^3 by linarith)
  · intro hup
    refine ⟨extremalCoefficient, le_antisymm ?_ extremalCoefficient_three_lower,
      fun k hk => ⟨extremalCoefficient_pos hk, tendsto_maxFeasible hk⟩⟩
    apply ciSup_le
    intro n
    obtain ⟨r, _, hr⟩ := Finset.exists_mem_eq_sup
      (Finset.univ : Finset (Fin 3 → Equiv.Perm (Fin (n+1)))) Finset.univ_nonempty
      (fun s => (distinctCuts s).card)
    change (↑(Finset.univ.sup fun s : Fin 3 → Equiv.Perm (Fin (n+1)) => (distinctCuts s).card) : ℝ) /
      ((n+1 : ℕ) : ℝ)^3 ≤ 1/9
    rw [hr]
    apply (div_le_iff₀ (by positivity)).2
    have hh : (9:ℝ) * (distinctCuts r).card ≤ ((n+1 : ℕ) : ℝ)^3 := by exact_mod_cast hup n r
    linarith

end OMA.S_mo_314495

namespace OMA.S_mo_314495

open Finset

def WeightedAntichain {n : ℕ} (r : Fin 3 → Equiv.Perm (Fin n)) (w : Fin n → ℕ) : Prop :=
  ∀ a b, 0 < w a → 0 < w b → (∀ i, r i a ≤ r i b) → a = b

noncomputable def cutWeight {n : ℕ} (r : Fin 3 → Equiv.Perm (Fin n)) (w : Fin n → ℕ) : ℕ :=
  ∑ c ∈ distinctCuts r, ∏ i, w (c i)

private def mergeWeight {n : ℕ} (w : Fin n → ℕ) (a b x : Fin n) : ℕ :=
  if x = a then w a + w b else if x = b then 0 else w x

private theorem sum_mergeWeight {n : ℕ} (w : Fin n → ℕ) (a b : Fin n) (hab : a ≠ b) :
    ∑ x, mergeWeight w a b x = ∑ x, w x := by
  classical
  have hb : b ∈ (univ : Finset (Fin n)).erase a := by simp [hab.symm]
  rw [← add_sum_erase _ _ (mem_univ a), ← add_sum_erase _ w (mem_univ a),
    ← add_sum_erase _ (mergeWeight w a b) hb, ← add_sum_erase _ w hb]
  have hoff : ∑ x ∈ (univ.erase a).erase b, mergeWeight w a b x =
      ∑ x ∈ (univ.erase a).erase b, w x := by
    apply sum_congr rfl
    intro x hx
    simp only [mem_erase, mem_univ, and_true] at hx
    simp [mergeWeight, hx.1, hx.2]
  rw [hoff]
  simp [mergeWeight, hab.symm, add_assoc]

private theorem weight_affine_on_edge {n : ℕ} (w : Fin n → ℕ) (a b : Fin n) (hab : a ≠ b)
    {c : Fin 3 → Fin n} (hc : Function.Injective c)
    (hpair : ∀ i j, c i = a → c j = b → False) :
    (w a + w b) * (∏ i, w (c i)) =
    w a * (∏ i, mergeWeight w a b (c i)) + w b * (∏ i, mergeWeight w b a (c i)) := by
  classical
  have factor (f : Fin n → ℕ) (i : Fin 3)
      (hoff : ∀ j, j ≠ i → f (c j) = w (c j)) :
      (∏ j, f (c j)) = f (c i) * ∏ j ∈ univ.erase i, w (c j) := by
    rw [← mul_prod_erase univ (fun j => f (c j)) (mem_univ i)]
    congr 1
    exact prod_congr rfl fun j hj => hoff j (mem_erase.mp hj).1
  by_cases ha : ∃ i, c i = a
  · obtain ⟨i, hi⟩ := ha
    have hn (j) (hj : j ≠ i) : c j ≠ a := fun e => hj (hc (e.trans hi.symm))
    have hn' (j) : c j ≠ b := hpair i j hi
    rw [factor w i (by simp), factor (mergeWeight w a b) i (fun j hj => by simp [mergeWeight, hn j hj, hn' j]),
      factor (mergeWeight w b a) i (fun j hj => by simp [mergeWeight, hn j hj, hn' j])]
    simp [hi, mergeWeight, hab]
    ring
  · push Not at ha
    by_cases hb : ∃ i, c i = b
    · obtain ⟨i, hi⟩ := hb
      have hn (j) (hj : j ≠ i) : c j ≠ b := fun e => hj (hc (e.trans hi.symm))
      rw [factor w i (by simp), factor (mergeWeight w a b) i (fun j hj => by simp [mergeWeight, ha j, hn j hj]),
        factor (mergeWeight w b a) i (fun j hj => by simp [mergeWeight, ha j, hn j hj])]
      simp [hi, mergeWeight, hab.symm]
      ring
    · push Not at hb
      simp [mergeWeight, ha, hb, add_mul]

private theorem weight_affine {n : ℕ} (r : Fin 3 → Equiv.Perm (Fin n)) (w : Fin n → ℕ)
    (a b : Fin n) (hab : a ≠ b) (hcomp : ∀ i, r i a ≤ r i b) :
    (w a + w b) * cutWeight r w =
      w a * cutWeight r (mergeWeight w a b) + w b * cutWeight r (mergeWeight w b a) := by
  simp only [cutWeight, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply sum_congr rfl
  intro c hc
  obtain ⟨hcan, hinj⟩ := (mem_distinctCuts r c).1 hc
  apply weight_affine_on_edge w a b hab hinj
  rintro i j hi hj
  have h := hcan i j
  rw [hi, hj] at h
  exact hab ((r i).injective (le_antisymm (hcomp i) h))

private def nonzeroPoints {n : ℕ} (w : Fin n → ℕ) := Finset.univ.filter fun x => 0 < w x

private theorem mergeWeight_support {n : ℕ} (w : Fin n → ℕ) (a b : Fin n) (hab : a ≠ b)
    (ha : 0 < w a) (hb : 0 < w b) :
    (nonzeroPoints (mergeWeight w a b)).card < (nonzeroPoints w).card := by
  have eq : nonzeroPoints (mergeWeight w a b) = (nonzeroPoints w).erase b := by
    ext x
    simp only [nonzeroPoints, mem_erase, mem_filter, mem_univ, true_and]
    by_cases hx : x = a <;> by_cases hy : x = b <;>
      simp_all [mergeWeight]
  rw [eq]
  apply Finset.card_erase_lt_of_mem
  simp [nonzeroPoints, hb]

/-- Comparable vertices never occur together among the different extrema.
Transferring their combined mass to the better endpoint preserves or increases
the number of triples and removes one point from the support. -/
theorem compress_cutWeight {n : ℕ} (r : Fin 3 → Equiv.Perm (Fin n)) (w : Fin n → ℕ) :
    ∃ v, (∑ x, v x) = ∑ x, w x ∧ WeightedAntichain r v ∧ cutWeight r w ≤ cutWeight r v := by
  classical
  generalize he : (nonzeroPoints w).card = d
  induction d using Nat.strong_induction_on generalizing w with
  | h d ih =>
    by_cases hanti : WeightedAntichain r w
    · exact ⟨w, rfl, hanti, le_rfl⟩
    · simp only [WeightedAntichain, not_forall] at hanti
      obtain ⟨a,b,ha,hb,hcomp,hab⟩ := hanti
      have affine := weight_affine r w a b hab hcomp
      have chooseBetter : cutWeight r w ≤ cutWeight r (mergeWeight w a b) ∨
          cutWeight r w ≤ cutWeight r (mergeWeight w b a) := by
        by_contra! h
        have h1 := Nat.mul_lt_mul_of_pos_left h.1 ha
        have h2 := Nat.mul_lt_mul_of_pos_left h.2 hb
        rw [add_mul] at affine
        omega
      have finish (x y : Fin n) (hxy : x ≠ y) (hx : 0 < w x) (hy : 0 < w y)
          (hbetter : cutWeight r w ≤ cutWeight r (mergeWeight w x y)) :
          ∃ v, (∑ z, v z) = ∑ z, w z ∧ WeightedAntichain r v ∧ cutWeight r w ≤ cutWeight r v := by
        obtain ⟨v,hv1,hv2,hv3⟩ := ih _ (he ▸ mergeWeight_support w x y hxy hx hy) (mergeWeight w x y) rfl
        exact ⟨v, hv1.trans (sum_mergeWeight w x y hxy), hv2, hbetter.trans hv3⟩
      exact chooseBetter.elim (finish a b hab ha hb) (finish b a (Ne.symm hab) hb ha)

theorem compress_distinctCuts {n : ℕ} (r : Fin 3 → Equiv.Perm (Fin n)) :
    ∃ w, (∑ x, w x) = n ∧ WeightedAntichain r w ∧ (distinctCuts r).card ≤ cutWeight r w := by
  obtain ⟨w, hw, hanti, hc⟩ := compress_cutWeight r (fun _ => 1)
  exact ⟨w, by simpa using hw, hanti, by simpa [cutWeight] using hc⟩

end OMA.S_mo_314495

namespace OMA.S_mo_314495

/-- Uniform block inflation removes every fixed quadratic error in a cubic bound. -/
theorem leadingMax_exact_of_quadratic_slack (C : ℕ)
    (h : ∀ n : ℕ, 9 * leadingMax n 3 ≤ n^3 + C * n^2) (n : ℕ) :
    9 * leadingMax n 3 ≤ n^3 := by
  let b := C*n^2+1
  have hb : 0 < b := Nat.succ_pos _
  have hlarge : C*n^2 < b := Nat.lt_succ_self _
  have inflated := leadingMax_blowup n b (n*b) 3 le_rfl
  have hi := (Nat.mul_le_mul_left 9 inflated).trans (h (n*b))
  have hcancel : (9 * leadingMax n 3 * b) * b^2 ≤ (n^3*b + C*n^2)*b^2 := by
    calc
      _ = 9*(leadingMax n 3*b^3) := by ring
      _ ≤ _ := hi
      _ = _ := by ring
  have hc := Nat.le_of_mul_le_mul_right hcancel (show 0 < b^2 by positivity)
  by_contra! hbad
  have hcontr := Nat.mul_le_mul_right b (Nat.succ_le_of_lt hbad)
  rw [Nat.succ_mul] at hcontr
  omega

end OMA.S_mo_314495

namespace OMA.S_mo_314495

/-- The proof of the upper bound uses compression to Pareto antichains and
the cubic bound with a quadratic boundary term on such antichains. -/
theorem source_of_antichain_bound
    (realize : ∀ {n : ℕ} (r : Fin 3 → Equiv.Perm (Fin n)) (w : Fin n → ℕ),
      (∑ x, w x) = n → WeightedAntichain r w →
      ∃ s : Fin 3 → Equiv.Perm (Fin n),
        (∀ x y, (∀ i, s i x ≤ s i y) → x = y) ∧ cutWeight r w ≤ (distinctCuts s).card)
    (upper : ∀ (n : ℕ) (s : Fin 3 → Equiv.Perm (Fin n)),
      (∀ x y, (∀ i, s i x ≤ s i y) → x = y) →
      9 * (distinctCuts s).card ≤ n^3 + 3*n^2) : type_of% @main := by
  have approximate (n : ℕ) : 9 * leadingMax n 3 ≤ n^3 + 3*n^2 := by
    classical
    obtain ⟨r, _, hr⟩ := Finset.exists_mem_eq_sup
      (Finset.univ : Finset (Fin 3 → Equiv.Perm (Fin n))) Finset.univ_nonempty
      (fun s => (distinctCuts s).card)
    obtain ⟨w, hw, hanti, hc⟩ := compress_distinctCuts r
    obtain ⟨s, hs, hweight⟩ := realize r w hw hanti
    rw [leadingMax, hr]
    exact (Nat.mul_le_mul_left 9 (hc.trans hweight)).trans (upper n s hs)
  apply main_iff_finite_three.2
  intro n r
  have hr : (distinctCuts r).card ≤ leadingMax (n+1) 3 :=
    Finset.le_sup (f := fun s => (distinctCuts s).card) (Finset.mem_univ _)
  exact (Nat.mul_le_mul_left 9 hr).trans (leadingMax_exact_of_quadratic_slack 3 approximate (n+1))

end OMA.S_mo_314495

namespace OMA.S_mo_314495

private theorem rank_nat_key {E : Type*} [Fintype E] {N : ℕ} (hN : Fintype.card E = N)
    (f : E → ℕ) (hinj : Function.Injective f) :
    ∃ e : E ≃ Fin N, ∀ x y, e x ≤ e y ↔ f x ≤ f y := by
  let _ := LinearOrder.lift' f hinj
  let q := (Fintype.orderIsoFinOfCardEq E hN).symm
  exact ⟨q.toEquiv, fun x y ↦ q.le_iff_le⟩

private def withinCopy (i : Fin 3) {m : ℕ} (d : Fin m) : Fin m :=
  if i = 0 then d.rev else d

/-- Replace a vertex of weight w with w distinct, consecutive copies in every
order. Opposite orders inside a block keep its copies Pareto-incomparable. -/
theorem realize_antichain_weights {n : ℕ} (r : Fin 3 → Equiv.Perm (Fin n))
    (w : Fin n → ℕ) (hw : WeightedAntichain r w) :
    ∃ R : Fin 3 → Equiv.Perm (Fin (∑ x, w x)),
      (∀ a b, (∀ i, R i a ≤ R i b) → a = b) ∧ cutWeight r w ≤ (distinctCuts R).card := by
  classical
  let N := ∑ x, w x
  let E := (x : Fin n) × Fin (w x)
  have size : Fintype.card E = N := by simp [E, N, Fintype.card_sigma]
  have bw (x : Fin n) : w x ≤ N := Finset.single_le_sum (f := w)
    (fun j _ ↦ Nat.zero_le (w j)) (Finset.mem_univ x)
  let key (i : Fin 3) (a : E) := N * (r i a.1).val + (withinCopy i a.2).val
  have block_lt (i : Fin 3) (a b : E) (hlt : r i a.1 < r i b.1) : key i a < key i b := by
    have h := Nat.mul_le_mul_left N (Nat.succ_le_of_lt (show (r i a.1).val < (r i b.1).val from hlt))
    rw [Nat.mul_succ] at h
    have hd := (withinCopy i a.2).isLt.trans_le (bw a.1)
    dsimp only [key]
    omega
  have key_inj (i : Fin 3) : Function.Injective (key i) := by
    rintro ⟨a,u⟩ ⟨b,v⟩ he
    obtain h | h | h := lt_trichotomy (r i a) (r i b)
    · exact False.elim ((block_lt i ⟨a,u⟩ ⟨b,v⟩ h).ne he)
    · obtain rfl := (r i).injective h
      have hd : withinCopy i u = withinCopy i v := Fin.ext (Nat.add_left_cancel he)
      by_cases hi : i = 0
      · simp [withinCopy, hi] at hd
        cases hd
        rfl
      · simp [withinCopy, hi] at hd
        cases hd
        rfl
    · exact False.elim ((block_lt i ⟨b,v⟩ ⟨a,u⟩ h).ne he.symm)
  choose q hq using fun i : Fin 3 ↦ rank_nat_key size (key i) (key_inj i)
  let e := q 0
  let R (i : Fin 3) : Equiv.Perm (Fin N) := e.symm.trans (q i)
  have ord (i : Fin 3) (x y : E) : R i (e x) ≤ R i (e y) ↔ key i x ≤ key i y := by
    simpa [R] using hq i x y
  refine ⟨R, ?_, ?_⟩
  · intro x y
    obtain ⟨⟨a,u⟩,rfl⟩ := e.surjective x
    obtain ⟨⟨b,v⟩,rfl⟩ := e.surjective y
    intro h
    have ho (i : Fin 3) := (ord i ⟨a,u⟩ ⟨b,v⟩).mp (h i)
    have hab := hw a b (Nat.zero_lt_of_lt u.isLt) (Nat.zero_lt_of_lt v.isLt) (fun i ↦
      le_of_not_gt (fun hl ↦ (not_le_of_gt (block_lt i ⟨b,v⟩ ⟨a,u⟩ hl)) (ho i)))
    subst b
    have h0 := Nat.le_of_add_le_add_left (ho 0)
    have h1 := Nat.le_of_add_le_add_left (ho 1)
    have hu : u ≤ v := by simpa [withinCopy] using h1
    have hv : u.rev ≤ v.rev := h0
    have he := le_antisymm hu (Fin.rev_le_rev.mp hv)
    cases he
    rfl
  · let Domain := (c : ↥(distinctCuts r)) × (∀ i, Fin (w (c.val i)))
    let lift (u : Domain) (i : Fin 3) := e ⟨u.1.val i, u.2 i⟩
    have mem (u : Domain) : lift u ∈ distinctCuts R := by
      obtain ⟨hc,hi⟩ := (mem_distinctCuts r _).mp u.1.property
      apply (mem_distinctCuts R _).mpr
      constructor
      · intro i j
        apply (ord i _ _).mpr
        by_cases hij : i = j
        · subst j
          rfl
        · apply (block_lt i _ _ _).le
          exact lt_of_le_of_ne (hc i j) (fun H ↦ hij (hi ((r i).injective H)).symm)
      · intro i j h
        exact hi (congrArg Sigma.fst (e.injective h))
    let emb (u : Domain) : ↥(distinctCuts R) := ⟨lift u, mem u⟩
    have inj : Function.Injective emb := by
      rintro ⟨⟨c,hc⟩,d⟩ ⟨⟨c',hc'⟩,d'⟩ hh
      have he := congrArg Subtype.val hh
      have hi (i : Fin 3) : (⟨c i,d i⟩ : E) = ⟨c' i,d' i⟩ :=
        e.injective (congrFun he i)
      obtain rfl : c = c' := funext (fun i ↦ congrArg Sigma.fst (hi i))
      have hd : d = d' := funext (fun i ↦ eq_of_heq (Sigma.mk.inj (hi i)).2)
      cases hd
      rfl
    have H := Fintype.card_le_of_injective emb inj
    simpa [Domain, cutWeight, Fintype.card_sigma, Fintype.card_pi,
      Finset.sum_attach (distinctCuts r) (fun c ↦ ∏ i, w (c i))] using H

end OMA.S_mo_314495

/-! A quadratic inequality for three ranks and their pairwise domination counts. -/

namespace OMA.S_mo_314495

noncomputable def rankPotential (u : ℝ) : ℝ := if u ≤ 2/3 then u^2/2 else 2*u-u^2-2/3

theorem rankPotential_le (u : ℝ) : rankPotential u ≤ u^2/2 := by
  unfold rankPotential
  split
  · exact le_rfl
  · nlinarith [sq_nonneg (u-2/3)]

private theorem pair_majorization {x y A B : ℝ}
    (hxy : x ≤ y) (hyA : y ≤ A) (hs : x+y = A+B) : x^2+y^2 ≤ A^2+B^2 := by
  have hb : B = x+y-A := by linarith
  rw [hb]
  nlinarith [mul_nonneg (sub_nonneg.mpr (hxy.trans hyA)) (sub_nonneg.mpr hyA)]

private theorem two_pair_bound {x y t a b c : ℝ}
    (hx : x ≤ b+t) (hy : y ≤ a+t) (hs : x+y = a+b+c+t) :
    x^2+y^2 ≤ 2*(a^2+b^2+c^2+t^2) := by
  rcases le_total x y with h | h
  · have H := pair_majorization (B := b+c) h hy (by linarith)
    nlinarith [sq_nonneg (a-t), sq_nonneg (b-c)]
  · have H := pair_majorization (B := a+c) h hx (by linarith)
    nlinarith [sq_nonneg (b-t), sq_nonneg (a-c)]

private theorem high_coordinate {x y z a b c : ℝ} (hz : 2/3 ≤ z)
    (hs : a+b+c = x+y+z-1) (ha : a+b+c-x ≤ a) (hb : a+b+c-y ≤ b) :
    rankPotential x + rankPotential y + rankPotential z - 1/3 ≤ a^2+b^2+c^2 := by
  have Z : rankPotential z = 2*z-z^2-2/3 := by
    unfold rankPotential
    split
    · have he : z = 2/3 := le_antisymm ‹_› hz
      rw [he]
      norm_num
    · rfl
  have H := two_pair_bound (x := x) (y := y) (t := 1-z) (a := a) (b := b) (c := c)
    (by linarith) (by linarith) (by linarith)
  rw [Z]
  nlinarith [rankPotential_le x, rankPotential_le y]

private theorem dominant_deficit {p q r A B C : ℝ}
    (hq : 0 ≤ q) (hr : 0 ≤ r) (hbig : q+r ≤ p)
    (hp : p ≤ B+C) (hs : p+q+r = A+B+C) :
    p^2+q^2+r^2 ≤ 2*(A^2+B^2+C^2) := by
  have H := pair_majorization (B := A) hbig hp (by linarith)
  nlinarith [mul_nonneg hq hr, sq_nonneg (B-C), sq_nonneg A]

private theorem low_deficits {p q r A B C : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hr : 0 ≤ r) (hs : p+q+r = A+B+C)
    (ha : p ≤ B+C) (hb : q ≤ A+C) (hc : r ≤ A+B) :
    p^2+q^2+r^2 ≤ 2*(A^2+B^2+C^2) := by
  by_cases h : q+r ≤ p
  · exact dominant_deficit hq hr h ha hs
  by_cases h' : p+r ≤ q
  · have H := dominant_deficit hp hr h' hb (by linarith : q+p+r = B+A+C)
    linarith
  by_cases h'' : p+q ≤ r
  · have H := dominant_deficit hp hq h'' hc (by linarith : r+p+q = C+A+B)
    linarith
  have hsum : (p+q+r)^2 = (A+B+C)^2 := congrArg (·^2) hs
  nlinarith [mul_nonneg hp (show 0 ≤ q+r-p by linarith),
    mul_nonneg hq (show 0 ≤ p+r-q by linarith), mul_nonneg hr (show 0 ≤ p+q-r by linarith),
    sq_nonneg (A-B), sq_nonneg (B-C), sq_nonneg (C-A), sq_nonneg A, sq_nonneg B, sq_nonneg C]

/-- The bound is attained on the three-branch arrangement: all three domination
counts agree, two ranks equal twice that count, and the third is its complement. -/
theorem rankPotential_bound {x y z a b c : ℝ}
    (hs : a+b+c = x+y+z-1)
    (ha : a+b+c-x ≤ a) (hb : a+b+c-y ≤ b) (hc : a+b+c-z ≤ c) :
    rankPotential x + rankPotential y + rankPotential z - 1/3 ≤ a^2+b^2+c^2 := by
  by_cases h : 2/3 ≤ z
  · exact high_coordinate h hs ha hb
  by_cases h' : 2/3 ≤ y
  · have H := high_coordinate (x := x) (y := z) (a := a) (b := c) (c := b)
      h' (by linarith) (by linarith) (by linarith)
    linarith
  by_cases h'' : 2/3 ≤ x
  · have H := high_coordinate (x := y) (y := z) (a := b) (b := c) (c := a)
      h'' (by linarith) (by linarith) (by linarith)
    linarith
  have H := low_deficits (p := 2/3-x) (q := 2/3-y) (r := 2/3-z)
    (A := 1/3-a) (B := 1/3-b) (C := 1/3-c)
    (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith)
  simp only [rankPotential, if_pos (le_of_not_ge h), if_pos (le_of_not_ge h'),
    if_pos (le_of_not_ge h'')]
  nlinarith

end OMA.S_mo_314495

namespace OMA.S_mo_314495

open MeasureTheory Set

theorem rankPotential_mono : MonotoneOn rankPotential (Icc 0 1) := by
  intro x hx y hy hxy
  unfold rankPotential
  by_cases h : x ≤ 2/3 <;> by_cases k : y ≤ 2/3 <;> simp only [h, k, if_true, if_false]
  · nlinarith [mul_nonneg (sub_nonneg.mpr hxy) (add_nonneg hx.1 hy.1)]
  · nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 2/3+x by linarith [hx.1]),
      mul_nonneg (show 0 ≤ y-2/3 by linarith) (show 0 ≤ 4/3-y by linarith [hy.2])]
  · linarith
  · nlinarith [mul_nonneg (sub_nonneg.mpr hxy) (show 0 ≤ 2-x-y by linarith [hx.2,hy.2])]

theorem rankPotential_integral : (∫ x in (0:ℝ)..1, rankPotential x) = 4/27 := by
  have cont : Continuous rankPotential := by
    unfold rankPotential
    apply Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const
    intro x h
    change x = 2/3 at h
    subst x
    norm_num
  have low : (∫ x in (0:ℝ)..(2/3), rankPotential x) =
      ∫ x in (0:ℝ)..(2/3), x^2/2 := by
    apply intervalIntegral.integral_congr_Ioo_of_le (by norm_num)
    intro x hx
    simp [rankPotential, hx.2.le]
  have high : (∫ x in (2/3:ℝ)..1, rankPotential x) =
      ∫ x in (2/3:ℝ)..1, 2*x-x^2-2/3 := by
    apply intervalIntegral.integral_congr_Ioo_of_le (by norm_num)
    intro x hx
    simp [rankPotential, not_le.mpr hx.1]
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (cont.intervalIntegrable (0 : ℝ) (2/3)) (cont.intervalIntegrable (2/3) (1 : ℝ)), low, high]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_sub
    ((by fun_prop : Continuous (fun x : ℝ ↦ 2*x-x^2)).intervalIntegrable _ _)
    (continuous_const.intervalIntegrable _ _), intervalIntegral.integral_sub
    ((by fun_prop : Continuous (fun x : ℝ ↦ 2*x)).intervalIntegrable _ _)
    ((by fun_prop : Continuous (fun x : ℝ ↦ x^2)).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul]
  norm_num [integral_pow, integral_id]

/-- The right-endpoint sum for the uniform rank grid bounds its integral. -/
theorem rankPotential_grid (N : ℕ) (hN : 0 < N) :
    (4/27 : ℝ) * N ≤ ∑ k : Fin (N+1), rankPotential ((k:ℝ) / N) := by
  have hpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hm : MonotoneOn (fun x : ℝ ↦ rankPotential (x/N)) (Icc 0 (0+(N:ℝ))) := by
    intro x hx y hy hxy
    apply rankPotential_mono
    · exact ⟨div_nonneg hx.1 hpos.le, (div_le_one hpos).mpr (by simpa using hx.2)⟩
    · exact ⟨div_nonneg hy.1 hpos.le, (div_le_one hpos).mpr (by simpa using hy.2)⟩
    · exact div_le_div_of_nonneg_right hxy hpos.le
  have h := hm.integral_le_sum
  simp only [zero_add, intervalIntegral.integral_comp_div rankPotential hpos.ne',
    zero_div, div_self hpos.ne', rankPotential_integral, smul_eq_mul] at h
  rw [← Finset.sum_range (fun k : ℕ ↦ rankPotential ((k:ℝ) / N)), Finset.sum_range_succ']
  have hzero : rankPotential 0 = 0 := by norm_num [rankPotential]
  simpa [hzero, mul_comm] using h

end OMA.S_mo_314495

namespace OMA.S_mo_314495

abbrev OrderProfile (n : ℕ) := Fin 3 → Equiv.Perm (Fin n)

/-- In the order indexed by i, y is above x. In the other two it is below x. -/
def Rivals {n : ℕ} (r : OrderProfile n) (x : Fin n) (i : Fin 3) : Finset (Fin n) :=
  Finset.univ.filter fun y ↦ r i x < r i y ∧ ∀ j, j ≠ i → r j y < r j x

private theorem mem_rivals {n : ℕ} {r : OrderProfile n} {x y : Fin n} {i : Fin 3} :
    y ∈ Rivals r x i ↔ r i x < r i y ∧ ∀ j, j ≠ i → r j y < r j x := by simp [Rivals]

private def DoubleWin {n : ℕ} (r : OrderProfile n) (v : Fin 3 → Fin n) (k i : Fin 3) : Prop :=
  ∀ l, l ≠ k → v l ∈ Rivals r (v k) i

private theorem third_coord (i j : Fin 3) : ∃ k : Fin 3, k ≠ i ∧ k ≠ j := by
  fin_cases i <;> fin_cases j <;> decide

private theorem double_unique {n : ℕ} {r : OrderProfile n} {v : Fin 3 → Fin n}
    {k i k' i' : Fin 3} (hw : DoubleWin r v k i) (hw' : DoubleWin r v k' i') :
    k = k' ∧ i = i' := by
  have hk : k = k' := by
    by_contra hn
    obtain ⟨j,hj,hj'⟩ := third_coord i i'
    exact lt_asymm ((mem_rivals.mp (hw k' (Ne.symm hn))).2 j hj)
      ((mem_rivals.mp (hw' k hn)).2 j hj')
  subst k'
  refine ⟨rfl, ?_⟩
  by_contra hi
  obtain ⟨l,hl,_⟩ := third_coord k k
  exact lt_asymm ((mem_rivals.mp (hw l hl)).1) ((mem_rivals.mp (hw' l hl)).2 i hi)

private abbrev GoodInput {n : ℕ} (r : OrderProfile n) :=
  (distinctCuts r) × Equiv.Perm (Fin 3)

private abbrev BadInput {n : ℕ} (r : OrderProfile n) :=
  Fin 3 × (Σ x : Fin n, Σ i : Fin 3, (Rivals r x i) × (Rivals r x i))

private def goodTuple {n : ℕ} {r : OrderProfile n} (g : GoodInput r) (j : Fin 3) : Fin n :=
  g.1.val (g.2 j)

private def badTuple {n : ℕ} {r : OrderProfile n} (b : BadInput r) (j : Fin 3) : Fin n :=
  ![b.2.1, b.2.2.2.1.val, b.2.2.2.2.val] (Equiv.swap 0 b.1 j)

private theorem goodProps {n : ℕ} {r : OrderProfile n} (g : GoodInput r) :
    Canonical r g.1.val ∧ Function.Injective g.1.val := by
  classical
  have hg := g.1.property
  change g.1.val ∈ Finset.univ.filter _ at hg
  exact (Finset.mem_filter.mp hg).2

private theorem good_max {n : ℕ} {r : OrderProfile n} (g : GoodInput r) (i k : Fin 3) :
    r i (goodTuple g k) ≤ r i (goodTuple g (g.2.symm i)) := by
  simpa [goodTuple] using (goodProps g).1 i (g.2 k)

private theorem goodTuple_inj {n : ℕ} {r : OrderProfile n} :
    Function.Injective (goodTuple (r:=r)) := by
  intro g h he
  have hcut : g.1.val = h.1.val := by
    funext i
    apply (r i).injective
    apply le_antisymm
    · have hle := good_max h i (g.2.symm i)
      rw [← he] at hle
      simpa [goodTuple] using (show r i (goodTuple g (g.2.symm i)) ≤
        r i (goodTuple h (h.2.symm i)) from he ▸ hle)
    · have hle := good_max g i (h.2.symm i)
      calc
        r i (h.1.val i) = r i (goodTuple h (h.2.symm i)) := by simp [goodTuple]
        _ = r i (goodTuple g (h.2.symm i)) := by rw [he]
        _ ≤ _ := by simpa [goodTuple] using hle
  apply Prod.ext (Subtype.ext hcut)
  apply Equiv.ext
  intro i
  apply (goodProps g).2
  have hh := congrFun he i
  simpa only [goodTuple, ← hcut] using hh

private theorem badTuple_wins {n : ℕ} {r : OrderProfile n} (b : BadInput r) :
    DoubleWin r (badTuple b) b.1 b.2.2.1 := by
  rcases b with ⟨k,x,i,y,z⟩
  intro l hl
  fin_cases k <;> fin_cases l <;>
    simp_all [badTuple, Equiv.swap_apply_def, y.property, z.property]

private theorem badTuple_inj {n : ℕ} {r : OrderProfile n} :
    Function.Injective (badTuple (r:=r)) := by
  rintro ⟨k,x,i,y,z⟩ ⟨k',x',i',y',z'⟩ he
  have h := badTuple_wins (r:=r) ⟨k,x,i,y,z⟩
  rw [he] at h
  obtain ⟨hk,hi⟩ := double_unique h (badTuple_wins (r:=r) ⟨k',x',i',y',z'⟩)
  dsimp at hk hi
  subst k'
  subst i'
  have hcoord (j : Fin 3) := congrFun he (Equiv.swap 0 k j)
  have hx : x=x' := by simpa [badTuple] using hcoord 0
  subst x'
  have hy : y=y' := Subtype.ext (by simpa [badTuple] using hcoord 1)
  have hz : z=z' := Subtype.ext (by simpa [badTuple] using hcoord 2)
  simp [hy,hz]

private theorem good_not_bad {n : ℕ} {r : OrderProfile n} (g : GoodInput r) (b : BadInput r) :
    goodTuple g ≠ badTuple b := by
  intro h
  have hw := badTuple_wins b
  rw [←h] at hw
  have uniqueSlot (j : Fin 3) (hj : j ≠ b.2.2.1): g.2.symm j = b.1 := by
    by_contra hk
    exact (not_lt_of_ge (good_max g j b.1)) ((mem_rivals.mp (hw _ hk)).2 j hj)
  obtain ⟨j,hj,_⟩ := third_coord b.2.2.1 b.2.2.1
  obtain ⟨k,hk,hkj⟩ := third_coord b.2.2.1 j
  exact hkj (g.2.symm.injective ((uniqueSlot k hk).trans (uniqueSlot j hj).symm))

/-- All permutations of a canonical triple and the triples with one point
winning two coordinates occupy disjoint positions among the n³ ordered triples.
The two losing positions may coincide. -/
theorem count_three_orders {n : ℕ} (r : OrderProfile n) :
    6 * (distinctCuts r).card + 3 * ∑ x, ∑ i, (Rivals r x i).card ^ 2 ≤ n^3 := by
  classical
  let F : GoodInput r ⊕ BadInput r → (Fin 3 → Fin n) := Sum.elim goodTuple badTuple
  have hF : Function.Injective F := by
    rintro (g|b) (h|c) e
    · exact congrArg Sum.inl (goodTuple_inj e)
    · exact (good_not_bad g c e).elim
    · exact (good_not_bad h b e.symm).elim
    · exact congrArg Sum.inr (badTuple_inj e)
  have h := Fintype.card_le_of_injective F hF
  simpa [GoodInput, BadInput, Fintype.card_sigma, Fintype.card_fun, Fintype.card_perm,
    Nat.factorial, pow_two, mul_comm] using h

end OMA.S_mo_314495

namespace OMA.S_mo_314495

private def beatsBit {n : ℕ} (r : OrderProfile n) (x y : Fin n) (i : Fin 3) : ℕ :=
  if r i y < r i x then 1 else 0

private def rivalsBit {n : ℕ} (r : OrderProfile n) (x y : Fin n) (i : Fin 3) : ℕ :=
  if y ∈ Rivals r x i then 1 else 0

set_option maxHeartbeats 750000 in
private theorem pair_rank {n : ℕ} (r : OrderProfile n)
    (anti : ∀ x y, (∀ i, r i x ≤ r i y) → x=y) (x y : Fin n) :
    let a := rivalsBit r x y
    let s := beatsBit r x y
    a 0 + a 1 + a 2 + (if y=x then 0 else 1) = s 0 + s 1 + s 2 ∧
      a 1 + a 2 ≤ s 0 ∧ a 0 + a 2 ≤ s 1 ∧ a 0 + a 1 ≤ s 2 := by
  have hr0 : y ∈ Rivals r x 0 ↔ r 0 x < r 0 y ∧ r 1 y < r 1 x ∧ r 2 y < r 2 x := by
    simp [Rivals, Fin.forall_fin_succ]
  have hr1 : y ∈ Rivals r x 1 ↔ r 1 x < r 1 y ∧ r 0 y < r 0 x ∧ r 2 y < r 2 x := by
    simp [Rivals, Fin.forall_fin_succ]
  have hr2 : y ∈ Rivals r x 2 ↔ r 2 x < r 2 y ∧ r 0 y < r 0 x ∧ r 1 y < r 1 x := by
    simp [Rivals, Fin.forall_fin_succ]
  simp only [rivalsBit, beatsBit, hr0, hr1, hr2]
  by_cases h : y=x
  · subst y; simp
  have hlt : ¬ (r 0 y < r 0 x ∧ r 1 y < r 1 x ∧ r 2 y < r 2 x) := by
    rintro ⟨h0,h1,h2⟩
    exact h (anti _ _ (by intro i; fin_cases i <;> first | exact h0.le | exact h1.le | exact h2.le))
  have hgt : ¬ (r 0 x < r 0 y ∧ r 1 x < r 1 y ∧ r 2 x < r 2 y) := by
    rintro ⟨h0,h1,h2⟩
    exact h (anti _ _ (by intro i; fin_cases i <;> first | exact h0.le | exact h1.le | exact h2.le)).symm
  have hne (i : Fin 3) : r i y ≠ r i x := (r i).injective.ne h
  rcases lt_or_gt_of_ne (hne 0) with h0 | h0 <;>
    rcases lt_or_gt_of_ne (hne 1) with h1 | h1 <;>
    rcases lt_or_gt_of_ne (hne 2) with h2 | h2 <;>
    first | exact (hlt ⟨h0,h1,h2⟩).elim | exact (hgt ⟨h0,h1,h2⟩).elim |
      simp [h, h0, h1, h2, not_lt_of_ge h0.le, not_lt_of_ge h1.le, not_lt_of_ge h2.le]

private theorem beatsBit_sum {n : ℕ} (r : OrderProfile n) (x : Fin n) (i : Fin 3) :
    ∑ y, beatsBit r x y i = (r i x).val := by
  classical
  calc
    _ = ∑ j : Fin n, if j < r i x then 1 else 0 :=
      Equiv.sum_comp (r i) (fun j ↦ if j < r i x then (1:ℕ) else 0)
    _ = (Finset.Iio (r i x)).card := by
      rw [← Finset.sum_filter]
      have he : Finset.univ.filter (fun j : Fin n ↦ j < r i x) = Finset.Iio (r i x) := by
        ext j; simp
      rw [he]
      simp
    _ = _ := Fin.card_Iio _

private theorem rivalsBit_sum {n : ℕ} (r : OrderProfile n) (x : Fin n) (i : Fin 3) :
    ∑ y, rivalsBit r x y i = (Rivals r x i).card := by
  classical
  simp [rivalsBit]

theorem rank_counts {N : ℕ} (r : OrderProfile (N+1))
    (anti : ∀ x y, (∀ i, r i x ≤ r i y) → x=y) (x : Fin (N+1)) :
    let a (i : Fin 3) := (Rivals r x i).card
    let s (i : Fin 3) := (r i x).val
    a 0+a 1+a 2+N = s 0+s 1+s 2 ∧
      a 1+a 2 ≤ s 0 ∧ a 0+a 2 ≤ s 1 ∧ a 0+a 1 ≤ s 2 := by
  classical
  have hx : (∑ y : Fin (N+1), (if y=x then 0 else 1) : ℕ) = N := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ x)]
    rw [if_pos rfl, Nat.add_zero]
    calc
      _ = ∑ _y ∈ (Finset.univ.erase x), (1:ℕ) :=
        Finset.sum_congr rfl (fun _ hy ↦ if_neg (Finset.ne_of_mem_erase hy))
      _ = _ := by simp
  have he := Finset.sum_congr (s₁:=Finset.univ) rfl (fun y _ ↦ (pair_rank r anti x y).1)
  have h₀ := Finset.sum_le_sum (s:=Finset.univ) (fun y _ ↦ (pair_rank r anti x y).2.1)
  have h₁ := Finset.sum_le_sum (s:=Finset.univ) (fun y _ ↦ (pair_rank r anti x y).2.2.1)
  have h₂ := Finset.sum_le_sum (s:=Finset.univ) (fun y _ ↦ (pair_rank r anti x y).2.2.2)
  simpa only [Finset.sum_add_distrib, beatsBit_sum, rivalsBit_sum, hx] using
    And.intro he (And.intro h₀ (And.intro h₁ h₂))

end OMA.S_mo_314495

namespace OMA.S_mo_314495

private theorem pointwise_rank_counts {N : ℕ} (hN : 0 < N) (r : OrderProfile (N+1))
    (anti : ∀ x y, (∀ i, r i x ≤ r i y) → x=y) (x : Fin (N+1)) :
    (N : ℝ)^2 * ((∑ i, rankPotential (((r i x).val : ℝ)/N)) - 1/3) ≤
      ∑ i, ((Rivals r x i).card : ℝ)^2 := by
  let a (i : Fin 3) : ℝ := (Rivals r x i).card
  let u (i : Fin 3) : ℝ := (r i x).val
  obtain ⟨hs,h₀,h₁,h₂⟩ := rank_counts r anti x
  have hs' : a 0+a 1+a 2+(N:ℝ) = u 0+u 1+u 2 := by dsimp [a,u]; exact_mod_cast hs
  have h₀' : a 1+a 2 ≤ u 0 := by dsimp [a,u]; exact_mod_cast h₀
  have h₁' : a 0+a 2 ≤ u 1 := by dsimp [a,u]; exact_mod_cast h₁
  have h₂' : a 0+a 1 ≤ u 2 := by dsimp [a,u]; exact_mod_cast h₂
  have hpos : (0:ℝ)<N := by exact_mod_cast hN
  have hdiv {v b : ℝ} (hb : a 0+a 1+a 2-v ≤ b) :
      a 0/N+a 1/N+a 2/N-v/N ≤ b/N := by
    rw [← add_div, ← add_div, ← sub_div]
    exact div_le_div_of_nonneg_right hb hpos.le
  have hp := rankPotential_bound (x:=u 0/N) (y:=u 1/N) (z:=u 2/N)
    (a:=a 0/N) (b:=a 1/N) (c:=a 2/N)
    (by field_simp [hpos.ne']; linarith) (hdiv (by linarith)) (hdiv (by linarith)) (hdiv (by linarith))
  simp only [Fin.sum_univ_three]
  change (N:ℝ)^2 * (rankPotential (u 0/N) + rankPotential (u 1/N) +
    rankPotential (u 2/N) - 1/3) ≤ a 0^2+a 1^2+a 2^2
  calc
    _ ≤ (N:ℝ)^2 * ((a 0/N)^2+(a 1/N)^2+(a 2/N)^2) := mul_le_mul_of_nonneg_left hp (sq_nonneg _)
    _ = _ := by field_simp [hpos.ne']

/-- Uniform upper bound with an explicit quadratic remainder, obtained by
counting all ordered triples and averaging the pointwise rank inequality. -/
theorem antichain_three_orders_upper
    (grid : ∀ N : ℕ, 0<N → (4/27:ℝ)*N ≤ ∑ j : Fin (N+1), rankPotential ((j.val:ℝ)/N))
    (n : ℕ) (r : OrderProfile n) (anti : ∀ x y, (∀ i, r i x ≤ r i y) → x=y) :
    9 * (distinctCuts r).card ≤ n^3+3*n^2 := by
  obtain _ | N := n
  · have := count_three_orders r
    omega
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have := count_three_orders r
    omega
  let pot (x : Fin (N+1)) (i : Fin 3) := rankPotential ((r i x).val / (N:ℝ))
  let E : ℝ := ∑ x, ∑ i, ((Rivals r x i).card:ℝ)^2
  have hg (i : Fin 3) : (4/27:ℝ)*N ≤ ∑ x, pot x i := by
    unfold pot
    exact (grid N hN).trans_eq (Equiv.sum_comp (r i)
      (fun j : Fin (N+1) ↦ rankPotential ((j.val:ℝ)/N))).symm
  have hgrid : 4/9*(N:ℝ) ≤ ∑ x, ∑ i, pot x i := by
    rw [Finset.sum_comm, Fin.sum_univ_three]
    linarith [hg 0,hg 1,hg 2]
  have hpoint : (N:ℝ)^2 * ((∑ x, ∑ i, pot x i)-((N:ℝ)+1)/3) ≤ E := by
    have h := Finset.sum_le_sum (s:=Finset.univ) (fun x _ ↦ pointwise_rank_counts hN r anti x)
    simpa [E,pot, ← Finset.mul_sum, Finset.sum_sub_distrib, nsmul_eq_mul, div_eq_mul_inv] using h
  have hlo : (N:ℝ)^2 * ((N:ℝ)-3) ≤ 9 * E := by
    nlinarith [mul_nonneg (sq_nonneg (N:ℝ)) (sub_nonneg.mpr hgrid)]
  have hcount : 6*((distinctCuts r).card:ℝ)+3*E ≤ ((N:ℝ)+1)^3 := by
    dsimp [E]
    exact_mod_cast count_three_orders r
  exact_mod_cast (show 9*((distinctCuts r).card:ℝ) ≤ ((N:ℝ)+1)^3+3*((N:ℝ)+1)^2 by
    nlinarith [show 0 ≤ (N:ℝ) by positivity])

end OMA.S_mo_314495

open OMA.S_mo_314495 in
theorem OMA.solution : type_of% @OMA.S_mo_314495.main := by
  apply source_of_antichain_bound
  · intro n r w hsize hw
    let P (m : ℕ) := ∃ R : Fin 3 → Equiv.Perm (Fin m),
      (∀ a b, (∀ i, R i a ≤ R i b) → a = b) ∧ cutWeight r w ≤ (distinctCuts R).card
    exact (congrArg P hsize).mp (realize_antichain_weights r w hw)
  · exact antichain_three_orders_upper rankPotential_grid
