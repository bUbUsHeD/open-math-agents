import OMAStatements.S_mo_484164
import Mathlib

namespace OMA.W235

open OMA.S_mo_484164

theorem eval_single {K : Type} [Field K] (u : Kˣ × Kˣ) (p : ℤ × ℤ) (c : K) :
    evaluate u (AddMonoidAlgebra.single p c) = c * ((u.1 : K) ^ p.1 * (u.2 : K) ^ p.2) := by
  simp [evaluate, AddMonoidAlgebra.lift_single]

theorem mem_point {K : Type} [Field K] (u : Kˣ × Kˣ) (f : Laurent K) :
    f ∈ point u ↔ evaluate u f = 0 := by
  simp [point, RingHom.mem_ker]

theorem point_inj {K : Type} [Field K] (u w : Kˣ × Kˣ) (h : point u = point w) : u = w := by
  have h1 : AddMonoidAlgebra.single ((1 : ℤ), (0 : ℤ)) (1 : K) - AddMonoidAlgebra.single 0 (u.1 : K)
      ∈ point u := by
    rw [mem_point, map_sub, eval_single, eval_single]; simp
  have h2 : AddMonoidAlgebra.single ((0 : ℤ), (1 : ℤ)) (1 : K) - AddMonoidAlgebra.single 0 (u.2 : K)
      ∈ point u := by
    rw [mem_point, map_sub, eval_single, eval_single]; simp
  rw [h, mem_point, map_sub, eval_single, eval_single] at h1 h2
  simp [sub_eq_zero] at h1 h2
  exact Prod.ext (Units.ext h1.symm) (Units.ext h2.symm)

theorem maximal_point {K : Type} [Field K] (u : Kˣ × Kˣ) : (point u).IsMaximal := by
  unfold point
  apply RingHom.ker_isMaximal_of_surjective
  intro c
  refine ⟨AddMonoidAlgebra.single 0 c, ?_⟩
  change evaluate u _ = c
  rw [eval_single]; simp

theorem indep (m n : ℤ) (h : ((2 : ℂ) ^ m * (3 : ℂ) ^ n = 1)) : m = 0 ∧ n = 0 := by
  have hq : ((2 : ℚ) ^ m * (3 : ℚ) ^ n) = 1 := by
    have : (((2 : ℚ) ^ m * (3 : ℚ) ^ n : ℚ) : ℂ) = ((1 : ℚ) : ℂ) := by push_cast; exact h
    exact_mod_cast this
  have a2 := congrArg (padicValRat 2) hq
  have a3 := congrArg (padicValRat 3) hq
  rw [padicValRat.mul (by positivity) (by positivity), padicValRat.zpow, padicValRat.zpow] at a2 a3
  have p22 : padicValRat 2 (2 : ℚ) = 1 := by
    have := @padicValRat.self 2 (by norm_num); exact_mod_cast this
  have p33 : padicValRat 3 (3 : ℚ) = 1 := by
    have := @padicValRat.self 3 (by norm_num); exact_mod_cast this
  have p23 : padicValRat 2 (3 : ℚ) = 0 := by
    have : padicValRat 2 ((3 : ℕ) : ℚ) = padicValNat 2 3 := padicValRat.of_nat
    rw [show ((3 : ℕ) : ℚ) = 3 by norm_num] at this
    rw [this]; norm_cast; exact padicValNat.eq_zero_of_not_dvd (by norm_num)
  have p32 : padicValRat 3 (2 : ℚ) = 0 := by
    have : padicValRat 3 ((2 : ℕ) : ℚ) = padicValNat 3 2 := padicValRat.of_nat
    rw [show ((2 : ℕ) : ℚ) = 2 by norm_num] at this
    rw [this]; norm_cast; exact padicValNat.eq_zero_of_not_dvd (by norm_num)
  rw [p22, p23, padicValRat.one] at a2
  rw [p33, p32, padicValRat.one] at a3
  constructor <;> linarith

end OMA.W235

open OMA.S_mo_484164 OMA.W235 in
theorem OMA.solution : type_of% @OMA.S_mo_484164.main := by
  refine ⟨?_, ?_⟩
  · intro K _ _ u v
    have hall : ∀ w : Kˣ × Kˣ, fullOrbit w = Set.range (fun b : Kˣ × Kˣ => point b) := by
      intro w
      ext P
      constructor
      · rintro ⟨b, rfl⟩; exact ⟨_, rfl⟩
      · rintro ⟨b, rfl⟩; exact ⟨b * w⁻¹, by simp⟩
    rw [hall u, hall v]
  · intro hF
    let a : ℂˣ × ℂˣ := (Units.mk0 2 (by norm_num), Units.mk0 3 (by norm_num))
    let f : Laurent ℂ := AddMonoidAlgebra.single ((1 : ℤ), (0 : ℤ)) (1 : ℂ) -
      AddMonoidAlgebra.single 0 (1 : ℂ)
    have hf : 1 < f.coeff.support.card := by
      have : f.coeff.support = {((1 : ℤ), (0 : ℤ)), 0} := by
        ext p
        simp only [f, AddMonoidAlgebra.coeff_sub, AddMonoidAlgebra.coeff_single, Finsupp.mem_support_iff,
          Finsupp.sub_apply, Finsupp.single_apply, Finset.mem_insert, Finset.mem_singleton]
        by_cases h1 : p = ((1 : ℤ), (0 : ℤ))
        · subst h1
          have : (0 : ℤ × ℤ) ≠ ((1 : ℤ), (0 : ℤ)) := by simp [Prod.ext_iff]
          simp [this]
        · by_cases h0 : p = 0
          · subst h0; simp
          · simp [h1, h0, eq_comm]
      rw [this]
      decide
    have hfin := hF ℂ a (fun m n h => indep m n (by simpa [a] using h)) f f hf hf
    let y : ℕ → ℂˣ := fun k => Units.mk0 ((k : ℂ) + 1) (by exact_mod_cast Nat.succ_ne_zero k)
    have hmem : ∀ k, f ∈ point ((1 : ℂˣ), y k) := by
      intro k; rw [mem_point, map_sub, eval_single, eval_single]; simp
    apply Set.infinite_of_injective_forall_mem (f := fun k => orbit a ((1 : ℂˣ), y k)) _ _ hfin
    · intro k l hkl
      simp only at hkl
      have : point ((1 : ℂˣ), y k) ∈ orbit a ((1 : ℂˣ), y l) := by
        rw [← hkl]; exact ⟨0, by simp⟩
      obtain ⟨m, hm⟩ := this
      have e := point_inj _ _ hm
      have e1 := congrArg (fun z : ℂˣ × ℂˣ => ((z.1 : ℂˣ) : ℂ)) e
      have e2 := congrArg (fun z : ℂˣ × ℂˣ => ((z.2 : ℂˣ) : ℂ)) e
      simp only [Prod.fst_mul, Prod.snd_mul, Prod.pow_fst, Prod.pow_snd, Units.val_mul,
        Units.val_zpow_eq_zpow_val, Units.val_one, mul_one] at e1 e2
      have hm0 : m = 0 := (indep m 0 (by simpa [a] using e1)).1
      subst hm0
      simp [y] at e2
      exact_mod_cast e2.symm
    · intro k
      refine ⟨?_, (1, y k), rfl, ⟨_, ⟨0, rfl⟩, by simpa using hmem k⟩, ⟨_, ⟨0, rfl⟩, by simpa using hmem k⟩⟩
      rintro P ⟨m, rfl⟩
      exact maximal_point _
