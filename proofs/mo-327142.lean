import OMAStatements.S_mo_327142
import Mathlib

/-!
# Alexandrov's mapping lemma in arbitrary finite dimension

Source: https://mathoverflow.net/questions/327142/alexandrovs-mapping-lemma
Source-to-statement audit: 2026-12-10, for @jsk1004ha.

The registered theorem is the full mapping lemma from the source question.
It quantifies over every dimension n, arbitrary Hausdorff manifolds modelled
on real n-space, and any map satisfying the four original hypotheses:
continuity, injectivity, meeting every connected component of the codomain,
and the explicitly stated convergent-subsequence condition. The manifolds
are without boundary, as in the usual unqualified manifold statement.
First countability is explicit for the sequential-closedness step; ordinary
finite-dimensional manifolds have this property.

The final theorem is `Mo327142Dev.alexandrov_mapping_lemma`, and
`OMA.solution` proves exactly the registered declaration. No fixed dimension,
finite list of spaces, or additional geometric classification is assumed.

The proof has three topological steps. In local charts, invariance of domain
makes the image open. The source's sequence hypothesis makes the image
sequentially closed, hence closed. A clopen subset contains every connected
component it meets, so the image is the whole codomain. The file establishes
invariance of domain internally through an octahedral Tucker lemma and a
Borsuk-Ulam argument; these are proved lemmas, not extra assumptions.

The source question concerns a known theorem. Its 2019 comments already give
the open-and-closed argument, and its answer refers to Alexandrov's book
Convex Polyhedra. This file formalizes that theorem and does not claim a new
solution of an open mathematical problem.
-/

namespace Mo327142Dev

open Finset

/-! ### Part 1A: Kuhn Triangulation of the `ℓ₁`-ball and Interior Face Involution -/

def bsign (b : Bool) : ℤ := if b then 1 else -1

@[simp] lemma bsign_not (b : Bool) : bsign (!b) = -bsign b := by
  cases b <;> rfl

lemma bsign_mul_natAbs (b : Bool) (x : ℕ) : (bsign b * (x : ℤ)).natAbs = x := by
  cases b <;> simp [bsign]

def yToV {n : ℕ} (eps : Fin n → Bool) (y : Fin n → ℕ) : Fin n → ℤ :=
  fun i =>
    let x : ℕ := if _ : i.val = 0 then y i else y i - y ⟨i.val - 1, by omega⟩
    bsign (eps i) * (x : ℤ)

lemma yToV_neg {n : ℕ} (eps : Fin n → Bool) (y : Fin n → ℕ) :
    yToV (fun i => !eps i) y = -yToV eps y := by
  ext i
  simp only [yToV, Pi.neg_apply, bsign_not, neg_mul]

lemma sum_natAbs_yToV {n : ℕ} (eps : Fin n → Bool) (y : Fin n → ℕ) (hmono : Monotone y) :
    ∑ i : Fin n, (yToV eps y i).natAbs = if h : 0 < n then y ⟨n - 1, by omega⟩ else 0 := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    have hmono' : Monotone (fun i : Fin m => y i.castSucc) :=
      fun a b hab => hmono (Fin.castSucc_le_castSucc_iff.mpr hab)
    have hcast : ∀ i : Fin m, (yToV eps y i.castSucc).natAbs =
        (yToV (fun j => eps j.castSucc) (fun j => y j.castSucc) i).natAbs := by
      intro i
      simp only [yToV, Fin.val_castSucc]
      split_ifs <;> rfl
    simp_rw [hcast]
    rw [ih (fun j => eps j.castSucc) (fun j => y j.castSucc) hmono']
    simp only [Nat.succ_pos, ↓reduceDIte, Nat.add_sub_cancel]
    cases m with
    | zero =>
      simp [yToV, bsign_mul_natAbs]
    | succ k =>
      simp only [Nat.succ_pos, ↓reduceDIte, Nat.add_sub_cancel]
      have hlast : (yToV eps y (Fin.last (k + 1))).natAbs =
          y (Fin.last (k + 1)) - y ⟨k, by omega⟩ := by
        simp [yToV, bsign_mul_natAbs]
      rw [hlast]
      have hle : y ⟨k, by omega⟩ ≤ y (Fin.last (k + 1)) :=
        hmono (Fin.le_iff_val_le_val.mpr (by simp))
      have heq1 : y ((⟨k, by omega⟩ : Fin (k + 1)).castSucc) = y ⟨k, by omega⟩ := rfl
      have heq2 : y (Fin.last (k + 1)) = y ⟨k + 1, by omega⟩ := rfl
      rw [heq1, ← heq2]
      omega

structure KSimplex (n N : ℕ) where
  eps : Fin n → Bool
  y0 : Fin n → ℕ
  pi : Equiv.Perm (Fin n)
  hmono : ∀ t : Fin (n + 1), Monotone (fun i : Fin n =>
    y0 i + if (pi.symm i).val < t.val then 1 else 0)
  hbound : ∀ i : Fin n, y0 i + 1 ≤ N

lemma KSimplex.ext {n N : ℕ} {s₁ s₂ : KSimplex n N}
    (h1 : s₁.eps = s₂.eps) (h2 : s₁.y0 = s₂.y0) (h3 : s₁.pi = s₂.pi) : s₁ = s₂ := by
  cases s₁; cases s₂; simp only [KSimplex.mk.injEq]; exact ⟨h1, h2, h3⟩

instance {n N : ℕ} : DecidableEq (KSimplex n N) := by
  intro a b
  cases a; cases b
  simp only [KSimplex.mk.injEq]
  exact inferInstance

noncomputable instance {n N : ℕ} : Fintype (KSimplex n N) := by
  let f : KSimplex n N → (Fin n → Bool) × (Fin n → Fin (N + 1)) × Equiv.Perm (Fin n) :=
    fun s => (s.eps, fun i => ⟨s.y0 i, by have := s.hbound i; omega⟩, s.pi)
  have hf : Function.Injective f := by
    intro ⟨e1, y1, p1, hm1, hb1⟩ ⟨e2, y2, p2, hm2, hb2⟩ hab
    simp only [f, Prod.mk.injEq] at hab
    rcases hab with ⟨h1, h2, h3⟩
    have hy : y1 = y2 := by
      ext i
      have := congr_fun h2 i
      simpa using congr_arg Fin.val this
    subst h1; subst hy; subst h3; rfl
  exact Fintype.ofInjective f hf

def KSimplex.yVert {n N : ℕ} (s : KSimplex n N) (t : Fin (n + 1)) : Fin n → ℕ :=
  fun i => s.y0 i + if (s.pi.symm i).val < t.val then 1 else 0

def KSimplex.vert {n N : ℕ} (s : KSimplex n N) (t : Fin (n + 1)) : Fin n → ℤ :=
  yToV s.eps (s.yVert t)

lemma KSimplex.vert_inBall {n N : ℕ} (s : KSimplex n N) (t : Fin (n + 1)) :
    ∑ i : Fin n, (s.vert t i).natAbs ≤ N := by
  rw [KSimplex.vert, sum_natAbs_yToV s.eps (s.yVert t) (s.hmono t)]
  split_ifs with h
  · have hb := s.hbound ⟨n - 1, by omega⟩
    dsimp [KSimplex.yVert]
    split_ifs <;> omega
  · omega

lemma KSimplex.vert_dist_le_two {n N : ℕ} (s : KSimplex n N) (t₁ t₂ : Fin (n + 1)) (i : Fin n) :
    |s.vert t₁ i - s.vert t₂ i| ≤ 2 := by
  simp only [KSimplex.vert, yToV]
  rw [← mul_sub]
  have h1 : |bsign (s.eps i)| = 1 := by cases s.eps i <;> simp [bsign]
  rw [abs_mul, h1, one_mul, abs_le]
  dsimp only [KSimplex.yVert]
  by_cases h0 : i.val = 0
  · simp only [dif_pos h0]
    split_ifs <;> constructor <;> omega
  · simp only [dif_neg h0]
    have hle : (⟨i.val - 1, by omega⟩ : Fin n) ≤ i := Fin.le_iff_val_le_val.mpr (by dsimp; omega)
    have hm1 := s.hmono t₁ hle
    have hm2 := s.hmono t₂ hle
    dsimp only at hm1 hm2
    split_ifs at hm1 hm2 ⊢ <;> constructor <;> omega

def KSimplex.neg {n N : ℕ} (s : KSimplex n N) : KSimplex n N where
  eps := fun i => !s.eps i
  y0 := s.y0
  pi := s.pi
  hmono := s.hmono
  hbound := s.hbound

@[simp] lemma KSimplex.neg_vert {n N : ℕ} (s : KSimplex n N) (t : Fin (n + 1)) :
    s.neg.vert t = -s.vert t :=
  yToV_neg s.eps (s.yVert t)

@[simp] lemma KSimplex.neg_neg {n N : ℕ} (s : KSimplex n N) : s.neg.neg = s := by
  cases s; simp [KSimplex.neg]

def IsBoundaryFace {n N : ℕ} (s : KSimplex n N) (j : Fin (n + 1)) : Prop :=
  j.val = 0 ∧ ∃ h : 0 < n, s.pi ⟨0, h⟩ = ⟨n - 1, by omega⟩ ∧ s.y0 ⟨n - 1, by omega⟩ + 1 = N

instance {n N : ℕ} (s : KSimplex n N) (j : Fin (n + 1)) : Decidable (IsBoundaryFace s j) := by
  unfold IsBoundaryFace
  exact inferInstance

lemma KSimplex.boundary_onSphere {n N : ℕ} (s : KSimplex n N) (j : Fin (n + 1))
    (hb : IsBoundaryFace s j) (t : Fin (n + 1)) (ht : t ≠ j) :
    ∑ i : Fin n, (s.vert t i).natAbs = N := by
  rcases hb with ⟨hj0, hn, hpi0, hyN⟩
  rw [KSimplex.vert, sum_natAbs_yToV s.eps (s.yVert t) (s.hmono t), dif_pos hn]
  dsimp [KSimplex.yVert]
  have htpos : 0 < t.val := by
    by_contra h
    apply ht; ext; omega
  have hsymm : (s.pi.symm ⟨n - 1, by omega⟩).val = 0 := by
    have : s.pi.symm ⟨n - 1, by omega⟩ = ⟨0, hn⟩ := by
      rw [Equiv.symm_apply_eq]; exact hpi0.symm
    simp [this]
  rw [hsymm, if_pos htpos, hyN]

/-! #### Explicit Cyclic Shifts & Sign Flip -/

def flipEps {n : ℕ} (eps : Fin n → Bool) (k : Fin n) : Fin n → Bool :=
  Function.update eps k (!eps k)

lemma flipEps_invol {n : ℕ} (eps : Fin n → Bool) (k : Fin n) :
    flipEps (flipEps eps k) k = eps := by
  ext i
  by_cases h : i = k
  · subst h; simp [flipEps]
  · simp [flipEps, h]

lemma flipEps_ne {n : ℕ} (eps : Fin n → Bool) (k : Fin n) : flipEps eps k ≠ eps := by
  intro h
  have := congr_fun h k
  simp [flipEps] at this

lemma yToV_flipEps_eq {n : ℕ} (eps : Fin n → Bool) (y : Fin n → ℕ) (k : Fin n)
    (hzero : if _ : k.val = 0 then y k = 0 else y k = y ⟨k.val - 1, by omega⟩) :
    yToV (flipEps eps k) y = yToV eps y := by
  ext i
  by_cases hik : i = k
  · subst hik
    simp only [yToV]
    split_ifs with h0
    · rw [dif_pos h0] at hzero; simp [hzero]
    · rw [dif_neg h0] at hzero; simp [hzero]
  · simp [yToV, flipEps, hik]

/-- Explicit cyclic shift `i ↦ (i + 1) mod n`. -/
def cycR (n : ℕ) : Equiv.Perm (Fin n) where
  toFun i := ⟨if i.val + 1 < n then i.val + 1 else 0, by have := i.isLt; split_ifs <;> omega⟩
  invFun i := ⟨if i.val = 0 then n - 1 else i.val - 1, by have := i.isLt; split_ifs <;> omega⟩
  left_inv i := by
    ext; dsimp; have hi := i.isLt
    by_cases h : i.val + 1 < n
    · simp only [if_pos h]; rw [if_neg (by omega)]; omega
    · simp only [if_neg h, ↓reduceIte]; omega
  right_inv i := by
    ext; dsimp; have := i.isLt
    by_cases h0 : i.val = 0
    · simp only [if_pos h0]; split_ifs <;> omega
    · simp only [if_neg h0]; split_ifs <;> omega

lemma cycR_apply_val (n : ℕ) (i : Fin n) :
    (cycR n i).val = if i.val + 1 < n then i.val + 1 else 0 := rfl

lemma cycR_symm_apply_val (n : ℕ) (i : Fin n) :
    ((cycR n).symm i).val = if i.val = 0 then n - 1 else i.val - 1 := rfl

/-! #### Key Structural Observations on `y0` at `pi 0` and `pi (n-1)` -/

lemma KSimplex.y0_pi0_lt {n N : ℕ} (hn : 0 < n) (s : KSimplex n N)
    (ha1 : (s.pi ⟨0, hn⟩).val + 1 < n) :
    s.y0 (s.pi ⟨0, hn⟩) + 1 ≤ s.y0 ⟨(s.pi ⟨0, hn⟩).val + 1, ha1⟩ := by
  set a := s.pi ⟨0, hn⟩
  have hm := s.hmono ⟨1, by omega⟩ (show a ≤ ⟨a.val + 1, ha1⟩ from
    Fin.le_iff_val_le_val.mpr (by dsimp; omega))
  dsimp only at hm
  have h0 : (s.pi.symm a).val = 0 := by simp [a]
  have hne : s.pi.symm ⟨a.val + 1, ha1⟩ ≠ ⟨0, hn⟩ := by
    intro heq
    have := (Equiv.symm_apply_eq s.pi).mp heq
    have := congr_arg Fin.val this; dsimp [a] at this; omega
  have hne0 : (s.pi.symm ⟨a.val + 1, ha1⟩).val ≠ 0 := fun h => hne (Fin.ext h)
  rw [h0, if_pos (by omega), if_neg (by omega)] at hm
  omega

lemma KSimplex.y0_pilast_gt {n N : ℕ} (hn : 0 < n) (s : KSimplex n N)
    (hb0 : 0 < (s.pi ⟨n - 1, by omega⟩).val) :
    s.y0 ⟨(s.pi ⟨n - 1, by omega⟩).val - 1, by omega⟩ + 1 ≤ s.y0 (s.pi ⟨n - 1, by omega⟩) := by
  set b := s.pi ⟨n - 1, by omega⟩
  have hm := s.hmono ⟨n - 1, by omega⟩ (show (⟨b.val - 1, by omega⟩ : Fin n) ≤ b from
    Fin.le_iff_val_le_val.mpr (by dsimp; omega))
  dsimp only at hm
  have hlast : (s.pi.symm b).val = n - 1 := by simp [b]
  have hne : s.pi.symm ⟨b.val - 1, by omega⟩ ≠ ⟨n - 1, by omega⟩ := by
    intro heq
    have := (Equiv.symm_apply_eq s.pi).mp heq
    have := congr_arg Fin.val this; dsimp [b] at this; omega
  have hlt : (s.pi.symm ⟨b.val - 1, by omega⟩).val < n - 1 := by
    have := (s.pi.symm ⟨b.val - 1, by omega⟩).isLt
    have hne' : (s.pi.symm ⟨b.val - 1, by omega⟩).val ≠ n - 1 := fun h => hne (Fin.ext h)
    omega
  rw [hlast, if_pos hlt, if_neg (by omega)] at hm
  omega

/-! #### Simplified `flipFaceZero`, `flipFaceLast`, `flipFaceMid`, `flipFace` -/

def flipFaceZero {n N : ℕ} (hn : 0 < n) (s : KSimplex n N)
    (hnb : ¬ IsBoundaryFace s 0) : KSimplex n N × Fin (n + 1) :=
  let y0' := s.yVert ⟨1, by omega⟩
  let pi' := (cycR n).trans s.pi
  have hps : ∀ i : Fin n, (pi'.symm i).val =
      if (s.pi.symm i).val = 0 then n - 1 else (s.pi.symm i).val - 1 := by
    intro i
    change ((cycR n).symm (s.pi.symm i)).val = _
    exact cycR_symm_apply_val n (s.pi.symm i)
  have hy0' : ∀ i : Fin n, y0' i = s.y0 i + if i = s.pi ⟨0, hn⟩ then 1 else 0 := by
    intro i
    simp only [y0', KSimplex.yVert]
    congr 1
    have : (s.pi.symm i).val < 1 ↔ i = s.pi ⟨0, hn⟩ := by
      constructor
      · intro h
        have h0 : s.pi.symm i = ⟨0, hn⟩ := by ext; dsimp; omega
        exact (Equiv.symm_apply_eq s.pi).mp h0
      · intro h; subst h; simp
    simp [this]
  have hmono' : ∀ t : Fin (n + 1), Monotone (fun i : Fin n =>
      y0' i + if (pi'.symm i).val < t.val then 1 else 0) := by
    intro t u v huv
    by_cases htn : t.val < n
    · have hval : ∀ i : Fin n,
          y0' i + (if (pi'.symm i).val < t.val then 1 else 0) =
          s.yVert ⟨t.val + 1, by omega⟩ i := by
        intro i
        rw [hy0' i, hps i]
        dsimp [KSimplex.yVert]
        by_cases hia : i = s.pi ⟨0, hn⟩
        · subst hia
          have h0 : (s.pi.symm (s.pi ⟨0, hn⟩)).val = 0 := by simp
          rw [if_pos rfl, h0, if_pos rfl, if_neg (by omega), if_pos (by omega)]
        · have hne0 : (s.pi.symm i).val ≠ 0 := by
            intro h0
            apply hia
            have : s.pi.symm i = ⟨0, hn⟩ := by ext; exact h0
            exact (Equiv.symm_apply_eq s.pi).mp this
          rw [if_neg hia, if_neg hne0]
          have : (s.pi.symm i).val - 1 < t.val ↔ (s.pi.symm i).val < t.val + 1 := by omega
          simp [this]
      dsimp only; rw [hval u, hval v]
      exact s.hmono ⟨t.val + 1, by omega⟩ huv
    · have htn' : t.val = n := by omega
      have hval : ∀ i : Fin n,
          y0' i + (if (pi'.symm i).val < t.val then 1 else 0) =
          s.y0 i + 1 + if i = s.pi ⟨0, hn⟩ then 1 else 0 := by
        intro i
        have hlt : (pi'.symm i).val < t.val := by have := (pi'.symm i).isLt; omega
        rw [hy0' i, if_pos hlt]; omega
      dsimp only; rw [hval u, hval v]
      have hm0 : s.y0 u ≤ s.y0 v := by simpa [KSimplex.yVert] using s.hmono 0 huv
      by_cases hua : u = s.pi ⟨0, hn⟩
      · rw [hua] at huv ⊢
        by_cases hva : v = s.pi ⟨0, hn⟩
        · rw [hva]
        · have hlt : (s.pi ⟨0, hn⟩).val < v.val := lt_of_le_of_ne huv (fun h => hva (Fin.ext h.symm))
          have ha1 : (s.pi ⟨0, hn⟩).val + 1 < n := by omega
          have hm1 := s.y0_pi0_lt hn ha1
          have hm2 : s.y0 ⟨(s.pi ⟨0, hn⟩).val + 1, ha1⟩ ≤ s.y0 v := by
            simpa [KSimplex.yVert] using s.hmono 0 (show (⟨(s.pi ⟨0, hn⟩).val + 1, ha1⟩ : Fin n) ≤ v from
              Fin.le_iff_val_le_val.mpr (by dsimp; omega))
          rw [if_pos rfl, if_neg hva]; omega
      · rw [if_neg hua]; split_ifs <;> omega
  have hbound' : ∀ i : Fin n, y0' i + 1 ≤ N := by
    intro i
    rw [hy0' i]
    by_cases hia : i = s.pi ⟨0, hn⟩
    · rw [hia, if_pos rfl]
      by_cases ha1 : (s.pi ⟨0, hn⟩).val + 1 < n
      · have hm1 := s.y0_pi0_lt hn ha1
        have hb := s.hbound ⟨(s.pi ⟨0, hn⟩).val + 1, ha1⟩
        omega
      · have halast : s.pi ⟨0, hn⟩ = ⟨n - 1, by omega⟩ := by
          ext; dsimp; have := (s.pi ⟨0, hn⟩).isLt; omega
        have hnotN : s.y0 ⟨n - 1, by omega⟩ + 1 ≠ N := fun hN => hnb ⟨rfl, hn, halast, hN⟩
        have hb := s.hbound (s.pi ⟨0, hn⟩)
        rw [halast] at hb ⊢; omega
    · rw [if_neg hia]; have := s.hbound i; omega
  (⟨s.eps, y0', pi', hmono', hbound'⟩, Fin.last n)

def flipFaceLast {n N : ℕ} (hn : 0 < n) (s : KSimplex n N) : KSimplex n N × Fin (n + 1) :=
  if hcond : ((s.pi ⟨n - 1, by omega⟩).val = 0 ∧ s.y0 (s.pi ⟨n - 1, by omega⟩) = 0) then
    (⟨flipEps s.eps (s.pi ⟨n - 1, by omega⟩), s.y0, s.pi, s.hmono, s.hbound⟩, Fin.last n)
  else
    let y0' : Fin n → ℕ := fun i =>
      if i = s.pi ⟨n - 1, by omega⟩ then s.y0 (s.pi ⟨n - 1, by omega⟩) - 1 else s.y0 i
    let pi' := (cycR n).symm.trans s.pi
    have hps : ∀ i : Fin n, (pi'.symm i).val =
        if (s.pi.symm i).val + 1 < n then (s.pi.symm i).val + 1 else 0 := by
      intro i
      change (cycR n (s.pi.symm i)).val = _
      exact cycR_apply_val n (s.pi.symm i)
    have hyb_pos : 0 < s.y0 (s.pi ⟨n - 1, by omega⟩) := by
      by_cases h0 : (s.pi ⟨n - 1, by omega⟩).val = 0
      · have : s.y0 (s.pi ⟨n - 1, by omega⟩) ≠ 0 := fun hz => hcond ⟨h0, hz⟩
        omega
      · have := s.y0_pilast_gt hn (by omega); omega
    have hmono' : ∀ t : Fin (n + 1), Monotone (fun i : Fin n =>
        y0' i + if (pi'.symm i).val < t.val then 1 else 0) := by
      intro t u v huv
      by_cases ht0 : t.val = 0
      · dsimp only
        simp only [ht0, Nat.not_lt_zero, ↓reduceIte, add_zero]
        have hm0 : s.y0 u ≤ s.y0 v := by simpa [KSimplex.yVert] using s.hmono 0 huv
        dsimp only [y0']
        by_cases hvb : v = s.pi ⟨n - 1, by omega⟩
        · rw [hvb] at huv hm0 ⊢
          by_cases hub : u = s.pi ⟨n - 1, by omega⟩
          · rw [hub]
          · have hlt : u.val < (s.pi ⟨n - 1, by omega⟩).val :=
              lt_of_le_of_ne huv (fun h => hub (Fin.ext h))
            have hm1 : s.y0 u ≤ s.y0 ⟨(s.pi ⟨n - 1, by omega⟩).val - 1, by omega⟩ := by
              simpa [KSimplex.yVert] using s.hmono 0
                (show u ≤ ⟨(s.pi ⟨n - 1, by omega⟩).val - 1, by omega⟩ from
                  Fin.le_iff_val_le_val.mpr (by dsimp; omega))
            have hm2 := s.y0_pilast_gt hn (by omega)
            rw [if_neg hub, if_pos rfl]; omega
        · rw [if_neg hvb]
          by_cases hub : u = s.pi ⟨n - 1, by omega⟩
          · rw [hub] at hm0 ⊢; rw [if_pos rfl]; omega
          · rw [if_neg hub]; omega
      · have hval : ∀ i : Fin n,
            y0' i + (if (pi'.symm i).val < t.val then 1 else 0) =
            s.yVert ⟨t.val - 1, by omega⟩ i := by
          intro i
          rw [hps i]
          dsimp only [y0', KSimplex.yVert]
          by_cases hib : i = s.pi ⟨n - 1, by omega⟩
          · rw [hib]
            have hlast : (s.pi.symm (s.pi ⟨n - 1, by omega⟩)).val = n - 1 := by simp
            have hnotlt : ¬ (n - 1 + 1 < n) := by omega
            have h0lt : 0 < t.val := by omega
            have hnotlt2 : ¬ (n - 1 < t.val - 1) := by have := t.isLt; omega
            rw [if_pos rfl, hlast, if_neg hnotlt, if_pos h0lt, if_neg hnotlt2]; omega
          · have hlt : (s.pi.symm i).val + 1 < n := by
              have hne : s.pi.symm i ≠ ⟨n - 1, by omega⟩ := by
                intro heq; apply hib; exact (Equiv.symm_apply_eq s.pi).mp heq
              have := (s.pi.symm i).isLt
              have hne' : (s.pi.symm i).val ≠ n - 1 := fun h => hne (Fin.ext h)
              omega
            rw [if_neg hib, if_pos hlt]
            have : (s.pi.symm i).val + 1 < t.val ↔ (s.pi.symm i).val < t.val - 1 := by omega
            simp [this]
        dsimp only; rw [hval u, hval v]
        exact s.hmono ⟨t.val - 1, by omega⟩ huv
    have hbound' : ∀ i : Fin n, y0' i + 1 ≤ N := by
      intro i
      dsimp only [y0']
      by_cases hib : i = s.pi ⟨n - 1, by omega⟩
      · rw [hib, if_pos rfl]; have := s.hbound (s.pi ⟨n - 1, by omega⟩); omega
      · rw [if_neg hib]; exact s.hbound i
    (⟨s.eps, y0', pi', hmono', hbound'⟩, 0)

def flipFaceMid {n N : ℕ} (s : KSimplex n N) (j : Fin (n + 1)) (hj0 : 0 < j.val)
    (hjn : j.val < n) : KSimplex n N × Fin (n + 1) :=
  if hcond : ((s.pi ⟨j.val, hjn⟩).val + 1 = (s.pi ⟨j.val - 1, by omega⟩).val ∧
      s.yVert ⟨j.val - 1, by omega⟩ (s.pi ⟨j.val, hjn⟩) =
      s.yVert ⟨j.val - 1, by omega⟩ (s.pi ⟨j.val - 1, by omega⟩)) then
    (⟨flipEps s.eps (s.pi ⟨j.val - 1, by omega⟩), s.y0, s.pi, s.hmono, s.hbound⟩, j)
  else
    let jm : Fin n := ⟨j.val - 1, by omega⟩
    let jp : Fin n := ⟨j.val, hjn⟩
    let a := s.pi jm
    let b := s.pi jp
    let pi' := (Equiv.swap jm jp).trans s.pi
    have hps : ∀ i : Fin n, pi'.symm i = Equiv.swap jm jp (s.pi.symm i) := by
      intro i; simp [pi']
    have hmono' : ∀ t : Fin (n + 1), Monotone (fun i : Fin n =>
        s.y0 i + if (pi'.symm i).val < t.val then 1 else 0) := by
      intro t u v huv
      by_cases htj : t = j
      · have hval : ∀ i : Fin n,
            s.y0 i + (if (pi'.symm i).val < j.val then 1 else 0) =
            s.yVert ⟨j.val - 1, by omega⟩ i + if i = b then 1 else 0 := by
          intro i
          rw [hps i]
          dsimp [KSimplex.yVert]
          by_cases hib : i = b
          · subst hib
            have hjp : s.pi.symm b = jp := by simp [b]
            rw [hjp, Equiv.swap_apply_right, if_pos rfl, if_pos (by dsimp [jm]; omega),
              if_neg (by dsimp [jp]; omega)]
          · by_cases hia : i = a
            · subst hia
              have hjm : s.pi.symm a = jm := by simp [a]
              rw [hjm, Equiv.swap_apply_left, if_neg hib, if_neg (by dsimp [jp]; omega),
                if_neg (by dsimp [jm]; omega)]
            · have hne1 : s.pi.symm i ≠ jm := fun h => hia ((Equiv.symm_apply_eq s.pi).mp h)
              have hne2 : s.pi.symm i ≠ jp := fun h => hib ((Equiv.symm_apply_eq s.pi).mp h)
              rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2, if_neg hib]
              have hne1' : (s.pi.symm i).val ≠ j.val - 1 := fun h => hne1 (Fin.ext h)
              have : (s.pi.symm i).val < j.val ↔ (s.pi.symm i).val < j.val - 1 := by omega
              simp [this]
        dsimp only
        rw [htj, hval u, hval v]
        have hm := s.hmono ⟨j.val - 1, by omega⟩ huv
        change s.yVert ⟨j.val - 1, by omega⟩ u ≤ s.yVert ⟨j.val - 1, by omega⟩ v at hm
        by_cases hub : u = b
        · rw [hub] at huv hm ⊢
          by_cases hvb : v = b
          · rw [hvb]
          · have hlt : b.val < v.val := lt_of_le_of_ne huv (fun h => hvb (Fin.ext h.symm))
            have hb1 : b.val + 1 < n := by omega
            have hne : s.yVert ⟨j.val - 1, by omega⟩ b ≠ s.yVert ⟨j.val - 1, by omega⟩ ⟨b.val + 1, hb1⟩ := by
              intro heq
              by_cases hba : b.val + 1 = a.val
              · apply hcond
                refine ⟨hba, ?_⟩
                have hfin : (⟨b.val + 1, hb1⟩ : Fin n) = a := Fin.ext hba
                rw [hfin] at heq; exact heq
              · have hm_next := s.hmono ⟨j.val + 1, by omega⟩ (show b ≤ ⟨b.val + 1, hb1⟩ from
                  Fin.le_iff_val_le_val.mpr (by dsimp; omega))
                change s.yVert ⟨j.val + 1, by omega⟩ b ≤ s.yVert ⟨j.val + 1, by omega⟩ ⟨b.val + 1, hb1⟩ at hm_next
                have h_b : s.yVert ⟨j.val + 1, by omega⟩ b = s.yVert ⟨j.val - 1, by omega⟩ b + 1 := by
                  simp only [KSimplex.yVert]
                  have hjp : (s.pi.symm b).val = j.val := by simp [b, jp]
                  rw [hjp, if_pos (by omega), if_neg (by omega)]
                have h_b1 : s.yVert ⟨j.val + 1, by omega⟩ ⟨b.val + 1, hb1⟩ =
                    s.yVert ⟨j.val - 1, by omega⟩ ⟨b.val + 1, hb1⟩ := by
                  simp only [KSimplex.yVert]
                  have hne_a : (⟨b.val + 1, hb1⟩ : Fin n) ≠ a := fun h => hba (congr_arg Fin.val h)
                  have hne_b : (⟨b.val + 1, hb1⟩ : Fin n) ≠ b := fun h => by
                    have := congr_arg Fin.val h; dsimp at this; omega
                  have h1 : s.pi.symm ⟨b.val + 1, hb1⟩ ≠ jm := fun h => hne_a ((Equiv.symm_apply_eq s.pi).mp h)
                  have h2 : s.pi.symm ⟨b.val + 1, hb1⟩ ≠ jp := fun h => hne_b ((Equiv.symm_apply_eq s.pi).mp h)
                  have h1' : (s.pi.symm ⟨b.val + 1, hb1⟩).val ≠ j.val - 1 := fun h => h1 (Fin.ext h)
                  have h2' : (s.pi.symm ⟨b.val + 1, hb1⟩).val ≠ j.val := fun h => h2 (Fin.ext h)
                  have : (s.pi.symm ⟨b.val + 1, hb1⟩).val < j.val + 1 ↔
                      (s.pi.symm ⟨b.val + 1, hb1⟩).val < j.val - 1 := by omega
                  simp [this]
                omega
            have hm1 := s.hmono ⟨j.val - 1, by omega⟩ (show b ≤ ⟨b.val + 1, hb1⟩ from
              Fin.le_iff_val_le_val.mpr (by dsimp; omega))
            have hm2 := s.hmono ⟨j.val - 1, by omega⟩ (show (⟨b.val + 1, hb1⟩ : Fin n) ≤ v from
              Fin.le_iff_val_le_val.mpr (by dsimp; omega))
            change s.yVert ⟨j.val - 1, by omega⟩ b ≤ s.yVert ⟨j.val - 1, by omega⟩ ⟨b.val + 1, hb1⟩ at hm1
            change s.yVert ⟨j.val - 1, by omega⟩ ⟨b.val + 1, hb1⟩ ≤ s.yVert ⟨j.val - 1, by omega⟩ v at hm2
            rw [if_pos rfl, if_neg hvb]; omega
        · rw [if_neg hub]; split_ifs <;> omega
      · have hval : ∀ i : Fin n,
            s.y0 i + (if (pi'.symm i).val < t.val then 1 else 0) = s.yVert t i := by
          intro i
          rw [hps i]
          dsimp [KSimplex.yVert]
          congr 1
          have htj' : t.val ≠ j.val := fun h => htj (Fin.ext h)
          by_cases h1 : s.pi.symm i = jm
          · rw [h1, Equiv.swap_apply_left]; dsimp [jm, jp]
            have : j.val < t.val ↔ j.val - 1 < t.val := by omega
            simp [this]
          · by_cases h2 : s.pi.symm i = jp
            · rw [h2, Equiv.swap_apply_right]; dsimp [jm, jp]
              have : j.val - 1 < t.val ↔ j.val < t.val := by omega
              simp [this]
            · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
        dsimp only; rw [hval u, hval v]
        exact s.hmono t huv
    (⟨s.eps, s.y0, pi', hmono', s.hbound⟩, j)

/-- The unified interior face-flip map for `n ≥ 1`. -/
def flipFace {n N : ℕ} (hn : 0 < n) (s : KSimplex n N) (j : Fin (n + 1))
    (hnb : ¬ IsBoundaryFace s j) : KSimplex n N × Fin (n + 1) :=
  if hj0 : j.val = 0 then
    flipFaceZero hn s (by convert hnb; ext; exact hj0.symm)
  else if hjn : j.val = n then
    flipFaceLast hn s
  else
    flipFaceMid s j (by omega) (by omega)

lemma flipFace_congr {n N : ℕ} (hn : 0 < n) {s₁ s₂ : KSimplex n N} {j₁ j₂ : Fin (n + 1)}
    (h : (s₁, j₁) = (s₂, j₂)) (hnb₁ : ¬ IsBoundaryFace s₁ j₁) (hnb₂ : ¬ IsBoundaryFace s₂ j₂) :
    flipFace hn s₁ j₁ hnb₁ = flipFace hn s₂ j₂ hnb₂ := by
  rcases Prod.mk.inj h with ⟨rfl, rfl⟩; rfl

lemma flipFace_eq_zero {n N : ℕ} (hn : 0 < n) (s : KSimplex n N) (hnb : ¬ IsBoundaryFace s 0) :
    flipFace hn s 0 hnb = flipFaceZero hn s hnb := by
  unfold flipFace; rw [dif_pos (show (0 : Fin (n + 1)).val = 0 from rfl)]

lemma flipFace_eq_last {n N : ℕ} (hn : 0 < n) (s : KSimplex n N)
    (hnb : ¬ IsBoundaryFace s (Fin.last n)) :
    flipFace hn s (Fin.last n) hnb = flipFaceLast hn s := by
  unfold flipFace
  rw [dif_neg (show (Fin.last n).val ≠ 0 by simp; omega),
      dif_pos (show (Fin.last n).val = n by simp)]

lemma flipFace_eq_mid {n N : ℕ} (hn : 0 < n) (s : KSimplex n N) (j : Fin (n + 1))
    (hj0 : j.val ≠ 0) (hjn : j.val ≠ n) (hnb : ¬ IsBoundaryFace s j) :
    flipFace hn s j hnb = flipFaceMid s j (by omega) (by omega) := by
  unfold flipFace; rw [dif_neg hj0, dif_neg hjn]

/-! #### The Four Properties of `flipFace` -/

lemma flipFace_not_boundary {n N : ℕ} (hn : 0 < n) (s : KSimplex n N) (j : Fin (n + 1))
    (hnb : ¬ IsBoundaryFace s j) :
    ¬ IsBoundaryFace (flipFace hn s j hnb).1 (flipFace hn s j hnb).2 := by
  by_cases hj0 : j.val = 0
  · have : j = 0 := Fin.ext hj0; subst this
    rw [flipFace_eq_zero]; unfold flipFaceZero
    intro ⟨h0, _⟩; simp at h0; omega
  · by_cases hjn : j.val = n
    · have : j = Fin.last n := Fin.ext hjn; subst this
      rw [flipFace_eq_last]; dsimp only [flipFaceLast]
      split_ifs with hcond
      · intro ⟨h0, _⟩; simp at h0; omega
      · intro ⟨_, _, hpi0, hyN⟩
        dsimp at hpi0 hyN
        have hpi0' : s.pi ⟨n - 1, by omega⟩ = ⟨n - 1, by omega⟩ := by
          simpa [cycR] using hpi0
        rw [if_pos hpi0'.symm] at hyN
        have hb := s.hbound ⟨n - 1, by omega⟩
        have hpos : 0 < s.y0 (s.pi ⟨n - 1, by omega⟩) := by
          by_cases h0 : (s.pi ⟨n - 1, by omega⟩).val = 0
          · have : s.y0 (s.pi ⟨n - 1, by omega⟩) ≠ 0 := fun hz => hcond ⟨h0, hz⟩; omega
          · have := s.y0_pilast_gt hn (by omega); omega
        rw [hpi0'] at hpos hyN
        omega
    · rw [flipFace_eq_mid hn s j hj0 hjn hnb]
      dsimp only [flipFaceMid]
      split_ifs <;> (intro ⟨h0, _⟩; exact hj0 h0)

lemma flipFace_ne {n N : ℕ} (hn : 0 < n) (s : KSimplex n N) (j : Fin (n + 1))
    (hnb : ¬ IsBoundaryFace s j) :
    flipFace hn s j hnb ≠ (s, j) := by
  by_cases hj0 : j.val = 0
  · have : j = 0 := Fin.ext hj0; subst this
    rw [flipFace_eq_zero]; unfold flipFaceZero
    intro h; have h2 := congr_arg (fun p => p.2.val) h; simp at h2; omega
  · by_cases hjn : j.val = n
    · have : j = Fin.last n := Fin.ext hjn; subst this
      rw [flipFace_eq_last]; dsimp only [flipFaceLast]
      split_ifs with hcond
      · intro h; exact flipEps_ne s.eps _ (congr_arg (fun p => p.1.eps) h)
      · intro h; have h2 := congr_arg (fun p => p.2.val) h; simp at h2; omega
    · rw [flipFace_eq_mid hn s j hj0 hjn hnb]
      dsimp only [flipFaceMid]
      split_ifs with hcond
      · intro h; exact flipEps_ne s.eps _ (congr_arg (fun p => p.1.eps) h)
      · intro h
        have h1 := congr_arg (fun p => p.1.pi ⟨j.val - 1, by omega⟩) h
        dsimp at h1
        rw [Equiv.swap_apply_left] at h1
        have hinj := s.pi.injective h1
        have := congr_arg Fin.val hinj
        dsimp at this; omega

lemma flipFace_invol {n N : ℕ} (hn : 0 < n) (s : KSimplex n N) (j : Fin (n + 1))
    (hnb : ¬ IsBoundaryFace s j) :
    flipFace hn (flipFace hn s j hnb).1 (flipFace hn s j hnb).2
      (flipFace_not_boundary hn s j hnb) = (s, j) := by
  by_cases hj0 : j.val = 0
  · have hj_eq : j = 0 := Fin.ext hj0; subst hj_eq
    have hnb' := flipFace_not_boundary hn s 0 hnb
    have h1 : flipFace hn s 0 hnb = ((flipFaceZero hn s hnb).1, Fin.last n) := by
      rw [flipFace_eq_zero]; rfl
    have hnb1 : ¬ IsBoundaryFace (flipFaceZero hn s hnb).1 (Fin.last n) := by
      intro ⟨h0, _⟩; simp at h0; omega
    rw [flipFace_congr hn (s₁ := (flipFace hn s 0 hnb).1) (j₁ := (flipFace hn s 0 hnb).2) h1 _ hnb1, flipFace_eq_last]
    dsimp only [flipFaceZero, flipFaceLast]
    have hpi_last : ((cycR n).trans s.pi) ⟨n - 1, by omega⟩ = s.pi ⟨0, hn⟩ := by
      dsimp [cycR]; congr 1; ext; dsimp; split_ifs <;> omega
    have hy_a : s.yVert ⟨1, by omega⟩ (s.pi ⟨0, hn⟩) = s.y0 (s.pi ⟨0, hn⟩) + 1 := by
      simp [KSimplex.yVert]
    have hnot_cond : ¬ ((((cycR n).trans s.pi) ⟨n - 1, by omega⟩).val = 0 ∧
        s.yVert ⟨1, by omega⟩ (((cycR n).trans s.pi) ⟨n - 1, by omega⟩) = 0) := by
      rw [hpi_last, hy_a]; omega
    rw [dif_neg hnot_cond]
    refine Prod.ext (KSimplex.ext rfl ?_ ?_) rfl
    · ext i; dsimp only
      rw [hpi_last, hy_a]
      by_cases hia : i = s.pi ⟨0, hn⟩
      · rw [hia]; simp
      · rw [if_neg hia]
        simp only [KSimplex.yVert]
        have hne0 : (s.pi.symm i).val ≠ 0 := by
          intro h0; apply hia
          have : s.pi.symm i = ⟨0, hn⟩ := Fin.ext h0
          exact (Equiv.symm_apply_eq s.pi).mp this
        rw [if_neg (by omega), add_zero]
    · ext i; simp
  · by_cases hjn : j.val = n
    · have hj_eq : j = Fin.last n := Fin.ext hjn; subst hj_eq
      have hnb' := flipFace_not_boundary hn s (Fin.last n) hnb
      have h1 : flipFace hn s (Fin.last n) hnb = flipFaceLast hn s := flipFace_eq_last hn s hnb
      by_cases hcond : ((s.pi ⟨n - 1, by omega⟩).val = 0 ∧ s.y0 (s.pi ⟨n - 1, by omega⟩) = 0)
      · set s1 : KSimplex n N := ⟨flipEps s.eps (s.pi ⟨n - 1, by omega⟩), s.y0, s.pi, s.hmono, s.hbound⟩
        have h1' : flipFace hn s (Fin.last n) hnb = (s1, Fin.last n) := by
          rw [h1]; unfold flipFaceLast; rw [dif_pos hcond]
        have hnb1 : ¬ IsBoundaryFace s1 (Fin.last n) := by intro ⟨h0, _⟩; simp at h0; omega
        rw [flipFace_congr hn (s₁ := (flipFace hn s (Fin.last n) hnb).1) (j₁ := (flipFace hn s (Fin.last n) hnb).2) h1' _ hnb1, flipFace_eq_last]
        unfold flipFaceLast; dsimp only [s1]; rw [dif_pos hcond]
        exact Prod.ext (KSimplex.ext (flipEps_invol s.eps _) rfl rfl) rfl
      · set s1 := (flipFaceLast hn s).1
        have h1' : flipFace hn s (Fin.last n) hnb = (s1, 0) := by
          rw [h1]
          have h2 : (flipFaceLast hn s).2 = 0 := by unfold flipFaceLast; rw [dif_neg hcond]
          exact Prod.ext rfl h2
        have hnb1 : ¬ IsBoundaryFace s1 0 := by
          have := hnb'; rw [h1'] at this; exact this
        rw [flipFace_congr hn (s₁ := (flipFace hn s (Fin.last n) hnb).1) (j₁ := (flipFace hn s (Fin.last n) hnb).2) h1' _ hnb1, flipFace_eq_zero]
        dsimp only [flipFaceZero]
        have hpi_eq : s1.pi = (cycR n).symm.trans s.pi := by
          dsimp [s1]; unfold flipFaceLast; rw [dif_neg hcond]
        have heps_eq : s1.eps = s.eps := by
          dsimp [s1]; unfold flipFaceLast; rw [dif_neg hcond]
        have hy0_eq : s1.y0 =
            fun i => if i = s.pi ⟨n - 1, by omega⟩ then s.y0 (s.pi ⟨n - 1, by omega⟩) - 1 else s.y0 i := by
          dsimp [s1]; unfold flipFaceLast; rw [dif_neg hcond]
        have hpi_zero : ((cycR n).symm.trans s.pi) ⟨0, hn⟩ = s.pi ⟨n - 1, by omega⟩ := by
          dsimp [cycR]
        have hyb_pos : 0 < s.y0 (s.pi ⟨n - 1, by omega⟩) := by
          by_cases h0 : (s.pi ⟨n - 1, by omega⟩).val = 0
          · have : s.y0 (s.pi ⟨n - 1, by omega⟩) ≠ 0 := fun hz => hcond ⟨h0, hz⟩; omega
          · have := s.y0_pilast_gt hn (by omega); omega
        refine Prod.ext (KSimplex.ext heps_eq ?_ ?_) rfl
        · ext i; dsimp only
          simp only [KSimplex.yVert, hy0_eq, hpi_eq]
          by_cases hib : i = s.pi ⟨n - 1, by omega⟩
          · rw [hib, if_pos rfl]
            have hsymm : (((cycR n).symm.trans s.pi).symm (s.pi ⟨n - 1, by omega⟩)).val = 0 := by
              have h1 : ((cycR n).symm.trans s.pi).symm (s.pi ⟨n - 1, by omega⟩) =
                  cycR n ⟨n - 1, by omega⟩ := by
                simp
              rw [h1]; dsimp [cycR]; split_ifs <;> omega
            rw [hsymm, if_pos (by omega)]; omega
          · have hne0 : (((cycR n).symm.trans s.pi).symm i).val ≠ 0 := by
              intro h0; apply hib
              have : ((cycR n).symm.trans s.pi).symm i = ⟨0, hn⟩ := Fin.ext h0
              have := (Equiv.symm_apply_eq _).mp this
              rwa [hpi_zero] at this
            rw [if_neg hib, if_neg (by omega), add_zero]
        · ext i; dsimp only; rw [hpi_eq]; simp
    · -- 0 < j < n
      have hnb' := flipFace_not_boundary hn s j hnb
      set s1 := (flipFaceMid s j (by omega) (by omega)).1
      have h1' : flipFace hn s j hnb = (s1, j) := by
        rw [flipFace_eq_mid hn s j hj0 hjn hnb]
        have h2 : (flipFaceMid s j (by omega) (by omega)).2 = j := by
          unfold flipFaceMid; split_ifs <;> rfl
        exact Prod.ext rfl h2
      have hnb1 : ¬ IsBoundaryFace s1 j := by intro ⟨h0, _⟩; exact hj0 h0
      rw [flipFace_congr hn (s₁ := (flipFace hn s j hnb).1) (j₁ := (flipFace hn s j hnb).2) h1' _ hnb1, flipFace_eq_mid hn s1 j hj0 hjn hnb1]
      set jm : Fin n := ⟨j.val - 1, by omega⟩
      set jp : Fin n := ⟨j.val, by omega⟩
      set a := s.pi jm
      set b := s.pi jp
      by_cases hcond : (b.val + 1 = a.val ∧
          s.yVert ⟨j.val - 1, by omega⟩ b = s.yVert ⟨j.val - 1, by omega⟩ a)
      · have hs1 : s1 = ⟨flipEps s.eps a, s.y0, s.pi, s.hmono, s.hbound⟩ := by
          dsimp [s1]; unfold flipFaceMid; rw [dif_pos hcond]
        have hcond1 : ((s1.pi jp).val + 1 = (s1.pi jm).val ∧
            s1.yVert ⟨j.val - 1, by omega⟩ (s1.pi jp) = s1.yVert ⟨j.val - 1, by omega⟩ (s1.pi jm)) := by
          rw [hs1]; exact hcond
        unfold flipFaceMid; rw [dif_pos hcond1]
        refine Prod.ext (KSimplex.ext ?_ ?_ ?_) rfl
        · dsimp only; rw [hs1]; exact flipEps_invol s.eps a
        · dsimp only; rw [hs1]
        · dsimp only; rw [hs1]
      · set pi' := (Equiv.swap jm jp).trans s.pi
        have hmid_eps : s1.eps = s.eps := by dsimp [s1]; unfold flipFaceMid; rw [dif_neg hcond]
        have hmid_y0 : s1.y0 = s.y0 := by dsimp [s1]; unfold flipFaceMid; rw [dif_neg hcond]
        have hmid_pi : s1.pi = pi' := by dsimp [s1]; unfold flipFaceMid; rw [dif_neg hcond]
        have hpi'_jm : pi' jm = b := by simp [pi', b]
        have hpi'_jp : pi' jp = a := by simp [pi', a]
        have hy_same : ∀ i : Fin n,
            s1.yVert ⟨j.val - 1, by omega⟩ i = s.yVert ⟨j.val - 1, by omega⟩ i := by
          intro i
          simp only [KSimplex.yVert, hmid_y0, hmid_pi]
          congr 1
          change (if (Equiv.swap jm jp (s.pi.symm i)).val < j.val - 1 then 1 else 0) = _
          by_cases h1' : s.pi.symm i = jm
          · rw [h1', Equiv.swap_apply_left]; dsimp [jm, jp]
            rw [if_neg (by omega), if_neg (by omega)]
          · by_cases h2' : s.pi.symm i = jp
            · rw [h2', Equiv.swap_apply_right]; dsimp [jm, jp]
              rw [if_neg (by omega), if_neg (by omega)]
            · rw [Equiv.swap_apply_of_ne_of_ne h1' h2']
        have hnot_cond' : ¬ (a.val + 1 = b.val ∧
            s.yVert ⟨j.val - 1, by omega⟩ a = s.yVert ⟨j.val - 1, by omega⟩ b) := by
          rintro ⟨hab, heq⟩
          have hm := s.hmono j (show a ≤ b from Fin.le_iff_val_le_val.mpr (by omega))
          have hja : s.yVert j a = s.yVert ⟨j.val - 1, by omega⟩ a + 1 := by
            simp only [KSimplex.yVert]
            have : (s.pi.symm a).val = j.val - 1 := by simp [a, jm]
            rw [this, if_pos (by omega), if_neg (by omega)]
          have hjb : s.yVert j b = s.yVert ⟨j.val - 1, by omega⟩ b := by
            simp only [KSimplex.yVert]
            have : (s.pi.symm b).val = j.val := by simp [b, jp]
            rw [this, if_neg (by omega), if_neg (by omega)]
          change s.yVert j a ≤ s.yVert j b at hm
          omega
        have hnot_cond'' : ¬ ((s1.pi jp).val + 1 = (s1.pi jm).val ∧
            s1.yVert ⟨j.val - 1, by omega⟩ (s1.pi jp) = s1.yVert ⟨j.val - 1, by omega⟩ (s1.pi jm)) := by
          rw [hy_same, hy_same, hmid_pi, hpi'_jm, hpi'_jp]
          exact hnot_cond'
        unfold flipFaceMid
        rw [dif_neg hnot_cond'']
        refine Prod.ext (KSimplex.ext hmid_eps hmid_y0 ?_) rfl
        dsimp only; rw [hmid_pi]; ext i; simp [pi', jm, jp]

/-- The vertex set of the `(n-1)`-face `(s, j)` is preserved by `flipFace`. -/
lemma flipFace_face_eq {n N : ℕ} (hn : 0 < n) (s : KSimplex n N) (j : Fin (n + 1))
    (hnb : ¬ IsBoundaryFace s j) :
    (Finset.univ.erase (flipFace hn s j hnb).2).image (flipFace hn s j hnb).1.vert =
      (Finset.univ.erase j).image s.vert := by
  by_cases hj0 : j.val = 0
  · have hj_eq : j = 0 := Fin.ext hj0; subst hj_eq
    rw [flipFace_eq_zero]; dsimp only [flipFaceZero]
    ext v
    simp only [mem_image, mem_erase, mem_univ, and_true]
    have hy_step : ∀ (t : Fin (n + 1)) (htn : t.val < n),
        (fun i => s.yVert ⟨1, by omega⟩ i + if (((cycR n).trans s.pi).symm i).val < t.val then 1 else 0) =
        s.yVert ⟨t.val + 1, by omega⟩ := by
      intro t htn
      ext i
      dsimp only [KSimplex.yVert]
      have hps : (((cycR n).trans s.pi).symm i).val =
          if (s.pi.symm i).val = 0 then n - 1 else (s.pi.symm i).val - 1 :=
        cycR_symm_apply_val n (s.pi.symm i)
      rw [hps]
      by_cases h0 : (s.pi.symm i).val = 0
      · rw [h0, if_pos rfl, if_pos (by omega), if_neg (by omega), if_pos (by omega)]
      · rw [if_neg h0, if_neg (by omega), add_zero]
        have : (s.pi.symm i).val - 1 < t.val ↔ (s.pi.symm i).val < t.val + 1 := by omega
        simp [this]
    constructor
    · rintro ⟨t, ht, rfl⟩
      have htn : t.val < n := by
        have := t.isLt; have hne : t.val ≠ n := fun h => ht (Fin.ext h); omega
      refine ⟨⟨t.val + 1, by omega⟩, by intro h; have := congr_arg Fin.val h; dsimp at this; omega, ?_⟩
      simp only [KSimplex.vert]
      exact congr_arg (yToV s.eps) (hy_step t htn).symm
    · rintro ⟨t, ht, rfl⟩
      have ht0 : 0 < t.val := by by_contra h; apply ht; ext; dsimp; omega
      have htm : t.val - 1 < n := by have := t.isLt; omega
      refine ⟨⟨t.val - 1, by omega⟩, by intro h; have := congr_arg Fin.val h; simp at this; omega, ?_⟩
      simp only [KSimplex.vert]
      have hstep := hy_step ⟨t.val - 1, by omega⟩ htm
      have hteq : (⟨t.val - 1 + 1, by omega⟩ : Fin (n + 1)) = t := Fin.ext (by dsimp; omega)
      rw [hteq] at hstep
      exact congr_arg (yToV s.eps) hstep
  · by_cases hjn : j.val = n
    · have hj_eq : j = Fin.last n := Fin.ext hjn; subst hj_eq
      rw [flipFace_eq_last]
      by_cases hcond : ((s.pi ⟨n - 1, by omega⟩).val = 0 ∧ s.y0 (s.pi ⟨n - 1, by omega⟩) = 0)
      · dsimp only [flipFaceLast]; rw [dif_pos hcond]
        ext v
        simp only [mem_image, mem_erase, mem_univ, and_true]
        have hv_eq : ∀ t : Fin (n + 1), t ≠ Fin.last n →
            yToV (flipEps s.eps (s.pi ⟨n - 1, by omega⟩)) (s.yVert t) = s.vert t := by
          intro t ht
          apply yToV_flipEps_eq
          rw [dif_pos hcond.1]
          dsimp [KSimplex.yVert]
          have hlast : (s.pi.symm (s.pi ⟨n - 1, by omega⟩)).val = n - 1 := by simp
          have htn : t.val < n := by
            have := t.isLt; have hne : t.val ≠ n := fun h => ht (Fin.ext h); omega
          rw [hlast, if_neg (by omega), hcond.2]
        constructor
        · rintro ⟨t, ht, rfl⟩; exact ⟨t, ht, (hv_eq t ht).symm⟩
        · rintro ⟨t, ht, rfl⟩; exact ⟨t, ht, hv_eq t ht⟩
      · dsimp only [flipFaceLast]; rw [dif_neg hcond]
        ext v
        simp only [mem_image, mem_erase, mem_univ, and_true]
        have hyb_pos : 0 < s.y0 (s.pi ⟨n - 1, by omega⟩) := by
          by_cases h0 : (s.pi ⟨n - 1, by omega⟩).val = 0
          · have : s.y0 (s.pi ⟨n - 1, by omega⟩) ≠ 0 := fun hz => hcond ⟨h0, hz⟩; omega
          · have := s.y0_pilast_gt hn (by omega); omega
        have hy_step : ∀ t : Fin (n + 1), 0 < t.val →
            (fun i => (if i = s.pi ⟨n - 1, by omega⟩ then s.y0 (s.pi ⟨n - 1, by omega⟩) - 1 else s.y0 i) +
              if (((cycR n).symm.trans s.pi).symm i).val < t.val then 1 else 0) =
            s.yVert ⟨t.val - 1, by omega⟩ := by
          intro t ht0
          ext i
          dsimp only [KSimplex.yVert]
          have hps : (((cycR n).symm.trans s.pi).symm i).val =
              if (s.pi.symm i).val + 1 < n then (s.pi.symm i).val + 1 else 0 :=
            cycR_apply_val n (s.pi.symm i)
          rw [hps]
          by_cases hib : i = s.pi ⟨n - 1, by omega⟩
          · rw [hib]
            have hlast : (s.pi.symm (s.pi ⟨n - 1, by omega⟩)).val = n - 1 := by simp
            have hnotlt : ¬ (n - 1 + 1 < n) := by omega
            have hnotlt2 : ¬ (n - 1 < t.val - 1) := by have := t.isLt; omega
            rw [if_pos rfl, hlast, if_neg hnotlt, if_pos ht0, if_neg hnotlt2]; omega
          · have hlt : (s.pi.symm i).val + 1 < n := by
              have hne : s.pi.symm i ≠ ⟨n - 1, by omega⟩ := fun h => hib ((Equiv.symm_apply_eq s.pi).mp h)
              have := (s.pi.symm i).isLt
              have hne' : (s.pi.symm i).val ≠ n - 1 := fun h => hne (Fin.ext h)
              omega
            rw [if_neg hib, if_pos hlt]
            have : (s.pi.symm i).val + 1 < t.val ↔ (s.pi.symm i).val < t.val - 1 := by omega
            simp [this]
        constructor
        · rintro ⟨t, ht, rfl⟩
          have ht0 : 0 < t.val := by by_contra h; apply ht; ext; dsimp; omega
          refine ⟨⟨t.val - 1, by omega⟩, by intro h; have := congr_arg Fin.val h; simp at this; omega, ?_⟩
          simp only [KSimplex.vert]
          exact congr_arg (yToV s.eps) (hy_step t ht0).symm
        · rintro ⟨t, ht, rfl⟩
          have htn : t.val < n := by
            have := t.isLt; have hne : t.val ≠ n := fun h => ht (Fin.ext h); omega
          refine ⟨⟨t.val + 1, by omega⟩, by intro h; have := congr_arg Fin.val h; dsimp at this; omega, ?_⟩
          simp only [KSimplex.vert]
          have hstep := hy_step ⟨t.val + 1, by omega⟩ (by dsimp; omega)
          have hteq : (⟨t.val + 1 - 1, by omega⟩ : Fin (n + 1)) = t := Fin.ext (by simp)
          rw [hteq] at hstep
          exact congr_arg (yToV s.eps) hstep
    · -- 0 < j < n
      rw [flipFace_eq_mid hn s j hj0 hjn hnb]
      set jm : Fin n := ⟨j.val - 1, by omega⟩
      set jp : Fin n := ⟨j.val, by omega⟩
      by_cases hcond : ((s.pi jp).val + 1 = (s.pi jm).val ∧
          s.yVert ⟨j.val - 1, by omega⟩ (s.pi jp) = s.yVert ⟨j.val - 1, by omega⟩ (s.pi jm))
      · dsimp only [flipFaceMid]; rw [dif_pos hcond]
        ext v
        simp only [mem_image, mem_erase, mem_univ, and_true]
        have hv_eq : ∀ t : Fin (n + 1), t ≠ j → yToV (flipEps s.eps (s.pi jm)) (s.yVert t) = s.vert t := by
          intro t ht
          apply yToV_flipEps_eq
          have ha_pos : (s.pi jm).val ≠ 0 := by omega
          rw [dif_neg ha_pos]
          have hb_eq : (⟨(s.pi jm).val - 1, by omega⟩ : Fin n) = s.pi jp := Fin.ext (by dsimp; omega)
          rw [hb_eq]
          have htj : t.val ≠ j.val := fun h => ht (Fin.ext h)
          have h_a : (s.pi.symm (s.pi jm)).val = j.val - 1 := by simp [jm]
          have h_b : (s.pi.symm (s.pi jp)).val = j.val := by simp [jp]
          have hcond2 := hcond.2
          simp only [KSimplex.yVert] at hcond2 ⊢
          rw [h_a, h_b] at hcond2 ⊢
          by_cases hlt : t.val < j.val
          · rw [if_neg (by omega), if_neg (by omega)]
            rw [if_neg (by omega), if_neg (by omega)] at hcond2
            exact hcond2.symm
          · rw [if_pos (by omega), if_pos (by omega)]
            rw [if_neg (by omega), if_neg (by omega)] at hcond2
            omega
        constructor
        · rintro ⟨t, ht, rfl⟩; exact ⟨t, ht, (hv_eq t ht).symm⟩
        · rintro ⟨t, ht, rfl⟩; exact ⟨t, ht, hv_eq t ht⟩
      · dsimp only [flipFaceMid]; rw [dif_neg hcond]
        ext v
        simp only [mem_image, mem_erase, mem_univ, and_true]
        have hv_eq : ∀ t : Fin (n + 1), t ≠ j →
            yToV s.eps (fun i => s.y0 i + if (((Equiv.swap jm jp).trans s.pi).symm i).val < t.val then 1 else 0) =
              s.vert t := by
          intro t ht
          simp only [KSimplex.vert]
          congr 1; ext i
          dsimp only [KSimplex.yVert]
          congr 1
          have htj : t.val ≠ j.val := fun h => ht (Fin.ext h)
          change (if (Equiv.swap jm jp (s.pi.symm i)).val < t.val then 1 else 0) = _
          by_cases h1 : s.pi.symm i = jm
          · rw [h1, Equiv.swap_apply_left]; dsimp [jm, jp]
            have : j.val < t.val ↔ j.val - 1 < t.val := by omega
            simp [this]
          · by_cases h2 : s.pi.symm i = jp
            · rw [h2, Equiv.swap_apply_right]; dsimp [jm, jp]
              have : j.val - 1 < t.val ↔ j.val < t.val := by omega
              simp [this]
            · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
        constructor
        · rintro ⟨t, ht, rfl⟩; exact ⟨t, ht, (hv_eq t ht).symm⟩
        · rintro ⟨t, ht, rfl⟩; exact ⟨t, ht, hv_eq t ht⟩





open Finset

/-! ### Part 1B-1: Alternating Label Sets and the Face Parity Lemma -/

def IsPosAltSet (k : ℕ) (S : Finset ℤ) : Prop :=
  ∃ a : Fin k → ℕ, StrictMono a ∧ (∀ i, 0 < a i) ∧
    S = Finset.univ.image (fun i : Fin k => ((-1 : ℤ) ^ i.val) * (a i : ℤ))

def IsNegAltSet (k : ℕ) (S : Finset ℤ) : Prop :=
  IsPosAltSet k (S.image Neg.neg)

def IsAltSet (k : ℕ) (S : Finset ℤ) : Prop :=
  IsPosAltSet k S ∨ IsNegAltSet k S

lemma alt_val_injective {k : ℕ} {a : Fin k → ℕ} (ha : StrictMono a) :
    Function.Injective (fun i : Fin k => ((-1 : ℤ) ^ i.val) * (a i : ℤ)) := by
  intro i j hij
  have habs : (((-1 : ℤ) ^ i.val) * (a i : ℤ)).natAbs = (((-1 : ℤ) ^ j.val) * (a j : ℤ)).natAbs :=
    congr_arg Int.natAbs hij
  simp [Int.natAbs_mul] at habs
  exact ha.injective habs

lemma isPosAltSet_card {k : ℕ} {S : Finset ℤ} (h : IsPosAltSet k S) : S.card = k := by
  rcases h with ⟨a, ha, _, rfl⟩
  rw [card_image_of_injective _ (alt_val_injective ha), card_univ, Fintype.card_fin]

lemma isPosAltSet_disjoint_isNegAltSet {k : ℕ} (hk : 0 < k) {S : Finset ℤ}
    (hp : IsPosAltSet k S) (hn : IsNegAltSet k S) : False := by
  rcases hp with ⟨a, ha, ha_pos, hSa⟩
  rcases hn with ⟨b, hb, hb_pos, hSb⟩
  have hmem_a : (a ⟨0, hk⟩ : ℤ) ∈ S := by
    rw [hSa]; exact mem_image.mpr ⟨⟨0, hk⟩, mem_univ _, by simp⟩
  have hmem_b : -(b ⟨0, hk⟩ : ℤ) ∈ S := by
    have : (b ⟨0, hk⟩ : ℤ) ∈ S.image Neg.neg := by
      rw [hSb]; exact mem_image.mpr ⟨⟨0, hk⟩, mem_univ _, by simp⟩
    rcases mem_image.mp this with ⟨y, hy, hyb⟩
    have : y = -(b ⟨0, hk⟩ : ℤ) := by omega
    rwa [← this]
  -- Find b_0 in a-representation and a_0 in b-representation
  rw [hSa] at hmem_b
  rcases mem_image.mp hmem_b with ⟨i, _, hi⟩
  have h1 : a ⟨0, hk⟩ ≤ b ⟨0, hk⟩ := by
    have habs := congr_arg Int.natAbs hi
    simp [Int.natAbs_mul] at habs
    have hle : a ⟨0, hk⟩ ≤ a i := ha.monotone (Fin.le_iff_val_le_val.mpr (Nat.zero_le _))
    omega
  have hmem_a' : -(a ⟨0, hk⟩ : ℤ) ∈ S.image Neg.neg := mem_image.mpr ⟨_, hmem_a, rfl⟩
  rw [hSb] at hmem_a'
  rcases mem_image.mp hmem_a' with ⟨j, _, hj⟩
  have h2 : b ⟨0, hk⟩ ≤ a ⟨0, hk⟩ := by
    have habs := congr_arg Int.natAbs hj
    simp [Int.natAbs_mul] at habs
    have hle : b ⟨0, hk⟩ ≤ b j := hb.monotone (Fin.le_iff_val_le_val.mpr (Nat.zero_le _))
    omega
  have hab : a ⟨0, hk⟩ = b ⟨0, hk⟩ := le_antisymm h1 h2
  have hi0 : i = ⟨0, hk⟩ := by
    have habs := congr_arg Int.natAbs hi
    simp [Int.natAbs_mul] at habs
    exact ha.injective (by omega)
  subst hi0
  simp at hi
  have := ha_pos ⟨0, hk⟩
  omega

/-- Key characterization: a finite set `S : Finset ℤ` of size `k` with no `0` and no `{x, -x}`
is `IsPosAltSet k S` iff when sorted by `natAbs` the signs alternate starting with `+`.
Equivalently, we can prove the exact Face Parity Lemma directly! -/
lemma sign_pow_pos_iff (m : ℕ) (a : ℕ) (ha : 0 < a) :
    0 < ((-1 : ℤ) ^ m) * (a : ℤ) ↔ Even m := by
  rcases Nat.even_or_odd m with hm | hm
  · rw [hm.neg_one_pow]; simp [ha, hm]
  · rw [hm.neg_one_pow]
    have hnot : ¬ Even m := Nat.not_even_iff_odd.mpr hm
    simp [hnot]

lemma sign_pow_neg_iff (m : ℕ) (a : ℕ) (ha : 0 < a) :
    ((-1 : ℤ) ^ m) * (a : ℤ) < 0 ↔ Odd m := by
  rcases Nat.even_or_odd m with hm | hm
  · rw [hm.neg_one_pow]
    have hnot : ¬ Odd m := Nat.not_odd_iff_even.mpr hm
    simp [hnot]
  · rw [hm.neg_one_pow]; simp [ha, hm]

/-- In a `PosAlt` set of size `k`, two consecutive elements in the `natAbs` order have opposite signs,
and the minimum element is positive. Conversely, any `k`-element image of a strictly-increasing-`natAbs`
sequence whose signs alternate starting positive is `IsPosAltSet k`. -/
lemma isPosAltSet_iff_exists_seq (k : ℕ) (S : Finset ℤ) :
    IsPosAltSet k S ↔
      ∃ g : Fin k → ℤ, StrictMono (fun i => (g i).natAbs) ∧ (∀ i, g i ≠ 0) ∧
        (∀ i, 0 < g i ↔ Even i.val) ∧ S = Finset.univ.image g := by
  constructor
  · rintro ⟨a, ha, ha_pos, rfl⟩
    refine ⟨fun i => ((-1 : ℤ) ^ i.val) * (a i : ℤ), ?_, ?_, ?_, rfl⟩
    · intro i j hij
      simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_neg, Int.natAbs_one, one_pow, one_mul,
        Int.natAbs_natCast]
      exact ha hij
    · intro i
      have h1 : (-1 : ℤ) ^ i.val ≠ 0 := pow_ne_zero _ (by norm_num)
      have h2 : (a i : ℤ) ≠ 0 := by have := ha_pos i; omega
      exact mul_ne_zero h1 h2
    · intro i; exact sign_pow_pos_iff i.val (a i) (ha_pos i)
  · rintro ⟨g, hg, hne, hsign, rfl⟩
    refine ⟨fun i => (g i).natAbs, hg, fun i => Int.natAbs_pos.mpr (hne i), ?_⟩
    congr 1; ext i
    by_cases he : Even i.val
    · have hpos : 0 < g i := (hsign i).mpr he
      rw [he.neg_one_pow, one_mul, Int.natAbs_of_nonneg (le_of_lt hpos)]
    · have hodd : Odd i.val := Nat.not_even_iff_odd.mp he
      have hneg : g i < 0 := lt_of_le_of_ne (not_lt.mp ((hsign i).not.mpr he)) (hne i)
      rw [hodd.neg_one_pow, neg_one_mul]; dsimp only; omega

lemma isNegAltSet_iff_exists_seq (k : ℕ) (S : Finset ℤ) :
    IsNegAltSet k S ↔
      ∃ g : Fin k → ℤ, StrictMono (fun i => (g i).natAbs) ∧ (∀ i, g i ≠ 0) ∧
        (∀ i, 0 < g i ↔ Odd i.val) ∧ S = Finset.univ.image g := by
  unfold IsNegAltSet
  rw [isPosAltSet_iff_exists_seq]
  constructor
  · rintro ⟨g, hg, hne, hsign, hS⟩
    refine ⟨fun i => -g i, ?_, ?_, ?_, ?_⟩
    · intro i j hij; simpa using hg hij
    · intro i; simp [hne i]
    · intro i
      have := hsign i
      have hne' := hne i
      rw [Nat.not_even_iff_odd.symm]
      constructor
      · intro hpos hev; dsimp only at hpos; have := this.mpr hev; omega
      · intro hnot
        have hle : g i ≤ 0 := not_lt.mp (fun h => hnot (this.mp h))
        dsimp only; omega
    · ext x
      simp only [mem_image, mem_univ, true_and]
      have hmem : -x ∈ S.image Neg.neg ↔ x ∈ S := by
        simp only [mem_image]
        constructor
        · rintro ⟨y, hy, h⟩
          have hyx : y = x := by omega
          rw [← hyx]; exact hy
        · intro hx; exact ⟨x, hx, rfl⟩
      rw [← hmem, hS]
      simp only [mem_image, mem_univ, true_and]
      exact ⟨fun ⟨i, hi⟩ => ⟨i, by omega⟩, fun ⟨i, hi⟩ => ⟨i, by omega⟩⟩
  · rintro ⟨g, hg, hne, hsign, rfl⟩
    refine ⟨fun i => -g i, ?_, ?_, ?_, ?_⟩
    · intro i j hij; simpa using hg hij
    · intro i; simp [hne i]
    · intro i
      have := hsign i
      have hne' := hne i
      rw [Nat.not_even_iff_odd.symm] at this
      constructor
      · intro hpos; dsimp only at hpos; by_contra hnot; have := this.mpr hnot; omega
      · intro hev
        have hle : g i ≤ 0 := not_lt.mp (fun h => (this.mp h) hev)
        dsimp only; omega
    · ext x; simp [mem_image]

/-- Helper: inserting a single element `x` into a sorted sequence `g : Fin k → ℤ` (with `x.natAbs`
distinct from all `(g i).natAbs`) at its unique position `p : Fin (k + 1)`. -/
def insertAt {k : ℕ} (g : Fin k → ℤ) (p : Fin (k + 1)) (x : ℤ) : Fin (k + 1) → ℤ :=
  fun i =>
    if h1 : i.val < p.val then g ⟨i.val, by omega⟩
    else if h2 : i.val = p.val then x
    else g ⟨i.val - 1, by omega⟩

lemma image_insertAt {k : ℕ} (g : Fin k → ℤ) (p : Fin (k + 1)) (x : ℤ) :
    Finset.univ.image (insertAt g p x) = insert x (Finset.univ.image g) := by
  ext y
  simp only [mem_image, mem_univ, true_and, mem_insert]
  constructor
  · rintro ⟨i, rfl⟩
    unfold insertAt
    split_ifs with h1 h2
    · exact Or.inr ⟨⟨i.val, by omega⟩, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨⟨i.val - 1, by omega⟩, rfl⟩
  · rintro (rfl | ⟨j, rfl⟩)
    · refine ⟨p, ?_⟩; unfold insertAt; simp
    · by_cases hjp : j.val < p.val
      · refine ⟨⟨j.val, by omega⟩, ?_⟩; unfold insertAt; simp [hjp]
      · refine ⟨⟨j.val + 1, by omega⟩, ?_⟩
        unfold insertAt
        rw [dif_neg (by dsimp; omega), dif_neg (by dsimp; omega)]
        simp

/-- Removing element `m : Fin (k + 1)` from `h : Fin (k + 1) → ℤ`. -/
def deleteAt {k : ℕ} (h : Fin (k + 1) → ℤ) (m : Fin (k + 1)) : Fin k → ℤ :=
  fun i => if i.val < m.val then h ⟨i.val, by omega⟩ else h ⟨i.val + 1, by omega⟩

lemma deleteAt_strictMono {k : ℕ} {h : Fin (k + 1) → ℤ}
    (hh : StrictMono (fun i => (h i).natAbs)) (m : Fin (k + 1)) :
    StrictMono (fun i => (deleteAt h m i).natAbs) := by
  intro i j hij
  dsimp only [deleteAt]
  split_ifs with h1 h2 h3
  · exact hh (Fin.mk_lt_mk.mpr hij)
  · exact hh (Fin.mk_lt_mk.mpr (by omega))
  · omega
  · exact hh (Fin.mk_lt_mk.mpr (by omega))

lemma image_deleteAt {k : ℕ} {h : Fin (k + 1) → ℤ}
    (_hh : Function.Injective h) (m : Fin (k + 1)) :
    Finset.univ.image (deleteAt h m) = (Finset.univ.erase m).image h := by
  ext y
  simp only [mem_image, mem_univ, true_and, mem_erase]
  constructor
  · rintro ⟨i, rfl⟩
    unfold deleteAt
    split_ifs with h1
    · exact ⟨⟨i.val, by omega⟩, ⟨by intro heq; have := congr_arg Fin.val heq; dsimp at this; omega, trivial⟩, rfl⟩
    · exact ⟨⟨i.val + 1, by omega⟩, ⟨by intro heq; have := congr_arg Fin.val heq; dsimp at this; omega, trivial⟩, rfl⟩
  · rintro ⟨j, ⟨hjm, _⟩, rfl⟩
    have hjm' : j.val ≠ m.val := fun heq => hjm (Fin.ext heq)
    by_cases hlt : j.val < m.val
    · refine ⟨⟨j.val, by omega⟩, ?_⟩; unfold deleteAt; simp [hlt]
    · refine ⟨⟨j.val - 1, by omega⟩, ?_⟩
      unfold deleteAt
      rw [if_neg (by dsimp; omega)]
      congr 1; ext; dsimp; omega

/-- Uniqueness of the strictly-increasing-`natAbs` representation of a `Finset ℤ`. -/
lemma eq_of_image_eq_strictMono {k : ℕ} {g₁ g₂ : Fin k → ℤ}
    (h1 : StrictMono (fun i => (g₁ i).natAbs))
    (h2 : StrictMono (fun i => (g₂ i).natAbs))
    (him : Finset.univ.image g₁ = Finset.univ.image g₂) : g₁ = g₂ := by
  -- First show `fun i => (g₁ i).natAbs = fun i => (g₂ i).natAbs`
  have habs_im : Finset.univ.image (fun i => (g₁ i).natAbs) = Finset.univ.image (fun i => (g₂ i).natAbs) := by
    ext m
    simp only [mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩
      have : g₁ i ∈ Finset.univ.image g₂ := by rw [← him]; exact mem_image_of_mem _ (mem_univ _)
      rcases mem_image.mp this with ⟨j, _, hj⟩
      exact ⟨j, congr_arg Int.natAbs hj⟩
    · rintro ⟨j, rfl⟩
      have : g₂ j ∈ Finset.univ.image g₁ := by rw [him]; exact mem_image_of_mem _ (mem_univ _)
      rcases mem_image.mp this with ⟨i, _, hi⟩
      exact ⟨i, congr_arg Int.natAbs hi⟩
  have habs_eq : ∀ i, (g₁ i).natAbs = (g₂ i).natAbs := by
    intro i
    -- Both `g₁ ·.natAbs` and `g₂ ·.natAbs` are order embeddings into the same finset
    let e1 : Fin k ↪o ℕ := OrderEmbedding.ofStrictMono (fun i => (g₁ i).natAbs) h1
    let e2 : Fin k ↪o ℕ := OrderEmbedding.ofStrictMono (fun i => (g₂ i).natAbs) h2
    have hrange : Set.range e1 = Set.range e2 := by
      ext m
      have := Finset.ext_iff.mp habs_im m
      simpa [e1, e2, mem_image] using this
    -- Use strong induction on i.val
    suffices ∀ m (hm : m < k), (g₁ ⟨m, hm⟩).natAbs = (g₂ ⟨m, hm⟩).natAbs from this i.val i.isLt
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro hm
      have hmem1 : (g₁ ⟨m, hm⟩).natAbs ∈ Finset.univ.image (fun j => (g₂ j).natAbs) := by
        rw [← habs_im]; exact mem_image_of_mem _ (mem_univ _)
      rcases mem_image.mp hmem1 with ⟨j, _, hj⟩
      have hmem2 : (g₂ ⟨m, hm⟩).natAbs ∈ Finset.univ.image (fun i => (g₁ i).natAbs) := by
        rw [habs_im]; exact mem_image_of_mem _ (mem_univ _)
      rcases mem_image.mp hmem2 with ⟨l, _, hl⟩
      have hj_ge : m ≤ j.val := by
        by_contra hlt
        push Not at hlt
        have heq := ih j.val hlt j.isLt; have hj_eta : (⟨j.val, j.isLt⟩ : Fin k) = j := rfl; rw [hj_eta] at heq
        have hlt1 : (g₁ j).natAbs < (g₁ ⟨m, hm⟩).natAbs := h1 (Fin.mk_lt_mk.mpr hlt)
        omega
      have hl_ge : m ≤ l.val := by
        by_contra hlt
        push Not at hlt
        have heq := ih l.val hlt l.isLt; have hl_eta : (⟨l.val, l.isLt⟩ : Fin k) = l := rfl; rw [hl_eta] at heq
        have hlt2 : (g₂ l).natAbs < (g₂ ⟨m, hm⟩).natAbs := h2 (Fin.mk_lt_mk.mpr hlt)
        omega
      have hle1 : (g₂ ⟨m, hm⟩).natAbs ≤ (g₁ ⟨m, hm⟩).natAbs := by
        rw [← hj]; exact h2.monotone (Fin.le_iff_val_le_val.mpr hj_ge)
      have hle2 : (g₁ ⟨m, hm⟩).natAbs ≤ (g₂ ⟨m, hm⟩).natAbs := by
        rw [← hl]; exact h1.monotone (Fin.le_iff_val_le_val.mpr hl_ge)
      omega
  ext i
  have hmem : g₁ i ∈ Finset.univ.image g₂ := by rw [← him]; exact mem_image_of_mem _ (mem_univ _)
  rcases mem_image.mp hmem with ⟨j, _, hj⟩
  have hij : j = i := by
    have : (g₂ j).natAbs = (g₂ i).natAbs := by rw [hj, habs_eq i]
    exact h2.injective this
  subst hij; exact hj.symm

/-- For a strictly-increasing-`natAbs` sequence `h : Fin (n + 1) → ℤ` with no zeros:
`deleteAt h m` is `PosAlt` iff `∀ i : Fin n, 0 < deleteAt h m i ↔ Even i.val`. -/
lemma isPosAltSet_deleteAt_iff {n : ℕ} {h : Fin (n + 1) → ℤ}
    (hh : StrictMono (fun i => (h i).natAbs)) (hne : ∀ i, h i ≠ 0) (m : Fin (n + 1)) :
    IsPosAltSet n ((Finset.univ.erase m).image h) ↔
      ∀ i : Fin n, 0 < deleteAt h m i ↔ Even i.val := by
  have hinj : Function.Injective h := fun i j hij => hh.injective (congr_arg Int.natAbs hij)
  rw [← image_deleteAt hinj m, isPosAltSet_iff_exists_seq]
  constructor
  · rintro ⟨g, hg, _, hgsign, him⟩
    have hdeq : deleteAt h m = g :=
      eq_of_image_eq_strictMono (deleteAt_strictMono hh m) hg him
    rw [hdeq]; exact hgsign
  · intro hsign
    refine ⟨deleteAt h m, deleteAt_strictMono hh m, ?_, hsign, rfl⟩
    intro i; unfold deleteAt; split_ifs <;> exact hne _

open Classical in
/-- Core combinatorial parity theorem on a single `(n+1)`-tuple of nonzero labels `f : Fin (n+1) → ℤ`
with no complementary pair (`f t₁ + f t₂ ≠ 0`):
the number of faces `j` whose label set is `IsPosAltSet n` is ODD iff the full label set is `IsAltSet (n+1)`. -/
theorem face_parity_lemma {n : ℕ} (hn : 0 < n) (f : Fin (n + 1) → ℤ)
    (hne : ∀ t, f t ≠ 0) (hno : ∀ t₁ t₂, f t₁ + f t₂ ≠ 0) :
    Odd (Finset.univ.filter (fun j : Fin (n + 1) =>
      IsPosAltSet n ((Finset.univ.erase j).image f))).card ↔
    IsAltSet (n + 1) (Finset.univ.image f) := by
  classical
  set good := Finset.univ.filter (fun j : Fin (n + 1) =>
    IsPosAltSet n ((Finset.univ.erase j).image f))
  -- Case 1: `f` is NOT injective
  by_cases hinj : Function.Injective f
  · -- `f` IS injective! Moreover, `fun t => (f t).natAbs` is injective (since `f t₁ + f t₂ ≠ 0`).
    have habs_inj : Function.Injective (fun t => (f t).natAbs) := by
      intro t₁ t₂ h
      rcases Int.natAbs_eq_natAbs_iff.mp h with heq | hneg
      · exact hinj heq
      · exfalso; exact hno t₁ t₂ (by omega)
    -- Sort `Fin (n + 1)` by `(f t).natAbs`!
    let S_abs : Finset ℕ := Finset.univ.image (fun t => (f t).natAbs)
    have hcard : S_abs.card = n + 1 := by
      rw [card_image_of_injective _ habs_inj, card_univ, Fintype.card_fin]
    let emb : Fin (n + 1) ↪o ℕ := S_abs.orderEmbOfFin hcard
    -- Build the permutation `σ : Fin (n + 1) ≃ Fin (n + 1)` sorting `f` by `natAbs`
    have hex : ∀ i : Fin (n + 1), ∃ t : Fin (n + 1), (f t).natAbs = emb i := by
      intro i
      have hmem : emb i ∈ S_abs := Finset.orderEmbOfFin_mem S_abs hcard i
      rcases mem_image.mp hmem with ⟨t, _, ht⟩
      exact ⟨t, ht⟩
    let σFun : Fin (n + 1) → Fin (n + 1) := fun i => (hex i).choose
    have hσ_spec : ∀ i, (f (σFun i)).natAbs = emb i := fun i => (hex i).choose_spec
    have hσ_inj : Function.Injective σFun := by
      intro i j hij
      have : emb i = emb j := by rw [← hσ_spec i, ← hσ_spec j, hij]
      exact emb.injective this
    let σ : Equiv.Perm (Fin (n + 1)) := Equiv.ofBijective σFun (Finite.injective_iff_bijective.mp hσ_inj)
    let h : Fin (n + 1) → ℤ := f ∘ σ
    have hh_mono : StrictMono (fun i => (h i).natAbs) := by
      intro i j hij
      change (f (σFun i)).natAbs < (f (σFun j)).natAbs
      rw [hσ_spec i, hσ_spec j]
      exact emb.strictMono hij
    have hh_ne : ∀ i, h i ≠ 0 := fun i => hne (σ i)
    -- Reindex `good` via `σ`!
    have hgood_card : good.card =
        (Finset.univ.filter (fun m : Fin (n + 1) =>
          IsPosAltSet n ((Finset.univ.erase m).image h))).card := by
      refine Finset.card_bij (fun j _ => σ.symm j) ?_ ?_ ?_
      · intro j hj
        simp only [good, mem_filter, mem_univ, true_and] at hj ⊢
        have him : (Finset.univ.erase (σ.symm j)).image h = (Finset.univ.erase j).image f := by
          ext y; simp only [mem_image, mem_erase, mem_univ, and_true, h, Function.comp_apply]
          exact ⟨fun ⟨m, hm, hy⟩ => ⟨σ m, fun heq => hm (by rw [← heq, Equiv.symm_apply_apply]), hy⟩,
                 fun ⟨t, ht, hy⟩ => ⟨σ.symm t, fun heq => ht (by have := congr_arg σ heq; simpa using this), by simpa using hy⟩⟩
        rwa [him]
      · intro j₁ _ j₂ _ heq; exact σ.symm.injective heq
      · intro m hm
        refine ⟨σ m, ?_, by simp⟩
        simp only [good, mem_filter, mem_univ, true_and] at hm ⊢
        have him : (Finset.univ.erase (σ m)).image f = (Finset.univ.erase m).image h := by
          ext y; simp only [mem_image, mem_erase, mem_univ, and_true, h, Function.comp_apply]
          exact ⟨fun ⟨t, ht, hy⟩ => ⟨σ.symm t, fun heq => ht (by have := congr_arg σ heq; simpa using this), by simpa using hy⟩,
                 fun ⟨i, hi, hy⟩ => ⟨σ i, fun heq => hi (σ.injective heq), hy⟩⟩
        rwa [him]
    have him_h : Finset.univ.image f = Finset.univ.image h := by
      ext y; simp only [mem_image, mem_univ, true_and, h, Function.comp_apply]
      exact ⟨fun ⟨t, ht⟩ => ⟨σ.symm t, by simpa using ht⟩, fun ⟨i, hi⟩ => ⟨σ i, hi⟩⟩
    rw [hgood_card, him_h]
    -- Now purely about the sorted sign vector `sgn i := decide (0 < h i)` on `Fin (n + 1)`!
    let sgn : Fin (n + 1) → Bool := fun i => decide (0 < h i)
    -- Count how many `m` make `deleteAt h m` positive-alternating, vs `h` alternating!
    have hfilt_eq : Finset.univ.filter (fun m : Fin (n + 1) =>
        IsPosAltSet n ((Finset.univ.erase m).image h)) =
        Finset.univ.filter (fun m : Fin (n + 1) =>
          ∀ i : Fin n, 0 < deleteAt h m i ↔ Even i.val) := by
      ext m; simp [isPosAltSet_deleteAt_iff hh_mono hh_ne m]
    rw [hfilt_eq]
    set G := Finset.univ.filter (fun m : Fin (n + 1) =>
      ∀ i : Fin n, 0 < deleteAt h m i ↔ Even i.val)
    -- Characterize `IsAltSet (n + 1) (univ.image h)` via `h` directly!
    have halt_iff : IsAltSet (n + 1) (Finset.univ.image h) ↔
        (∀ i : Fin (n + 1), 0 < h i ↔ Even i.val) ∨
        (∀ i : Fin (n + 1), 0 < h i ↔ Odd i.val) := by
      unfold IsAltSet
      rw [isPosAltSet_iff_exists_seq, isNegAltSet_iff_exists_seq]
      constructor
      · rintro (⟨g, hg, _, hs, him⟩ | ⟨g, hg, _, hs, him⟩)
        · left; have := eq_of_image_eq_strictMono hh_mono hg him; rwa [this]
        · right; have := eq_of_image_eq_strictMono hh_mono hg him; rwa [this]
      · rintro (hp | hodd)
        · left; exact ⟨h, hh_mono, hh_ne, hp, rfl⟩
        · right; exact ⟨h, hh_mono, hh_ne, hodd, rfl⟩
    rw [halt_iff]
    -- Now prove the purely 1D sign-sequence lemma!
    -- If `G` is empty, neither `PosAlt` nor `NegAlt` holds.
    -- If `m₀ ∈ G`, compare `0 < h m₀` with the alternating pattern of `deleteAt h m₀`!
    by_cases hGempty : G = ∅
    · rw [hGempty, card_empty]
      simp only [Nat.not_odd_zero, false_iff, not_or]
      constructor
      · intro hp
        have hmem : Fin.last n ∈ G := by
          simp only [G, mem_filter, mem_univ, true_and]
          intro i; unfold deleteAt; rw [if_pos (by simp)]; exact hp ⟨i.val, by omega⟩
        rw [hGempty] at hmem; simp at hmem
      · intro hodd
        have hmem : (0 : Fin (n + 1)) ∈ G := by
          simp only [G, mem_filter, mem_univ, true_and]
          intro i; unfold deleteAt; rw [if_neg (by simp)]
          rw [hodd ⟨i.val + 1, by omega⟩]; simp [Nat.odd_add_one]
        rw [hGempty] at hmem; simp at hmem
    · obtain ⟨m₀, hm₀⟩ := Finset.nonempty_iff_ne_empty.mpr hGempty
      have hm₀' : ∀ i : Fin n, 0 < deleteAt h m₀ i ↔ Even i.val := by
        simpa [G] using hm₀
      -- Split on whether `0 < h m₀ ↔ Even m₀.val` or `0 < h m₀ ↔ Odd m₀.val`!
      -- Notice: for `k < m₀`, `0 < h k ↔ Even k.val` (from `hm₀'` at `i = k`).
      -- For `k > m₀`, `0 < h k ↔ Even (k.val - 1)` i.e. `Odd k.val` (from `hm₀'` at `i = k - 1`)!
      have h_lt : ∀ k : Fin (n + 1), k.val < m₀.val → (0 < h k ↔ Even k.val) := by
        intro k hk
        have := hm₀' ⟨k.val, by omega⟩
        unfold deleteAt at this
        rw [if_pos hk] at this
        exact this
      have h_gt : ∀ k : Fin (n + 1), m₀.val < k.val → (0 < h k ↔ Odd k.val) := by
        intro k hk
        have := hm₀' ⟨k.val - 1, by omega⟩
        unfold deleteAt at this
        rw [if_neg (by dsimp; omega)] at this
        have hkeq : (⟨k.val - 1 + 1, by omega⟩ : Fin (n + 1)) = k := Fin.ext (by dsimp; omega)
        rw [hkeq] at this
        rw [this]
        have : k.val = (k.val - 1) + 1 := by omega
        conv_rhs => rw [this]
        simp [Nat.odd_add_one]
      -- Case A: `m₀.val = 0` and `¬ (0 < h m₀)` -> `h` is NegAlt and `G = {m₀}`!
      -- Case B: `m₀.val = n` and `(0 < h m₀ ↔ Even n)` -> `h` is PosAlt and `G = {m₀}`!
      -- Case C: `0 < h m₀ ↔ Even m₀.val` and `m₀.val < n` -> `m₀ + 1 ∈ G` and `G = {m₀, m₀ + 1}`!
      -- Case D: `0 < h m₀ ↔ Odd m₀.val` and `0 < m₀.val` -> `m₀ - 1 ∈ G` and `G = {m₀ - 1, m₀}`!
      by_cases hpos_m0 : 0 < h m₀ ↔ Even m₀.val
      · by_cases hmn : m₀.val = n
        · -- Case B: `h` is PosAlt, `G = {m₀}`
          have hpos_all : ∀ k : Fin (n + 1), 0 < h k ↔ Even k.val := by
            intro k
            rcases lt_trichotomy k.val m₀.val with hlt | heq | hgt
            · exact h_lt k hlt
            · have : k = m₀ := Fin.ext heq; subst this; exact hpos_m0
            · omega
          have hG_eq : G = {m₀} := by
            ext m
            simp only [G, mem_filter, mem_univ, true_and, mem_singleton]
            constructor
            · intro hm
              by_contra hne_m
              have hlt : m.val < n := by
                have := m.isLt; have : m.val ≠ n := fun h => hne_m (Fin.ext (by omega)); omega
              have h1 := hm ⟨m.val, hlt⟩
              unfold deleteAt at h1
              rw [if_neg (by dsimp; omega)] at h1
              rw [hpos_all ⟨m.val + 1, by omega⟩] at h1
              simp [Nat.even_add_one, -Nat.not_even_iff_odd] at h1
            · intro heq; subst heq; exact hm₀'
          rw [hG_eq, card_singleton]
          exact ⟨fun _ => Or.inl hpos_all, fun _ => odd_one⟩
        · -- Case C: `m₀.val < n`, `G = {m₀, m₀ + 1}` (card 2, even!), neither PosAlt nor NegAlt!
          let m₁ : Fin (n + 1) := ⟨m₀.val + 1, by omega⟩
          have hne01 : m₀ ≠ m₁ := by intro heq; have := congr_arg Fin.val heq; dsimp [m₁] at this; omega
          have hG_eq : G = {m₀, m₁} := by
            ext m
            simp only [G, mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
            constructor
            · intro hm
              by_contra hnot
              push Not at hnot
              rcases lt_or_gt_of_ne (show m.val ≠ m₀.val from fun h => hnot.1 (Fin.ext h)) with hlt | hgt
              · -- m < m₀: at index `i = m`, deleteAt h m i = h (m + 1) has `0 < h (m+1) ↔ Even (m+1)`, contradiction!
                have h1 := hm ⟨m.val, by omega⟩
                unfold deleteAt at h1
                rw [if_neg (by dsimp; omega)] at h1
                have h2 : 0 < h ⟨m.val + 1, by omega⟩ ↔ Even (m.val + 1) := by
                  by_cases hsucc : m.val + 1 = m₀.val
                  · have : (⟨m.val + 1, by omega⟩ : Fin (n + 1)) = m₀ := Fin.ext hsucc
                    rw [this, hpos_m0, hsucc]
                  · exact h_lt ⟨m.val + 1, by omega⟩ (by dsimp; omega)
                rw [h2] at h1; simp [Nat.even_add_one, -Nat.not_even_iff_odd] at h1
              · -- m > m₀ + 1: at index `i = m₀ + 1`, deleteAt h m i = h (m₀ + 1) has Odd (m₀ + 1), contradiction!
                have hgt1 : m₀.val + 1 < m.val := by
                  have : m.val ≠ m₀.val + 1 := fun h => hnot.2 (Fin.ext h)
                  omega
                have h1 := hm ⟨m₀.val + 1, by omega⟩
                unfold deleteAt at h1
                rw [if_pos (by dsimp; omega)] at h1
                have h2 := h_gt ⟨m₀.val + 1, by omega⟩ (by dsimp; omega)
                rw [h2, Nat.not_even_iff_odd.symm] at h1
                tauto
            · rintro (rfl | rfl)
              · exact hm₀'
              · intro i
                unfold deleteAt
                by_cases hilt : i.val < m₁.val
                · rw [if_pos hilt]
                  by_cases hi0 : i.val = m₀.val
                  · have : (⟨i.val, by omega⟩ : Fin (n + 1)) = m₀ := Fin.ext hi0
                    rw [this, hpos_m0, hi0]
                  · exact h_lt ⟨i.val, by omega⟩ (by dsimp [m₁] at hilt ⊢; omega)
                · rw [if_neg hilt]
                  have h2 := h_gt ⟨i.val + 1, by omega⟩ (by dsimp [m₁] at hilt ⊢; omega)
                  rw [h2]; simp [Nat.odd_add_one]
          rw [hG_eq, card_pair hne01]
          simp only [Nat.not_odd_iff_even.mpr even_two, false_iff, not_or]
          constructor
          · intro hp
            have h1 := hp m₁
            have h2 := h_gt m₁ (by dsimp [m₁]; omega)
            rw [Nat.not_even_iff_odd.symm] at h2; tauto
          · intro hodd
            have h1 := hodd m₀
            rw [Nat.not_even_iff_odd.symm] at h1; tauto
      · -- `¬ (0 < h m₀ ↔ Even m₀.val)`, i.e. `0 < h m₀ ↔ Odd m₀.val`!
        have hodd_m0 : 0 < h m₀ ↔ Odd m₀.val := by
          rw [Nat.not_even_iff_odd.symm]; tauto
        by_cases hm0_zero : m₀.val = 0
        · -- Case A: `h` is NegAlt, `G = {m₀}`
          have hodd_all : ∀ k : Fin (n + 1), 0 < h k ↔ Odd k.val := by
            intro k
            by_cases hk0 : k.val = 0
            · have : k = m₀ := Fin.ext (by omega); subst this; exact hodd_m0
            · exact h_gt k (by omega)
          have hG_eq : G = {m₀} := by
            ext m
            simp only [G, mem_filter, mem_univ, true_and, mem_singleton]
            constructor
            · intro hm
              by_contra hne_m
              have hm_pos : 0 < m.val := by
                have : m.val ≠ 0 := fun h => hne_m (Fin.ext (by omega)); omega
              have h1 := hm ⟨0, hn⟩
              unfold deleteAt at h1
              rw [if_pos (by dsimp; omega)] at h1
              rw [hodd_all ⟨0, by omega⟩] at h1
              simp at h1
            · intro heq; subst heq; exact hm₀'
          rw [hG_eq, card_singleton]
          exact ⟨fun _ => Or.inr hodd_all, fun _ => odd_one⟩
        · -- Case D: `0 < m₀.val`, `G = {m₀ - 1, m₀}` (card 2, even!), neither PosAlt nor NegAlt!
          let m₁ : Fin (n + 1) := ⟨m₀.val - 1, by omega⟩
          have hne10 : m₁ ≠ m₀ := by intro heq; have := congr_arg Fin.val heq; dsimp [m₁] at this; omega
          have hG_eq : G = {m₁, m₀} := by
            ext m
            simp only [G, mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
            constructor
            · intro hm
              by_contra hnot
              push Not at hnot
              rcases lt_or_gt_of_ne (show m.val ≠ m₀.val from fun h => hnot.2 (Fin.ext h)) with hlt | hgt
              · -- m < m₀ - 1: at index `i = m`, deleteAt h m i = h (m+1) has Even (m+1), contradiction!
                have hlt1 : m.val < m₀.val - 1 := by
                  have : m.val ≠ m₀.val - 1 := fun h => hnot.1 (Fin.ext h); omega
                have h1 := hm ⟨m.val, by omega⟩
                unfold deleteAt at h1
                rw [if_neg (by dsimp; omega)] at h1
                have h2 := h_lt ⟨m.val + 1, by omega⟩ (by dsimp; omega)
                rw [h2] at h1; simp [Nat.even_add_one, -Nat.not_even_iff_odd] at h1
              · -- m > m₀: at index `i = m₀`, deleteAt h m i = h m₀ has Odd m₀, contradiction!
                have h1 := hm ⟨m₀.val, by omega⟩
                unfold deleteAt at h1
                rw [if_pos (by dsimp; omega)] at h1
                have h2 : (⟨m₀.val, by omega⟩ : Fin (n + 1)) = m₀ := Fin.ext rfl
                rw [h2, hodd_m0, Nat.not_even_iff_odd.symm] at h1
                tauto
            · rintro (rfl | rfl)
              · intro i
                unfold deleteAt
                by_cases hilt : i.val < m₁.val
                · rw [if_pos hilt]; exact h_lt ⟨i.val, by omega⟩ (by dsimp [m₁] at hilt ⊢; omega)
                · rw [if_neg hilt]
                  by_cases hi0 : i.val = m₁.val
                  · have : (⟨i.val + 1, by omega⟩ : Fin (n + 1)) = m₀ := Fin.ext (by dsimp [m₁] at hi0 ⊢; omega)
                    rw [this, hodd_m0]
                    have : m₀.val = i.val + 1 := by dsimp [m₁] at hi0; omega
                    rw [this]; simp [Nat.odd_add_one]
                  · have h2 := h_gt ⟨i.val + 1, by omega⟩ (by dsimp [m₁] at hilt hi0 ⊢; omega)
                    rw [h2]; simp [Nat.odd_add_one]
              · exact hm₀'
          rw [hG_eq, card_pair hne10]
          simp only [Nat.not_odd_iff_even.mpr even_two, false_iff, not_or]
          constructor
          · intro hp
            have h1 := hp m₀; tauto
          · intro hodd
            have h1 := hodd m₁
            have h2 := h_lt m₁ (by dsimp [m₁]; omega)
            rw [Nat.not_even_iff_odd.symm] at h1; tauto
  · -- `f` is NOT injective! Then `good.card` is 0 or 2 (EVEN), and `IsAltSet (n+1)` is FALSE!
    have hnot_alt : ¬ IsAltSet (n + 1) (Finset.univ.image f) := by
      have hcard_lt : (Finset.univ.image f).card < n + 1 := by
        have hlt : (Finset.univ.image f).card < (Finset.univ : Finset (Fin (n + 1))).card := by
          by_contra hge
          push Not at hge
          have heq : (Finset.univ.image f).card = (Finset.univ : Finset (Fin (n + 1))).card :=
            le_antisymm card_image_le hge
          exact hinj (fun a b hab => by
            have := Finset.injOn_of_card_image_eq heq
            exact this (mem_univ a) (mem_univ b) hab)
        simpa using hlt
      rintro (hp | hn')
      · have := isPosAltSet_card hp; omega
      · have := isPosAltSet_card hn'
        have hle : ((Finset.univ.image f).image Neg.neg).card ≤ (Finset.univ.image f).card := card_image_le
        omega
    have heven_good : Even good.card := by
      -- Pick `t₁ ≠ t₂` with `f t₁ = f t₂`.
      have hex : ∃ t₁ t₂ : Fin (n + 1), t₁ ≠ t₂ ∧ f t₁ = f t₂ := by
        by_contra hall; push Not at hall
        exact hinj (fun a b hab => by by_contra hne; exact hall a b hne hab)
      rcases hex with ⟨t₁, t₂, hne12, hfeq⟩
      -- Any `j ∉ {t₁, t₂}` has `((univ.erase j).image f).card < n`, so `j ∉ good`!
      have hsub : good ⊆ {t₁, t₂} := by
        intro j hj
        by_contra hnot
        simp only [mem_insert, mem_singleton, not_or] at hnot
        have hj' : IsPosAltSet n ((Finset.univ.erase j).image f) := (mem_filter.mp hj).2
        have hcard_eq : ((Finset.univ.erase j).image f).card = n := isPosAltSet_card hj'
        have hcard_er : (Finset.univ.erase j).card = n := by
          rw [card_erase_of_mem (mem_univ j), card_univ, Fintype.card_fin]; omega
        have hinj_er : Set.InjOn f (Finset.univ.erase j) :=
          Finset.injOn_of_card_image_eq (by rw [hcard_eq, hcard_er])
        have h1mem : t₁ ∈ Finset.univ.erase j := mem_erase.mpr ⟨Ne.symm hnot.1, mem_univ _⟩
        have h2mem : t₂ ∈ Finset.univ.erase j := mem_erase.mpr ⟨Ne.symm hnot.2, mem_univ _⟩
        exact hne12 (hinj_er h1mem h2mem hfeq)
      -- Moreover, `(univ.erase t₁).image f = (univ.erase t₂).image f`!
      have him12 : (Finset.univ.erase t₁).image f = (Finset.univ.erase t₂).image f := by
        ext y; simp only [mem_image, mem_erase, mem_univ, and_true]
        constructor
        · rintro ⟨t, ht1, rfl⟩
          by_cases ht2 : t = t₂
          · subst ht2; exact ⟨t₁, hne12, hfeq⟩
          · exact ⟨t, ht2, rfl⟩
        · rintro ⟨t, ht2, rfl⟩
          by_cases ht1 : t = t₁
          · subst ht1; exact ⟨t₂, hne12.symm, hfeq.symm⟩
          · exact ⟨t, ht1, rfl⟩
      by_cases ht1 : t₁ ∈ good
      · have ht2 : t₂ ∈ good := by
          simp only [good, mem_filter, mem_univ, true_and] at ht1 ⊢
          rwa [← him12]
        have hgood_eq : good = {t₁, t₂} := by
          ext j; constructor
          · exact fun hj => hsub hj
          · intro hj; rcases mem_insert.mp hj with rfl | hj'
            · exact ht1
            · rw [mem_singleton.mp hj']; exact ht2
        rw [hgood_eq, card_pair hne12]; exact even_two
      · have ht2 : t₂ ∉ good := by
          intro h2; apply ht1
          simp only [good, mem_filter, mem_univ, true_and] at h2 ⊢
          rwa [him12]
        have hgood_eq : good = ∅ := by
          ext j; simp only [notMem_empty, iff_false]
          intro hj
          have := hsub hj
          rcases mem_insert.mp this with rfl | hj'
          · exact ht1 hj
          · rw [mem_singleton.mp hj'] at hj; exact ht2 hj
        rw [hgood_eq, card_empty]; exact Even.zero
    simp [Nat.not_odd_iff_even.mpr heven_good, hnot_alt]

/-! ### Part 1B-2: Hemisphere Bijection, Ky Fan's Lemma, and Octahedral Tucker's Lemma -/

open Classical in
lemma even_card_of_fixed_point_free_invol {α : Type*} [Fintype α] [DecidableEq α]
    (S : Finset α) (f : ∀ a ∈ S, α)
    (hmem : ∀ a (ha : a ∈ S), f a ha ∈ S)
    (hne : ∀ a (ha : a ∈ S), f a ha ≠ a)
    (hinvol : ∀ a (ha : a ∈ S), f (f a ha) (hmem a ha) = a) :
    Even S.card := by
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | h k ih =>
    by_cases hempty : S = ∅
    · subst hn; rw [hempty, card_empty]; exact Even.zero
    · obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
      set b := f a ha
      have hb : b ∈ S := hmem a ha
      have hab : b ≠ a := hne a ha
      let S' := (S.erase a).erase b
      have hcard' : S'.card + 2 = S.card := by
        dsimp [S']
        have hb' : b ∈ S.erase a := mem_erase.mpr ⟨hab, hb⟩
        have h1 := card_erase_add_one hb'
        have h2 := card_erase_add_one ha
        omega
      have hS'_sub : S' ⊆ S := fun x hx => (mem_erase.mp (mem_erase.mp hx).2).2
      have hmem' : ∀ x (hx : x ∈ S'), f x (hS'_sub hx) ∈ S' := by
        intro x hx
        have hxb : x ≠ b := (mem_erase.mp hx).1
        have hxa : x ≠ a := (mem_erase.mp (mem_erase.mp hx).2).1
        have hfxS : f x (hS'_sub hx) ∈ S := hmem x (hS'_sub hx)
        have hfxb : f x (hS'_sub hx) ≠ b := by
          intro heq
          have := hinvol x (hS'_sub hx)
          have h1 : f b hb = a := hinvol a ha
          have h2 : f (f x (hS'_sub hx)) hfxS = f b hb := by
            congr 1
          rw [this, h1] at h2
          exact hxa h2
        have hfxa : f x (hS'_sub hx) ≠ a := by
          intro heq
          have := hinvol x (hS'_sub hx)
          have h2 : f (f x (hS'_sub hx)) hfxS = f a ha := by
            congr 1
          rw [this] at h2
          exact hxb h2
        exact mem_erase.mpr ⟨hfxb, mem_erase.mpr ⟨hfxa, hfxS⟩⟩
      have heven' : Even S'.card :=
        ih S'.card (by omega) S' (fun x hx => f x (hS'_sub hx)) hmem'
          (fun x hx => hne x (hS'_sub hx))
          (fun x hx => hinvol x (hS'_sub hx)) rfl
      rcases heven' with ⟨r, hr⟩
      exact ⟨r + 1, by omega⟩

/-- Lift a permutation `pi : Perm (Fin n)` to `Perm (Fin (n + 1))` sending `0 ↦ last` and `i.succ ↦ (pi i).castSucc`. -/
def liftPerm {n : ℕ} (pi : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 1)) where
  toFun i :=
    if h : i.val = 0 then Fin.last n
    else (pi ⟨i.val - 1, by omega⟩).castSucc
  invFun i :=
    if h : i.val = n then 0
    else (pi.symm ⟨i.val, by omega⟩).succ
  left_inv i := by
    dsimp only
    by_cases h : i.val = 0
    · rw [dif_pos h]; simp; exact Fin.ext (by simp [h])
    · rw [dif_neg h]
      have hne : (pi ⟨i.val - 1, by omega⟩).castSucc.val ≠ n := by simp; omega
      rw [dif_neg hne]
      ext; simp; omega
  right_inv i := by
    dsimp only
    by_cases h : i.val = n
    · rw [dif_pos h]; simp; ext; simp [h]
    · rw [dif_neg h]
      have hne : (pi.symm ⟨i.val, by omega⟩).succ.val ≠ 0 := by simp
      rw [dif_neg hne]
      ext; simp

/-- Lift an `n`-simplex `s : KSimplex n N` to the upper hemisphere boundary `(n+1)`-simplex. -/
def liftBoundary {n N : ℕ} (hN : 0 < N) (s : KSimplex n N) : KSimplex (n + 1) N where
  eps := Fin.snoc (α := fun _ => Bool) s.eps true
  y0 := Fin.snoc (α := fun _ => ℕ) s.y0 (N - 1)
  pi := liftPerm s.pi
  hmono := by
    intro t u v huv
    by_cases ht0 : t.val = 0
    · dsimp only
      simp only [ht0, Nat.not_lt_zero, ↓reduceIte, add_zero]
      by_cases hvn : v.val = n
      · have hv : Fin.snoc (α := fun _ => ℕ) s.y0 (N - 1) v = N - 1 := by
          rw [show v = Fin.last n from Fin.ext hvn, Fin.snoc_last]
        rw [hv]
        by_cases hun : u.val = n
        · have hu : Fin.snoc (α := fun _ => ℕ) s.y0 (N - 1) u = N - 1 := by
            rw [show u = Fin.last n from Fin.ext hun, Fin.snoc_last]
          rw [hu]
        · have hu : Fin.snoc (α := fun _ => ℕ) s.y0 (N - 1) u = s.y0 ⟨u.val, by omega⟩ := by
            conv_lhs => rw [show u = (⟨u.val, by omega⟩ : Fin n).castSucc from Fin.ext rfl]
            exact Fin.snoc_castSucc _ _ _
          rw [hu]
          have := s.hbound ⟨u.val, by omega⟩; omega
      · have hv : Fin.snoc (α := fun _ => ℕ) s.y0 (N - 1) v = s.y0 ⟨v.val, by omega⟩ := by
          conv_lhs => rw [show v = (⟨v.val, by omega⟩ : Fin n).castSucc from Fin.ext rfl]
          exact Fin.snoc_castSucc _ _ _
        have hu : Fin.snoc (α := fun _ => ℕ) s.y0 (N - 1) u = s.y0 ⟨u.val, by omega⟩ := by
          conv_lhs => rw [show u = (⟨u.val, by omega⟩ : Fin n).castSucc from Fin.ext rfl]
          exact Fin.snoc_castSucc _ _ _
        rw [hu, hv]
        have := s.hmono 0 (show (⟨u.val, by omega⟩ : Fin n) ≤ ⟨v.val, by omega⟩ from
          Fin.le_iff_val_le_val.mpr huv)
        simpa [KSimplex.yVert] using this
    · dsimp only
      have hval : ∀ i : Fin (n + 1),
          Fin.snoc (α := fun _ => ℕ) s.y0 (N - 1) i + (if ((liftPerm s.pi).symm i).val < t.val then 1 else 0) =
          if hi : i.val = n then N else s.yVert ⟨t.val - 1, by omega⟩ ⟨i.val, by omega⟩ := by
        intro i
        by_cases hi : i.val = n
        · have hieq : i = Fin.last n := Fin.ext hi
          rw [dif_pos hi, hieq, Fin.snoc_last]
          have hsymm : ((liftPerm s.pi).symm (Fin.last n)).val = 0 := by simp [liftPerm]
          rw [hsymm, if_pos (by omega)]; omega
        · rw [dif_neg hi]
          have hsnoc : Fin.snoc (α := fun _ => ℕ) s.y0 (N - 1) i = s.y0 ⟨i.val, by omega⟩ := by
            conv_lhs => rw [show i = (⟨i.val, by omega⟩ : Fin n).castSucc from Fin.ext rfl]
            exact Fin.snoc_castSucc _ _ _
          rw [hsnoc]
          have hsymm : ((liftPerm s.pi).symm i).val =
              (s.pi.symm ⟨i.val, by omega⟩).val + 1 := by
            change (if h : i.val = n then (0 : Fin (n + 1)) else (s.pi.symm ⟨i.val, by omega⟩).succ).val = _
            rw [dif_neg hi]; simp
          rw [hsymm]
          dsimp [KSimplex.yVert]
          have : (s.pi.symm ⟨i.val, by omega⟩).val + 1 < t.val ↔
              (s.pi.symm ⟨i.val, by omega⟩).val < t.val - 1 := by omega
          simp [this]
      rw [hval u, hval v]
      by_cases hvn : v.val = n
      · rw [dif_pos hvn]
        split_ifs with hun
        · exact le_refl N
        · have := s.hbound ⟨u.val, by omega⟩; dsimp [KSimplex.yVert]; split_ifs <;> omega
      · have hun : u.val ≠ n := by omega
        rw [dif_neg hun, dif_neg hvn]
        exact s.hmono ⟨t.val - 1, by omega⟩ (Fin.le_iff_val_le_val.mpr huv)
  hbound := by
    intro i
    by_cases hi : i.val = n
    · have hieq : i = Fin.last n := Fin.ext hi
      rw [hieq, Fin.snoc_last]; omega
    · have hieq : i = (⟨i.val, by omega⟩ : Fin n).castSucc := Fin.ext rfl
      rw [hieq, Fin.snoc_castSucc]; exact s.hbound ⟨i.val, by omega⟩

lemma liftBoundary_isBoundary {n N : ℕ} (hN : 0 < N) (s : KSimplex n N) :
    IsBoundaryFace (liftBoundary hN s) 0 := by
  refine ⟨rfl, Nat.succ_pos n, ?_, ?_⟩
  · simp [liftBoundary, liftPerm, Fin.last]
  · simp only [liftBoundary, Nat.add_sub_cancel]
    have : (⟨n, by omega⟩ : Fin (n + 1)) = Fin.last n := rfl
    rw [this, Fin.snoc_last]; omega

lemma liftBoundary_eps_last {n N : ℕ} (hN : 0 < N) (s : KSimplex n N) :
    (liftBoundary hN s).eps (Fin.last n) = true := by
  simp [liftBoundary]

lemma liftBoundary_injective {n N : ℕ} (hN : 0 < N) :
    Function.Injective (liftBoundary (n := n) hN) := by
  intro s₁ s₂ h
  refine KSimplex.ext ?_ ?_ ?_
  · ext i
    have := congr_fun (congr_arg KSimplex.eps h) i.castSucc
    simpa [liftBoundary] using this
  · ext i
    have := congr_fun (congr_arg KSimplex.y0 h) i.castSucc
    simpa [liftBoundary] using this
  · ext i
    have := congr_arg (fun s => (s.pi i.succ).val) h
    simpa [liftBoundary, liftPerm] using this

/-- Every boundary face `(s, j)` of `KSimplex (n + 1) N` with `s.eps (Fin.last n) = true`
comes from a unique `s' : KSimplex n N` via `liftBoundary`. -/
lemma exists_liftBoundary_of_boundary {n N : ℕ} (hN : 0 < N) (s : KSimplex (n + 1) N)
    (j : Fin (n + 2)) (hb : IsBoundaryFace s j) (heps : s.eps (Fin.last n) = true) :
    j = 0 ∧ ∃ s' : KSimplex n N, liftBoundary hN s' = s := by
  rcases hb with ⟨hj0, _, hpi0, hyN⟩
  refine ⟨Fin.ext hj0, ?_⟩
  have hpi0' : s.pi 0 = Fin.last n := by simpa [Fin.last] using hpi0
  have hyN' : s.y0 (Fin.last n) = N - 1 := by
    have : (⟨n + 1 - 1, by omega⟩ : Fin (n + 1)) = Fin.last n := rfl
    rw [this] at hyN; omega
  have hpi_ne_last : ∀ i : Fin n, (s.pi i.succ).val < n := by
    intro i
    have hne : s.pi i.succ ≠ Fin.last n := by
      rw [← hpi0']; exact s.pi.injective.ne (Fin.succ_ne_zero i)
    have hlt := (s.pi i.succ).isLt
    have hne' : (s.pi i.succ).val ≠ n := fun h => hne (Fin.ext h)
    omega
  have hpisymm_ne_zero : ∀ i : Fin n, 0 < (s.pi.symm i.castSucc).val := by
    intro i
    have hne : s.pi.symm i.castSucc ≠ 0 := by
      intro h0
      have := (Equiv.symm_apply_eq s.pi).mp h0
      rw [hpi0'] at this
      have := congr_arg Fin.val this; simp at this; omega
    have hne' : (s.pi.symm i.castSucc).val ≠ 0 := fun h => hne (Fin.ext h)
    omega
  let pi' : Equiv.Perm (Fin n) :=
    { toFun := fun i => ⟨(s.pi i.succ).val, hpi_ne_last i⟩
      invFun := fun i => ⟨(s.pi.symm i.castSucc).val - 1, by
        have := (s.pi.symm i.castSucc).isLt; have := hpisymm_ne_zero i; omega⟩
      left_inv := fun i => by
        ext; dsimp
        have hcast : (⟨(s.pi i.succ).val, hpi_ne_last i⟩ : Fin n).castSucc = s.pi i.succ := Fin.ext rfl
        have h1 : s.pi.symm (⟨(s.pi i.succ).val, hpi_ne_last i⟩ : Fin n).castSucc = i.succ := by
          rw [hcast, Equiv.symm_apply_apply]
        simp
      right_inv := fun i => by
        apply Fin.ext
        change (s.pi (⟨(s.pi.symm i.castSucc).val - 1, by
            have := (s.pi.symm i.castSucc).isLt; have := hpisymm_ne_zero i; omega⟩ : Fin n).succ).val = i.val
        have hsucc : (⟨(s.pi.symm i.castSucc).val - 1, by
            have := (s.pi.symm i.castSucc).isLt; have := hpisymm_ne_zero i; omega⟩ : Fin n).succ =
            s.pi.symm i.castSucc := by
          ext; dsimp; have := hpisymm_ne_zero i; omega
        rw [hsucc, Equiv.apply_symm_apply]; rfl }
  let s' : KSimplex n N :=
    { eps := fun i => s.eps i.castSucc
      y0 := fun i => s.y0 i.castSucc
      pi := pi'
      hmono := by
        intro t u v huv
        have hm := s.hmono t.succ (Fin.castSucc_le_castSucc_iff.mpr huv)
        dsimp only at hm ⊢
        have hiff : ∀ i : Fin n, (pi'.symm i).val < t.val ↔ (s.pi.symm i.castSucc).val < t.succ.val := by
          intro i
          change (s.pi.symm i.castSucc).val - 1 < t.val ↔ (s.pi.symm i.castSucc).val < t.val + 1
          have := hpisymm_ne_zero i; omega
        simpa [hiff] using hm
      hbound := fun i => s.hbound i.castSucc }
  refine ⟨s', KSimplex.ext ?_ ?_ ?_⟩
  · ext i
    by_cases hi : i.val = n
    · have hieq : i = Fin.last n := Fin.ext hi; rw [hieq, liftBoundary_eps_last, heps]
    · have hieq : i = (⟨i.val, by omega⟩ : Fin n).castSucc := Fin.ext rfl
      rw [hieq]; dsimp only [liftBoundary, s']; exact Fin.snoc_castSucc _ _ _
  · ext i
    by_cases hi : i.val = n
    · have hieq : i = Fin.last n := Fin.ext hi; rw [hieq]; simp [liftBoundary, hyN']
    · have hieq : i = (⟨i.val, by omega⟩ : Fin n).castSucc := Fin.ext rfl
      rw [hieq]; dsimp only [liftBoundary, s']; exact Fin.snoc_castSucc _ _ _
  · ext i
    by_cases hi : i.val = 0
    · have hieq : i = 0 := Fin.ext hi; rw [hieq]; simp [liftBoundary, liftPerm, hpi0']
    · have hieq : i = (⟨i.val - 1, by omega⟩ : Fin n).succ := Fin.ext (by dsimp; omega)
      rw [hieq]; simp [liftBoundary, liftPerm, s', pi']

/-- The vertices of the boundary face `(liftBoundary hN s, 0)` are `Fin.snoc (s.vert t) (N - ∑ |s.vert t|)`. -/
lemma liftBoundary_vert_succ {n N : ℕ} (hN : 0 < N) (s : KSimplex n N) (t : Fin (n + 1)) :
    (liftBoundary hN s).vert t.succ =
      Fin.snoc (s.vert t) ((N : ℤ) - ∑ i : Fin n, ((s.vert t i).natAbs : ℤ)) := by
  have hy_succ : ∀ i : Fin (n + 1), (liftBoundary hN s).yVert t.succ i =
      if hi : i.val = n then N else s.yVert t ⟨i.val, by omega⟩ := by
    intro i
    dsimp only [KSimplex.yVert, liftBoundary]
    by_cases hi : i.val = n
    · have hieq : i = Fin.last n := Fin.ext hi
      rw [dif_pos hi, hieq, Fin.snoc_last]
      have hsymm : ((liftPerm s.pi).symm (Fin.last n)).val = 0 := by simp [liftPerm]
      rw [hsymm, if_pos (by simp)]; omega
    · rw [dif_neg hi]
      have hsnoc : Fin.snoc (α := fun _ => ℕ) s.y0 (N - 1) i = s.y0 ⟨i.val, by omega⟩ := by
        conv_lhs => rw [show i = (⟨i.val, by omega⟩ : Fin n).castSucc from Fin.ext rfl]
        exact Fin.snoc_castSucc _ _ _
      rw [hsnoc]
      have hsymm : ((liftPerm s.pi).symm i).val =
          (s.pi.symm ⟨i.val, by omega⟩).val + 1 := by
        change (if h : i.val = n then (0 : Fin (n + 1)) else (s.pi.symm ⟨i.val, by omega⟩).succ).val = _
        rw [dif_neg hi]; simp
      rw [hsymm]; simp
  ext i
  by_cases hi : i.val = n
  · have hieq : i = Fin.last n := Fin.ext hi
    rw [hieq, Fin.snoc_last]
    have hsum : (∑ j : Fin n, ((s.vert t j).natAbs : ℤ)) =
        ((∑ j : Fin n, (s.vert t j).natAbs : ℕ) : ℤ) := by push_cast; rfl
    rw [hsum]
    have hsum2 : (∑ j : Fin n, (s.vert t j).natAbs) =
        if hn : 0 < n then s.yVert t ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ else 0 :=
      sum_natAbs_yToV s.eps (s.yVert t) (s.hmono t)
    rw [hsum2]
    simp only [KSimplex.vert, yToV, liftBoundary_eps_last]
    cases n with
    | zero =>
      simp [bsign, hy_succ]
    | succ m =>
      have hne0 : (Fin.last (m + 1)).val ≠ 0 := by simp
      rw [dif_neg hne0]
      simp only [Nat.succ_pos, ↓reduceDIte, Nat.add_sub_cancel, bsign, ↓reduceIte, one_mul]
      rw [hy_succ (Fin.last (m + 1)), dif_pos (by simp)]
      have hmlast : (⟨(Fin.last (m + 1)).val - 1, by simp⟩ : Fin (m + 1 + 1)) = ⟨m, by omega⟩ :=
        Fin.ext (by simp)
      rw [hmlast, hy_succ ⟨m, by omega⟩, dif_neg (by dsimp; omega)]
      have hle : s.yVert t ⟨m, by omega⟩ ≤ N := by
        have := s.hbound ⟨m, by omega⟩; dsimp [KSimplex.yVert]; split_ifs <;> omega
      dsimp only; omega
  · have hieq : i = (⟨i.val, by omega⟩ : Fin n).castSucc := Fin.ext rfl
    rw [hieq, Fin.snoc_castSucc]
    have heps_i : (liftBoundary hN s).eps (⟨i.val, by omega⟩ : Fin n).castSucc = s.eps ⟨i.val, by omega⟩ := by
      dsimp only [liftBoundary]; exact Fin.snoc_castSucc _ _ _
    simp only [KSimplex.vert, yToV, heps_i]
    by_cases hi0 : i.val = 0
    · simp only [Fin.val_castSucc, dif_pos hi0]
      rw [hy_succ (⟨i.val, by omega⟩ : Fin n).castSucc, dif_neg (by simp; omega)]; rfl
    · simp only [Fin.val_castSucc, dif_neg hi0]
      rw [hy_succ (⟨i.val, by omega⟩ : Fin n).castSucc, dif_neg (by simp; omega)]
      rw [hy_succ ⟨i.val - 1, by omega⟩, dif_neg (by dsimp; omega)]; rfl

/-- The boundary `(n+1)`-face image of `(liftBoundary hN s, 0)` equals the full simplex image of `s`
under the hemisphere map `v ↦ Fin.snoc v (N - ∑ |v_i|)`. -/
lemma liftBoundary_face_image {n N : ℕ} (hN : 0 < N) (s : KSimplex n N) :
    (Finset.univ.erase (0 : Fin (n + 2))).image (liftBoundary hN s).vert =
      Finset.univ.image (fun t : Fin (n + 1) =>
        Fin.snoc (s.vert t) ((N : ℤ) - ∑ i : Fin n, ((s.vert t i).natAbs : ℤ))) := by
  ext v
  simp only [mem_image, mem_erase, mem_univ, true_and, and_true]
  constructor
  · rintro ⟨t, ht0, rfl⟩
    have hpos : 0 < t.val := by by_contra h; apply ht0; ext; dsimp; omega
    let t' : Fin (n + 1) := ⟨t.val - 1, by have := t.isLt; omega⟩
    have ht_eq : t'.succ = t := Fin.ext (by dsimp [t']; omega)
    exact ⟨t', by rw [← liftBoundary_vert_succ hN s t', ht_eq]⟩
  · rintro ⟨t, rfl⟩
    exact ⟨t.succ, Fin.succ_ne_zero t, liftBoundary_vert_succ hN s t⟩

open Classical in
/-- Ky Fan's Lemma on the Kuhn triangulation of the `ℓ₁`-ball:
any antipodal nonzero labeling with no complementary edge has an ODD number of alternating `n`-simplices! -/
theorem ky_fan_lemma : ∀ (n N : ℕ), 0 < N →
    ∀ (L : (Fin n → ℤ) → ℤ),
      (∀ v, (∑ i, (v i).natAbs) ≤ N → L v ≠ 0) →
      (∀ v, (∑ i, (v i).natAbs) = N → L (-v) = -L v) →
      (∀ (s : KSimplex n N) (t₁ t₂ : Fin (n + 1)), L (s.vert t₁) + L (s.vert t₂) ≠ 0) →
      Odd (Finset.univ.filter (fun s : KSimplex n N =>
        IsAltSet (n + 1) (Finset.univ.image (fun t => L (s.vert t))))).card
  | 0, N, hN, L, hne, _, _ => by
    let s₀ : KSimplex 0 N := ⟨Fin.elim0, Fin.elim0, Equiv.refl _, fun _ i => Fin.elim0 i, fun i => Fin.elim0 i⟩
    have huniq : ∀ s : KSimplex 0 N, s = s₀ := fun s =>
      KSimplex.ext (funext fun i => Fin.elim0 i) (funext fun i => Fin.elim0 i)
        (Equiv.ext fun i => Fin.elim0 i)
    have halt : IsAltSet 1 (Finset.univ.image (fun t : Fin 1 => L (s₀.vert t))) := by
      have him : Finset.univ.image (fun t : Fin 1 => L (s₀.vert t)) = {L (s₀.vert 0)} := by
        ext x; simp [Fin.eq_zero]
      rw [him]
      have hnz : L (s₀.vert 0) ≠ 0 := hne _ (by simp)
      by_cases hpos : 0 < L (s₀.vert 0)
      · left; rw [isPosAltSet_iff_exists_seq]
        exact ⟨fun _ => L (s₀.vert 0), fun i j hij => by omega, fun _ => hnz,
          fun i => by simp [Fin.eq_zero i, hpos], by ext x; simp⟩
      · right; rw [isNegAltSet_iff_exists_seq]
        exact ⟨fun _ => L (s₀.vert 0), fun i j hij => by omega, fun _ => hnz,
          fun i => by simp [Fin.eq_zero i, hpos], by ext x; simp⟩
    have hfilt : Finset.univ.filter (fun s : KSimplex 0 N =>
        IsAltSet 1 (Finset.univ.image (fun t => L (s.vert t)))) = {s₀} := by
      ext s; simp only [mem_filter, mem_univ, true_and, mem_singleton]
      exact ⟨fun _ => huniq s, fun h => h ▸ halt⟩
    rw [hfilt, card_singleton]; exact odd_one
  | n + 1, N, hN, L, hne, hodd, hno => by
    have hn : 0 < n + 1 := Nat.succ_pos n
    let P : KSimplex (n + 1) N × Fin (n + 2) → Prop :=
      fun p => IsPosAltSet (n + 1) ((Finset.univ.erase p.2).image (fun t => L (p.1.vert t)))
    let AllPairs : Finset (KSimplex (n + 1) N × Fin (n + 2)) := Finset.univ.filter P
    have hsum_card : AllPairs.card =
        ∑ s : KSimplex (n + 1) N,
          (Finset.univ.filter (fun j : Fin (n + 2) =>
            IsPosAltSet (n + 1) ((Finset.univ.erase j).image (fun t => L (s.vert t))))).card := by
      rw [Finset.card_filter]
      have hprod : (∑ p : KSimplex (n + 1) N × Fin (n + 2), if P p then 1 else 0) =
          ∑ s : KSimplex (n + 1) N, ∑ j : Fin (n + 2), if P (s, j) then 1 else 0 :=
        Fintype.sum_prod_type _
      rw [hprod]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.card_filter]
    let IntPairs := AllPairs.filter (fun p => ¬ IsBoundaryFace p.1 p.2)
    let BdyPairs := AllPairs.filter (fun p => IsBoundaryFace p.1 p.2)
    have hsplit : AllPairs.card = IntPairs.card + BdyPairs.card := by
      rw [← card_union_of_disjoint]
      · congr 1; ext p; simp only [IntPairs, BdyPairs, mem_union, mem_filter]; tauto
      · rw [Finset.disjoint_left]; intro p hp1 hp2
        exact (mem_filter.mp hp1).2 (mem_filter.mp hp2).2
    have heven_int : Even IntPairs.card := by
      refine even_card_of_fixed_point_free_invol IntPairs
        (fun p hp => flipFace hn p.1 p.2 (mem_filter.mp hp).2) ?_ ?_ ?_
      · intro p hp
        have hnb := (mem_filter.mp hp).2
        have hP : P p := (mem_filter.mp (mem_filter.mp hp).1).2
        refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩, flipFace_not_boundary hn p.1 p.2 hnb⟩
        dsimp only [P] at hP ⊢
        have hface := flipFace_face_eq hn p.1 p.2 hnb
        have him : ∀ (s' : KSimplex (n + 1) N) (j' : Fin (n + 2)),
            (Finset.univ.erase j').image (fun t => L (s'.vert t)) =
            ((Finset.univ.erase j').image s'.vert).image L := by
          intro s' j'; rw [Finset.image_image]; rfl
        rw [him, hface, ← him]; exact hP
      · intro p hp; exact flipFace_ne hn p.1 p.2 (mem_filter.mp hp).2
      · intro p hp; exact flipFace_invol hn p.1 p.2 (mem_filter.mp hp).2
    let liftV : (Fin n → ℤ) → (Fin (n + 1) → ℤ) :=
      fun v => Fin.snoc v ((N : ℤ) - ∑ i : Fin n, ((v i).natAbs : ℤ))
    let L' : (Fin n → ℤ) → ℤ := fun v => L (liftV v)
    have hliftV_norm : ∀ v : Fin n → ℤ, (∑ i, (v i).natAbs) ≤ N →
        (∑ i : Fin (n + 1), (liftV v i).natAbs) = N := by
      intro v hv
      rw [Fin.sum_univ_castSucc]
      simp only [liftV, Fin.snoc_castSucc, Fin.snoc_last]
      have hge : (0 : ℤ) ≤ (N : ℤ) - ∑ i : Fin n, ((v i).natAbs : ℤ) := by
        have hcast : (∑ i : Fin n, ((v i).natAbs : ℤ)) = ((∑ i : Fin n, (v i).natAbs : ℕ) : ℤ) := by
          push_cast; rfl
        omega
      have habs : ((N : ℤ) - ∑ i : Fin n, ((v i).natAbs : ℤ)).natAbs = N - ∑ i : Fin n, (v i).natAbs := by
        have hcast : (∑ i : Fin n, ((v i).natAbs : ℤ)) = ((∑ i : Fin n, (v i).natAbs : ℕ) : ℤ) := by
          push_cast; rfl
        omega
      omega
    have hL'_ne : ∀ v, (∑ i, (v i).natAbs) ≤ N → L' v ≠ 0 := by
      intro v hv; exact hne (liftV v) (le_of_eq (hliftV_norm v hv))
    have hL'_odd : ∀ v, (∑ i, (v i).natAbs) = N → L' (-v) = -L' v := by
      intro v hv
      have h0 : (N : ℤ) - ∑ i : Fin n, ((v i).natAbs : ℤ) = 0 := by
        have hcast : (∑ i : Fin n, ((v i).natAbs : ℤ)) = ((∑ i : Fin n, (v i).natAbs : ℕ) : ℤ) := by
          push_cast; rfl
        omega
      have h0' : (N : ℤ) - ∑ i : Fin n, (((-v) i).natAbs : ℤ) = 0 := by
        simpa [Pi.neg_apply, Int.natAbs_neg] using h0
      have hneg_eq : liftV (-v) = -(liftV v) := by
        ext i
        by_cases hi : i.val = n
        · have hieq : i = Fin.last n := Fin.ext hi
          rw [hieq]; simp only [liftV, Fin.snoc_last, Pi.neg_apply, h0, neg_zero]; simpa [Int.natAbs_neg] using h0
        · have hieq : i = (⟨i.val, by omega⟩ : Fin n).castSucc := Fin.ext rfl
          rw [hieq]; simp only [liftV, Fin.snoc_castSucc, Pi.neg_apply]
      dsimp only [L']
      rw [hneg_eq]
      exact hodd (liftV v) (hliftV_norm v (le_of_eq hv))
    have hL'_no : ∀ (s : KSimplex n N) (t₁ t₂ : Fin (n + 1)), L' (s.vert t₁) + L' (s.vert t₂) ≠ 0 := by
      intro s t₁ t₂
      have h1 := liftBoundary_vert_succ hN s t₁
      have h2 := liftBoundary_vert_succ hN s t₂
      dsimp only [L', liftV]
      rw [← h1, ← h2]
      exact hno (liftBoundary hN s) t₁.succ t₂.succ
    let BdyPos := BdyPairs.filter (fun p => p.1.eps (Fin.last n) = true)
    let BdyNeg := BdyPairs.filter (fun p => p.1.eps (Fin.last n) = false)
    have hbdy_split : BdyPairs.card = BdyPos.card + BdyNeg.card := by
      rw [← card_union_of_disjoint]
      · congr 1; ext p; simp only [BdyPos, BdyNeg, mem_union, mem_filter]
        cases p.1.eps (Fin.last n) <;> simp
      · rw [Finset.disjoint_left]; intro p hp1 hp2
        have h1 := (mem_filter.mp hp1).2; have h2 := (mem_filter.mp hp2).2
        rw [h1] at h2; cases h2
    let PosSimps := Finset.univ.filter (fun s : KSimplex n N =>
      IsPosAltSet (n + 1) (Finset.univ.image (fun t => L' (s.vert t))))
    let NegSimps := Finset.univ.filter (fun s : KSimplex n N =>
      IsNegAltSet (n + 1) (Finset.univ.image (fun t => L' (s.vert t))))
    let AltSimps := Finset.univ.filter (fun s : KSimplex n N =>
      IsAltSet (n + 1) (Finset.univ.image (fun t => L' (s.vert t))))
    have hcard_pos' : PosSimps.card = BdyPos.card := by
      refine Finset.card_bij (fun s _ => (liftBoundary hN s, (0 : Fin (n + 2)))) ?_ ?_ ?_
      · intro s hs
        have hP : IsPosAltSet (n + 1) (Finset.univ.image (fun t => L' (s.vert t))) := (mem_filter.mp hs).2
        refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩,
          liftBoundary_isBoundary hN s⟩, liftBoundary_eps_last hN s⟩
        dsimp only [P]
        have him : (Finset.univ.erase (0 : Fin (n + 2))).image (fun t => L ((liftBoundary hN s).vert t)) =
            Finset.univ.image (fun t => L' (s.vert t)) := by
          have h1 : (Finset.univ.erase (0 : Fin (n + 2))).image (fun t => L ((liftBoundary hN s).vert t)) =
              ((Finset.univ.erase (0 : Fin (n + 2))).image (liftBoundary hN s).vert).image L := by
            rw [Finset.image_image]; rfl
          rw [h1, liftBoundary_face_image hN s, Finset.image_image]; rfl
        rwa [him]
      · intro s₁ _ s₂ _ heq
        exact liftBoundary_injective hN (congr_arg Prod.fst heq)
      · intro p hp
        have heps := (mem_filter.mp hp).2
        have hb := (mem_filter.mp (mem_filter.mp hp).1).2
        have hP := (mem_filter.mp (mem_filter.mp (mem_filter.mp hp).1).1).2
        obtain ⟨hj0, s, hs⟩ := exists_liftBoundary_of_boundary hN p.1 p.2 hb heps
        refine ⟨s, ?_, Prod.ext hs hj0.symm⟩
        refine mem_filter.mpr ⟨mem_univ _, ?_⟩
        dsimp only [P] at hP
        rw [← hs, hj0] at hP
        have him : (Finset.univ.erase (0 : Fin (n + 2))).image (fun t => L ((liftBoundary hN s).vert t)) =
            Finset.univ.image (fun t => L' (s.vert t)) := by
          have h1 : (Finset.univ.erase (0 : Fin (n + 2))).image (fun t => L ((liftBoundary hN s).vert t)) =
              ((Finset.univ.erase (0 : Fin (n + 2))).image (liftBoundary hN s).vert).image L := by
            rw [Finset.image_image]; rfl
          rw [h1, liftBoundary_face_image hN s, Finset.image_image]; rfl
        rwa [← him]
    have hcard_neg' : NegSimps.card = BdyNeg.card := by
      refine Finset.card_bij (fun s _ => ((liftBoundary hN s).neg, (0 : Fin (n + 2)))) ?_ ?_ ?_
      · intro s hs
        have hN' : IsNegAltSet (n + 1) (Finset.univ.image (fun t => L' (s.vert t))) := (mem_filter.mp hs).2
        have hbd : IsBoundaryFace (liftBoundary hN s).neg 0 := by
          simpa [IsBoundaryFace, KSimplex.neg] using liftBoundary_isBoundary hN s
        have heps : (liftBoundary hN s).neg.eps (Fin.last n) = false := by
          simp [KSimplex.neg, liftBoundary_eps_last]
        refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩, hbd⟩, heps⟩
        dsimp only [P]
        have him : (Finset.univ.erase (0 : Fin (n + 2))).image (fun t => L ((liftBoundary hN s).neg.vert t)) =
            (Finset.univ.image (fun t => L' (s.vert t))).image Neg.neg := by
          ext y
          simp only [mem_image, mem_erase, mem_univ, true_and, and_true, KSimplex.neg_vert]
          constructor
          · rintro ⟨t, ht0, rfl⟩
            have hpos : 0 < t.val := by by_contra h; apply ht0; ext; dsimp; omega
            let t' : Fin (n + 1) := ⟨t.val - 1, by have := t.isLt; omega⟩
            have ht_eq : t'.succ = t := Fin.ext (by dsimp [t']; omega)
            refine ⟨L' (s.vert t'), ⟨t', rfl⟩, ?_⟩
            rw [← ht_eq, liftBoundary_vert_succ hN s t']
            exact (hodd (liftV (s.vert t')) (hliftV_norm _ (s.vert_inBall t'))).symm
          · rintro ⟨_, ⟨t', rfl⟩, rfl⟩
            refine ⟨t'.succ, Fin.succ_ne_zero t', ?_⟩
            rw [liftBoundary_vert_succ hN s t']
            exact hodd (liftV (s.vert t')) (hliftV_norm _ (s.vert_inBall t'))
        rw [him]; exact hN'
      · intro s₁ _ s₂ _ heq
        have h1 : (liftBoundary hN s₁).neg = (liftBoundary hN s₂).neg := congr_arg Prod.fst heq
        have h2 : liftBoundary hN s₁ = liftBoundary hN s₂ := by
          have := congr_arg KSimplex.neg h1; simpa using this
        exact liftBoundary_injective hN h2
      · intro p hp
        have heps := (mem_filter.mp hp).2
        have hb := (mem_filter.mp (mem_filter.mp hp).1).2
        have hP := (mem_filter.mp (mem_filter.mp (mem_filter.mp hp).1).1).2
        have hb_neg : IsBoundaryFace p.1.neg p.2 := by simpa [IsBoundaryFace, KSimplex.neg] using hb
        have heps_neg : p.1.neg.eps (Fin.last n) = true := by simp [KSimplex.neg, heps]
        obtain ⟨hj0, s, hs⟩ := exists_liftBoundary_of_boundary hN p.1.neg p.2 hb_neg heps_neg
        have hs' : (liftBoundary hN s).neg = p.1 := by rw [hs, KSimplex.neg_neg]
        refine ⟨s, ?_, Prod.ext hs' hj0.symm⟩
        refine mem_filter.mpr ⟨mem_univ _, ?_⟩
        dsimp only [P] at hP
        rw [← hs', hj0] at hP
        have him : (Finset.univ.erase (0 : Fin (n + 2))).image (fun t => L ((liftBoundary hN s).neg.vert t)) =
            (Finset.univ.image (fun t => L' (s.vert t))).image Neg.neg := by
          ext y
          simp only [mem_image, mem_erase, mem_univ, true_and, and_true, KSimplex.neg_vert]
          constructor
          · rintro ⟨t, ht0, rfl⟩
            have hpos : 0 < t.val := by by_contra h; apply ht0; ext; dsimp; omega
            let t' : Fin (n + 1) := ⟨t.val - 1, by have := t.isLt; omega⟩
            have ht_eq : t'.succ = t := Fin.ext (by dsimp [t']; omega)
            refine ⟨L' (s.vert t'), ⟨t', rfl⟩, ?_⟩
            rw [← ht_eq, liftBoundary_vert_succ hN s t']
            exact (hodd (liftV (s.vert t')) (hliftV_norm _ (s.vert_inBall t'))).symm
          · rintro ⟨_, ⟨t', rfl⟩, rfl⟩
            refine ⟨t'.succ, Fin.succ_ne_zero t', ?_⟩
            rw [liftBoundary_vert_succ hN s t']
            exact hodd (liftV (s.vert t')) (hliftV_norm _ (s.vert_inBall t'))
        rw [him] at hP; exact hP
    have halt_split : AltSimps.card = PosSimps.card + NegSimps.card := by
      rw [← card_union_of_disjoint]
      · congr 1; ext s; dsimp only [AltSimps, PosSimps, NegSimps]; simp only [mem_union, mem_filter, mem_univ, true_and]; rfl
      · rw [Finset.disjoint_left]; intro s hp hn'
        exact isPosAltSet_disjoint_isNegAltSet (Nat.succ_pos n) (mem_filter.mp hp).2 (mem_filter.mp hn').2
    have hbdy_eq : BdyPairs.card = AltSimps.card := by
      rw [hbdy_split, ← hcard_pos', ← hcard_neg', halt_split]
    have hih : Odd AltSimps.card := ky_fan_lemma n N hN L' hL'_ne hL'_odd hL'_no
    have hodd_all : Odd AllPairs.card := by
      rw [hsplit, hbdy_eq]
      exact Even.add_odd heven_int hih
    have hmod2 : AllPairs.card % 2 =
        (Finset.univ.filter (fun s : KSimplex (n + 1) N =>
          IsAltSet (n + 2) (Finset.univ.image (fun t => L (s.vert t))))).card % 2 := by
      rw [hsum_card, Finset.card_filter]
      have hsum_mod : ∀ (S : Finset (KSimplex (n + 1) N)) (f g : KSimplex (n + 1) N → ℕ),
          (∀ s ∈ S, f s % 2 = g s % 2) → (∑ s ∈ S, f s) % 2 = (∑ s ∈ S, g s) % 2 := by
        intro S f g hfg
        induction S using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, Nat.add_mod, Nat.add_mod (g a),
            hfg a (mem_insert_self _ _), ih (fun x hx => hfg x (mem_insert_of_mem hx))]
      refine hsum_mod Finset.univ _ _ (fun s _ => ?_)
      have hfp := face_parity_lemma hn (fun t => L (s.vert t))
        (fun t => hne _ (s.vert_inBall t)) (fun t₁ t₂ => hno s t₁ t₂)
      by_cases halt : IsAltSet (n + 2) (Finset.univ.image (fun t => L (s.vert t)))
      · rw [if_pos halt]
        have hodd_s := hfp.mpr halt
        exact Nat.odd_iff.mp hodd_s
      · rw [if_neg halt]
        have hev_s : ¬ Odd (Finset.univ.filter (fun j : Fin (n + 2) =>
            IsPosAltSet (n + 1) ((Finset.univ.erase j).image (fun t => L (s.vert t))))).card :=
          fun h => halt (hfp.mp h)
        have hev_s' := Nat.not_odd_iff_even.mp hev_s
        exact Nat.even_iff.mp hev_s'
    rw [Nat.odd_iff] at hodd_all ⊢
    exact hmod2.symm.trans hodd_all

open Classical in
/-- Octahedral Tucker's Lemma: any antipodal labeling `L : (Fin n → ℤ) → ℤ` of the `ℓ₁`-ball of radius `N ≥ 1`
taking values in `{±1, ..., ±n}` has a complementary edge in some Kuhn simplex! -/
theorem tucker_octahedral {n N : ℕ} (hN : 0 < N)
    (L : (Fin n → ℤ) → ℤ)
    (hval : ∀ v : Fin n → ℤ, (∑ i, (v i).natAbs) ≤ N → 0 < (L v).natAbs ∧ (L v).natAbs ≤ n)
    (hodd : ∀ v : Fin n → ℤ, (∑ i, (v i).natAbs) = N → L (-v) = -L v) :
    ∃ (s : KSimplex n N) (t₁ t₂ : Fin (n + 1)), L (s.vert t₁) + L (s.vert t₂) = 0 := by
  by_contra hno
  push Not at hno
  have hne : ∀ v, (∑ i, (v i).natAbs) ≤ N → L v ≠ 0 := by
    intro v hv
    have := (hval v hv).1
    exact Int.natAbs_pos.mp this
  have hodd_card := ky_fan_lemma n N hN L hne hodd hno
  have hpos_card : 0 < (Finset.univ.filter (fun s : KSimplex n N =>
      IsAltSet (n + 1) (Finset.univ.image (fun t => L (s.vert t))))).card := by
    rcases hodd_card with ⟨k, hk⟩; omega
  obtain ⟨s, hs⟩ := Finset.card_pos.mp hpos_card
  have halt : IsAltSet (n + 1) (Finset.univ.image (fun t => L (s.vert t))) :=
    (mem_filter.mp hs).2
  have hcard_eq : (Finset.univ.image (fun t => (L (s.vert t)).natAbs)).card = n + 1 := by
    have habs_of_pos : ∀ (S : Finset ℤ), IsPosAltSet (n + 1) S → (S.image Int.natAbs).card = n + 1 := by
      intro S ⟨a, ha, _, hS⟩
      rw [hS, Finset.image_image]
      have hfun : (Int.natAbs ∘ fun i : Fin (n + 1) => (-1 : ℤ) ^ i.val * (a i : ℤ)) = a := by
        ext i; simp [Int.natAbs_mul]
      rw [hfun, card_image_of_injective _ ha.injective, card_univ, Fintype.card_fin]
    have h1 : Finset.univ.image (fun t => (L (s.vert t)).natAbs) =
        (Finset.univ.image (fun t => L (s.vert t))).image Int.natAbs := by
      rw [Finset.image_image]; rfl
    rw [h1]
    rcases halt with hp | hn'
    · exact habs_of_pos _ hp
    · have h2 := habs_of_pos _ hn'
      have h3 : ((Finset.univ.image (fun t => L (s.vert t))).image Neg.neg).image Int.natAbs =
          (Finset.univ.image (fun t => L (s.vert t))).image Int.natAbs := by
        rw [Finset.image_image]; congr 1; ext x; simp
      rwa [h3] at h2
  have hsub : Finset.univ.image (fun t => (L (s.vert t)).natAbs) ⊆ Finset.Icc 1 n := by
    intro m hm
    rcases mem_image.mp hm with ⟨t, _, rfl⟩
    have hv := hval (s.vert t) (s.vert_inBall t)
    exact mem_Icc.mpr ⟨hv.1, hv.2⟩
  have hle := Finset.card_le_card hsub
  rw [hcard_eq, Nat.card_Icc] at hle
  omega


/-! ### Part 2: Continuous Borsuk-Ulam on the `ℓ₁`-ball -/

section TopologyParts

open Set Filter Topology

/-- The closed `ℓ₁`-unit ball in `Fin n → ℝ`. -/
def l1Ball (n : ℕ) : Set (Fin n → ℝ) :=
  {x | (∑ i : Fin n, |x i|) ≤ 1}

/-- The `ℓ₁`-unit sphere in `Fin n → ℝ`. -/
def l1Sphere (n : ℕ) : Set (Fin n → ℝ) :=
  {x | (∑ i : Fin n, |x i|) = 1}

lemma l1Norm_continuous (n : ℕ) : Continuous (fun x : Fin n → ℝ => ∑ i : Fin n, |x i|) :=
  continuous_finsetSum _ fun i _ => continuous_abs.comp (continuous_apply i)

lemma isClosed_l1Ball (n : ℕ) : IsClosed (l1Ball n) :=
  isClosed_le (l1Norm_continuous n) continuous_const

lemma isClosed_l1Sphere (n : ℕ) : IsClosed (l1Sphere n) :=
  isClosed_eq (l1Norm_continuous n) continuous_const

lemma l1Ball_subset_closedBall (n : ℕ) : l1Ball n ⊆ Metric.closedBall 0 1 := by
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right]
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  rw [Real.norm_eq_abs]
  have hle : |x i| ≤ ∑ j : Fin n, |x j| :=
    Finset.single_le_sum (f := fun j => |x j|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)
  exact le_trans hle hx

lemma isCompact_l1Ball (n : ℕ) : IsCompact (l1Ball n) :=
  (isCompact_closedBall (0 : Fin n → ℝ) 1).of_isClosed_subset (isClosed_l1Ball n)
    (l1Ball_subset_closedBall n)

lemma isCompact_l1Sphere (n : ℕ) : IsCompact (l1Sphere n) :=
  (isCompact_l1Ball n).of_isClosed_subset (isClosed_l1Sphere n) (fun _ hx => le_of_eq hx)

lemma zero_mem_l1Ball (n : ℕ) : (0 : Fin n → ℝ) ∈ l1Ball n := by
  simp [l1Ball]

lemma l1Sphere_nonempty {n : ℕ} (hn : 0 < n) : (l1Sphere n).Nonempty := by
  let e0 : Fin n → ℝ := fun i => if i = ⟨0, hn⟩ then 1 else 0
  refine ⟨e0, ?_⟩
  have hsum : (∑ i : Fin n, |e0 i|) = ∑ i : Fin n, if i = ⟨0, hn⟩ then (1 : ℝ) else 0 :=
    Finset.sum_congr rfl fun i _ => by dsimp only [e0]; split_ifs <;> simp
  simp [l1Sphere, hsum]

/-- Smallest coordinate index achieving the maximum absolute value of `y : Fin n → ℝ`. -/
noncomputable def maxAbsIdx {n : ℕ} (hn : 0 < n) (y : Fin n → ℝ) : Fin n :=
  have hne : (Finset.univ.filter (fun i : Fin n => ∀ j : Fin n, |y j| ≤ |y i|)).Nonempty := by
    have hu : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (fun j => |y j|) hu
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, fun j => hi j (Finset.mem_univ j)⟩⟩
  (Finset.univ.filter (fun i : Fin n => ∀ j : Fin n, |y j| ≤ |y i|)).min' hne

lemma maxAbsIdx_spec {n : ℕ} (hn : 0 < n) (y : Fin n → ℝ) (j : Fin n) :
    |y j| ≤ |y (maxAbsIdx hn y)| := by
  have hm : maxAbsIdx hn y ∈ Finset.univ.filter (fun i : Fin n => ∀ k : Fin n, |y k| ≤ |y i|) :=
    Finset.min'_mem _ _
  exact (Finset.mem_filter.mp hm).2 j

lemma maxAbsIdx_abs_eq_norm {n : ℕ} (hn : 0 < n) (y : Fin n → ℝ) :
    |y (maxAbsIdx hn y)| = ‖y‖ := by
  apply le_antisymm
  · rw [← Real.norm_eq_abs]; exact norm_le_pi_norm y _
  · rw [pi_norm_le_iff_of_nonneg (abs_nonneg _)]
    intro j; rw [Real.norm_eq_abs]; exact maxAbsIdx_spec hn y j

lemma maxAbsIdx_neg {n : ℕ} (hn : 0 < n) (y : Fin n → ℝ) :
    maxAbsIdx hn (-y) = maxAbsIdx hn y := by
  unfold maxAbsIdx
  simp only [Pi.neg_apply, abs_neg]

/-- Continuous Borsuk-Ulam theorem on the `ℓ₁`-unit ball:
there is no continuous nonvanishing map `G : l1Ball n → Fin n → ℝ` that is odd on `l1Sphere n`. -/
theorem borsuk_ulam_l1_ball {n : ℕ} (hn : 0 < n)
    (G : (Fin n → ℝ) → (Fin n → ℝ))
    (hcont : ContinuousOn G (l1Ball n))
    (hodd : ∀ x ∈ l1Sphere n, G (-x) = -G x)
    (hzero : ∀ x ∈ l1Ball n, G x ≠ 0) :
    False := by
  have hcomp : IsCompact (l1Ball n) := isCompact_l1Ball n
  have hneB : (l1Ball n).Nonempty := ⟨0, zero_mem_l1Ball n⟩
  have hnorm_cont : ContinuousOn (fun x => ‖G x‖) (l1Ball n) := continuous_norm.comp_continuousOn hcont
  obtain ⟨x₀, hx₀, hmin⟩ := hcomp.exists_isMinOn hneB hnorm_cont
  set η : ℝ := ‖G x₀‖
  have hη_pos : 0 < η := norm_pos_iff.mpr (hzero x₀ hx₀)
  have hη_le : ∀ x ∈ l1Ball n, η ≤ ‖G x‖ := fun x hx => hmin hx
  have hunif : UniformContinuousOn G (l1Ball n) := hcomp.uniformContinuousOn_of_continuous hcont
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp hunif η hη_pos
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 / δ)
  let N : ℕ := N₀ + 1
  have hN_pos : 0 < N := Nat.succ_pos N₀
  have hN_real_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have h2N_lt : (2 : ℝ) / (N : ℝ) < δ := by
    rw [div_lt_iff₀ hN_real_pos]
    have h1 : (2 : ℝ) / δ < (N : ℝ) := lt_of_lt_of_le hN₀ (by exact_mod_cast Nat.le_succ N₀)
    have h2 : (2 : ℝ) < (N : ℝ) * δ := by
      have := (div_lt_iff₀ hδ_pos).mp h1; linarith
    linarith
  let scale : (Fin n → ℤ) → (Fin n → ℝ) := fun v i => (v i : ℝ) / (N : ℝ)
  have hscale_norm : ∀ v : Fin n → ℤ,
      (∑ i : Fin n, |scale v i|) = ((∑ i : Fin n, (v i).natAbs : ℕ) : ℝ) / (N : ℝ) := by
    intro v
    simp only [scale, abs_div, abs_of_pos hN_real_pos, ← Finset.sum_div]
    congr 1
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  have hscale_inBall : ∀ v : Fin n → ℤ, (∑ i, (v i).natAbs) ≤ N → scale v ∈ l1Ball n := by
    intro v hv
    show (∑ i : Fin n, |scale v i|) ≤ 1
    rw [hscale_norm, div_le_one hN_real_pos]
    exact_mod_cast hv
  have hscale_onSphere : ∀ v : Fin n → ℤ, (∑ i, (v i).natAbs) = N → scale v ∈ l1Sphere n := by
    intro v hv
    show (∑ i : Fin n, |scale v i|) = 1
    rw [hscale_norm, hv, div_self (ne_of_gt hN_real_pos)]
  have hscale_neg : ∀ v : Fin n → ℤ, scale (-v) = -scale v := by
    intro v; ext i; simp [scale, neg_div]
  let L : (Fin n → ℤ) → ℤ := fun v =>
    let idx := maxAbsIdx hn (G (scale v))
    if 0 ≤ G (scale v) idx then ((idx.val + 1 : ℕ) : ℤ) else -((idx.val + 1 : ℕ) : ℤ)
  have hval : ∀ v : Fin n → ℤ, (∑ i, (v i).natAbs) ≤ N → 0 < (L v).natAbs ∧ (L v).natAbs ≤ n := by
    intro v _
    dsimp only [L]
    set idx := maxAbsIdx hn (G (scale v))
    split_ifs <;> simp only [Int.natAbs_neg, Int.natAbs_natCast] <;> exact ⟨Nat.succ_pos _, idx.isLt⟩
  have hoddL : ∀ v : Fin n → ℤ, (∑ i, (v i).natAbs) = N → L (-v) = -L v := by
    intro v hv
    have hs : scale v ∈ l1Sphere n := hscale_onSphere v hv
    have hb : scale v ∈ l1Ball n := le_of_eq hs
    have hGneg : G (scale (-v)) = -G (scale v) := by rw [hscale_neg, hodd _ hs]
    dsimp only [L]
    rw [hGneg, maxAbsIdx_neg hn (G (scale v))]
    set idx := maxAbsIdx hn (G (scale v))
    have hnz : G (scale v) idx ≠ 0 := by
      intro h0
      have hnorm0 : ‖G (scale v)‖ = 0 := by rw [← maxAbsIdx_abs_eq_norm hn, h0, abs_zero]
      exact hzero _ hb (norm_eq_zero.mp hnorm0)
    simp only [Pi.neg_apply]
    by_cases hpos : 0 ≤ G (scale v) idx
    · have hgt : 0 < G (scale v) idx := lt_of_le_of_ne hpos hnz.symm
      rw [if_pos hpos, if_neg (by linarith)]
    · rw [if_neg hpos, if_pos (by linarith), neg_neg]
  obtain ⟨s, t₁, t₂, hcomp_edge⟩ := tucker_octahedral hN_pos L hval hoddL
  set v₁ := s.vert t₁
  set v₂ := s.vert t₂
  have hx₁ : scale v₁ ∈ l1Ball n := hscale_inBall v₁ (s.vert_inBall t₁)
  have hx₂ : scale v₂ ∈ l1Ball n := hscale_inBall v₂ (s.vert_inBall t₂)
  have hdist_x : dist (scale v₁) (scale v₂) < δ := by
    rw [dist_eq_norm]
    have hle : ‖scale v₁ - scale v₂‖ ≤ (2 : ℝ) / (N : ℝ) := by
      rw [pi_norm_le_iff_of_nonneg (by positivity)]
      intro i
      rw [Pi.sub_apply, Real.norm_eq_abs]
      dsimp only [scale]
      rw [← sub_div, abs_div, abs_of_pos hN_real_pos]
      apply div_le_div_of_nonneg_right _ (le_of_lt hN_real_pos)
      have h2 := s.vert_dist_le_two t₁ t₂ i
      have hcast : |(v₁ i : ℝ) - (v₂ i : ℝ)| = ((|v₁ i - v₂ i| : ℤ) : ℝ) := by
        rw [← Int.cast_sub, ← Int.cast_abs]
      rw [hcast]
      exact_mod_cast h2
    exact lt_of_le_of_lt hle h2N_lt
  have hdist_G : dist (G (scale v₁)) (G (scale v₂)) < η := hδ _ hx₁ _ hx₂ hdist_x
  set i₁ := maxAbsIdx hn (G (scale v₁))
  set i₂ := maxAbsIdx hn (G (scale v₂))
  have hnat_eq : (L v₁).natAbs = (L v₂).natAbs := by
    have : L v₁ = -L v₂ := by omega
    rw [this, Int.natAbs_neg]
  have hi_eq : i₁ = i₂ := by
    dsimp only [L] at hnat_eq
    have h1 : (if 0 ≤ G (scale v₁) i₁ then ((i₁.val + 1 : ℕ) : ℤ) else -((i₁.val + 1 : ℕ) : ℤ)).natAbs = i₁.val + 1 := by
      split_ifs <;> simp only [Int.natAbs_neg, Int.natAbs_natCast]
    have h2 : (if 0 ≤ G (scale v₂) i₂ then ((i₂.val + 1 : ℕ) : ℤ) else -((i₂.val + 1 : ℕ) : ℤ)).natAbs = i₂.val + 1 := by
      split_ifs <;> simp only [Int.natAbs_neg, Int.natAbs_natCast]
    rw [h1, h2] at hnat_eq
    exact Fin.ext (by omega)
  have hge₁ : η ≤ |G (scale v₁) i₁| := by
    rw [maxAbsIdx_abs_eq_norm hn]; exact hη_le _ hx₁
  have hge₂ : η ≤ |G (scale v₂) i₁| := by
    rw [hi_eq, maxAbsIdx_abs_eq_norm hn]; exact hη_le _ hx₂
  have hdiff_lt : |G (scale v₁) i₁ - G (scale v₂) i₁| < η := by
    have hle : |G (scale v₁) i₁ - G (scale v₂) i₁| ≤ dist (G (scale v₁)) (G (scale v₂)) := by
      rw [dist_eq_norm, ← Real.norm_eq_abs, ← Pi.sub_apply]
      exact norm_le_pi_norm (G (scale v₁) - G (scale v₂)) i₁
    exact lt_of_le_of_lt hle hdist_G
  change (if 0 ≤ G (scale v₁) i₁ then ((i₁.val + 1 : ℕ) : ℤ) else -((i₁.val + 1 : ℕ) : ℤ)) +
      (if 0 ≤ G (scale v₂) i₂ then ((i₂.val + 1 : ℕ) : ℤ) else -((i₂.val + 1 : ℕ) : ℤ)) = 0 at hcomp_edge
  rw [← hi_eq] at hcomp_edge
  by_cases h1 : 0 ≤ G (scale v₁) i₁ <;> by_cases h2 : 0 ≤ G (scale v₂) i₁
  · rw [if_pos h1, if_pos h2] at hcomp_edge; omega
  · rw [abs_of_nonneg h1] at hge₁
    rw [abs_of_neg (lt_of_not_ge h2)] at hge₂
    have : G (scale v₁) i₁ - G (scale v₂) i₁ ≥ 2 * η := by linarith
    have : |G (scale v₁) i₁ - G (scale v₂) i₁| ≥ 2 * η := by
      rw [abs_of_nonneg (by linarith)]; linarith
    linarith
  · rw [abs_of_neg (lt_of_not_ge h1)] at hge₁
    rw [abs_of_nonneg h2] at hge₂
    have : G (scale v₂) i₁ - G (scale v₁) i₁ ≥ 2 * η := by linarith
    have : |G (scale v₁) i₁ - G (scale v₂) i₁| ≥ 2 * η := by
      rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
    linarith
  · rw [if_neg h1, if_neg h2] at hcomp_edge; omega

/-! ### Part 3: Brouwer's Invariance of Domain -/

/-- Brouwer's Invariance of Domain on `Fin n → ℝ`:
an injective continuous map from an open subset of `ℝⁿ` into `ℝⁿ` has open image. -/
theorem invariance_of_domain {n : ℕ} {U : Set (Fin n → ℝ)} (hU : IsOpen U)
    {f : (Fin n → ℝ) → (Fin n → ℝ)} (hcont : ContinuousOn f U)
    (hinj : Set.InjOn f U) :
    IsOpen (f '' U) := by
  by_cases hn : n = 0
  · subst hn
    by_cases hempty : (f '' U) = ∅
    · rw [hempty]; exact isOpen_empty
    · obtain ⟨y, hy⟩ := Set.nonempty_iff_ne_empty.mpr hempty
      have huniv : f '' U = Set.univ := by
        ext z; simp only [Set.mem_univ, iff_true]
        have : z = y := Subsingleton.elim z y
        rwa [this]
      rw [huniv]; exact isOpen_univ
  have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
  rw [Metric.isOpen_iff]
  rintro y₀ ⟨x₀, hx₀, rfl⟩
  obtain ⟨r', hr'_pos, hr'⟩ := Metric.isOpen_iff.mp hU x₀ hx₀
  set r : ℝ := r' / 2
  have hr_pos : 0 < r := half_pos hr'_pos
  have hsub_U : ∀ x ∈ l1Ball n, x₀ + r • x ∈ U := by
    intro x hx
    apply hr'
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (le_of_lt hr_pos)]
    have hx1 : ‖x‖ ≤ 1 := by
      have := l1Ball_subset_closedBall n hx
      rwa [Metric.mem_closedBall, dist_zero_right] at this
    calc r * ‖x‖ ≤ r * 1 := mul_le_mul_of_nonneg_left hx1 (le_of_lt hr_pos)
      _ = r := mul_one r
      _ < r' := half_lt_self hr'_pos
  let g : (Fin n → ℝ) → (Fin n → ℝ) := fun x => f (x₀ + r • x) - f x₀
  have hg0 : g 0 = 0 := by simp [g]
  have hg_cont : ContinuousOn g (l1Ball n) := by
    have haff : Continuous (fun x : Fin n → ℝ => x₀ + r • x) :=
      continuous_const.add (continuous_id.const_smul r)
    exact (hcont.comp haff.continuousOn (fun x hx => hsub_U x hx)).sub continuousOn_const
  have hg_inj : Set.InjOn g (l1Ball n) := by
    intro x₁ hx₁ x₂ hx₂ hEq
    dsimp only [g] at hEq
    have hfeq : f (x₀ + r • x₁) = f (x₀ + r • x₂) := sub_left_inj.mp hEq
    have haff_eq : x₀ + r • x₁ = x₀ + r • x₂ := hinj (hsub_U x₁ hx₁) (hsub_U x₂ hx₂) hfeq
    exact smul_right_injective (Fin n → ℝ) (ne_of_gt hr_pos) (add_left_cancel haff_eq)
  have hg_sph_nz : ∀ x ∈ l1Sphere n, g x ≠ 0 := by
    intro x hx h0
    have hxeq : x = 0 := hg_inj (le_of_eq hx) (zero_mem_l1Ball n) (h0.trans hg0.symm)
    rw [hxeq] at hx
    simp [l1Sphere] at hx
  have hnorm_g_cont : ContinuousOn (fun x => ‖g x‖) (l1Sphere n) :=
    continuous_norm.comp_continuousOn (hg_cont.mono (fun _ hx => le_of_eq hx))
  obtain ⟨u₀, hu₀, hmin_g⟩ := (isCompact_l1Sphere n).exists_isMinOn (l1Sphere_nonempty hn_pos) hnorm_g_cont
  set δ : ℝ := ‖g u₀‖
  have hδ_pos : 0 < δ := norm_pos_iff.mpr (hg_sph_nz u₀ hu₀)
  refine ⟨δ, hδ_pos, ?_⟩
  intro y hy
  set w : Fin n → ℝ := y - f x₀
  have hw_lt : ‖w‖ < δ := by rwa [Metric.mem_ball, dist_eq_norm] at hy
  suffices hmem : w ∈ g '' l1Ball n by
    rcases hmem with ⟨x, hx, hgx⟩
    refine ⟨x₀ + r • x, hsub_U x hx, ?_⟩
    dsimp only [g, w] at hgx
    exact sub_left_inj.mp hgx
  by_contra hw_not_mem
  let s : (Fin n → ℝ) → ℝ := fun x => 3 * ∑ i : Fin n, |x i|
  have hs_cont : Continuous s := continuous_const.mul (l1Norm_continuous n)
  have hs_neg : ∀ x, s (-x) = s x := fun x => by simp [s, abs_neg]
  let H1 : (Fin n → ℝ) → (Fin n → ℝ) := fun x => g ((3 : ℝ) • x) - w
  let H2 : (Fin n → ℝ) → (Fin n → ℝ) := fun x => g (((3 : ℝ) / s x) • x) - (2 - s x) • w
  let H3 : (Fin n → ℝ) → (Fin n → ℝ) := fun x =>
    g (((3 : ℝ) / (s x * (s x - 1))) • x) - g (((3 * (2 - s x)) / (s x * (s x - 1))) • x)
  let H : (Fin n → ℝ) → (Fin n → ℝ) := fun x =>
    if s x ≤ 1 then H1 x else if s x ≤ 2 then H2 x else H3 x
  -- Helpers for `l1Ball` membership of scaled vectors
  have hsmul_l1 : ∀ (c : ℝ) (x : Fin n → ℝ), (∑ i : Fin n, |(c • x) i|) = |c| * ∑ i : Fin n, |x i| := by
    intro c x
    simp only [Pi.smul_apply, smul_eq_mul, abs_mul, ← Finset.mul_sum]
  have hH_odd : ∀ x ∈ l1Sphere n, H (-x) = -H x := by
    intro x hx
    have hsx : s x = 3 := by dsimp only [s]; rw [hx]; ring
    have hsnx : s (-x) = 3 := by rw [hs_neg, hsx]
    dsimp only [H]
    rw [if_neg (by linarith), if_neg (by linarith), if_neg (by linarith), if_neg (by linarith)]
    dsimp only [H3]
    rw [hsx, hsnx]
    have h1 : (3 : ℝ) / (3 * (3 - 1)) = (1 : ℝ) / 2 := by norm_num
    have h2 : (3 * (2 - 3 : ℝ)) / (3 * (3 - 1)) = -((1 : ℝ) / 2) := by norm_num
    rw [h1, h2, smul_neg, smul_neg, neg_smul, neg_neg, neg_sub]
  have hH_nz : ∀ x ∈ l1Ball n, H x ≠ 0 := by
    intro x hx
    have hs_le3 : s x ≤ 3 := by
      dsimp only [s]; have : (∑ i : Fin n, |x i|) ≤ 1 := hx; linarith
    dsimp only [H]
    by_cases h1 : s x ≤ 1
    · rw [if_pos h1]
      dsimp only [H1]
      intro h0
      apply hw_not_mem
      refine ⟨(3 : ℝ) • x, ?_, sub_eq_zero.mp h0⟩
      show (∑ i : Fin n, |((3 : ℝ) • x) i|) ≤ 1
      rw [hsmul_l1, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
      exact h1
    · rw [if_neg h1]
      have hs_pos : 0 < s x := by linarith
      by_cases h2 : s x ≤ 2
      · rw [if_pos h2]
        dsimp only [H2]
        have hu_sph : ((3 : ℝ) / s x) • x ∈ l1Sphere n := by
          show (∑ i : Fin n, |(((3 : ℝ) / s x) • x) i|) = 1
          rw [hsmul_l1, abs_of_pos (div_pos (by norm_num) hs_pos)]
          dsimp only [s] at hs_pos ⊢
          have hsum_ne : (∑ i : Fin n, |x i|) ≠ 0 := by linarith
          field_simp
        have hgu : δ ≤ ‖g (((3 : ℝ) / s x) • x)‖ := hmin_g hu_sph
        have h2s_le1 : 0 ≤ 2 - s x ∧ 2 - s x ≤ 1 := ⟨by linarith, by linarith⟩
        have hnw : ‖(2 - s x) • w‖ < δ := by
          rw [norm_smul, Real.norm_of_nonneg h2s_le1.1]
          calc (2 - s x) * ‖w‖ ≤ 1 * ‖w‖ := mul_le_mul_of_nonneg_right h2s_le1.2 (norm_nonneg w)
            _ = ‖w‖ := one_mul _
            _ < δ := hw_lt
        intro h0
        have heq : g (((3 : ℝ) / s x) • x) = (2 - s x) • w := sub_eq_zero.mp h0
        rw [heq] at hgu
        linarith
      · rw [if_neg h2]
        dsimp only [H3]
        have hs_gt2 : 2 < s x := lt_of_not_ge h2
        have hden_pos : 0 < s x * (s x - 1) := mul_pos (by linarith) (by linarith)
        have ha_in : ((3 : ℝ) / (s x * (s x - 1))) • x ∈ l1Ball n := by
          show (∑ i : Fin n, |(((3 : ℝ) / (s x * (s x - 1))) • x) i|) ≤ 1
          rw [hsmul_l1, abs_of_pos (div_pos (by norm_num) hden_pos)]
          have hsum_eq : (∑ i : Fin n, |x i|) = s x / 3 := by dsimp only [s]; ring
          rw [hsum_eq]
          have : (3 : ℝ) / (s x * (s x - 1)) * (s x / 3) = 1 / (s x - 1) := by field_simp
          rw [this, div_le_one (by linarith)]; linarith
        have hb_in : ((3 * (2 - s x)) / (s x * (s x - 1))) • x ∈ l1Ball n := by
          show (∑ i : Fin n, |(((3 * (2 - s x)) / (s x * (s x - 1))) • x) i|) ≤ 1
          rw [hsmul_l1, abs_div, abs_of_pos hden_pos, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3),
            abs_of_neg (by linarith : 2 - s x < 0)]
          have hsum_eq : (∑ i : Fin n, |x i|) = s x / 3 := by dsimp only [s]; ring
          rw [hsum_eq]
          have : 3 * -(2 - s x) / (s x * (s x - 1)) * (s x / 3) = (s x - 2) / (s x - 1) := by field_simp; ring
          rw [this, div_le_one (by linarith)]; linarith
        intro h0
        have heq := hg_inj ha_in hb_in (sub_eq_zero.mp h0)
        have hdiff_zero : (((3 : ℝ) / (s x * (s x - 1))) - ((3 * (2 - s x)) / (s x * (s x - 1)))) • x = 0 := by
          rw [sub_smul, heq, sub_self]
        have hcoeff : ((3 : ℝ) / (s x * (s x - 1))) - ((3 * (2 - s x)) / (s x * (s x - 1))) = 3 / s x := by
          have hs0 : s x ≠ 0 := by linarith
          have hs1 : s x - 1 ≠ 0 := by linarith
          field_simp; ring
        rw [hcoeff] at hdiff_zero
        have hx0 : x = 0 := (smul_eq_zero.mp hdiff_zero).resolve_left (ne_of_gt (div_pos (by norm_num) (by linarith)))
        rw [hx0] at hs_gt2
        simp [s] at hs_gt2; linarith
  have hH_cont : ContinuousOn H (l1Ball n) := by
    let S1 : Set (Fin n → ℝ) := l1Ball n ∩ {x | s x ≤ 1}
    let S2 : Set (Fin n → ℝ) := l1Ball n ∩ {x | 1 ≤ s x ∧ s x ≤ 2}
    let S3 : Set (Fin n → ℝ) := l1Ball n ∩ {x | 2 ≤ s x}
    have hS1_cl : IsClosed S1 := (isClosed_l1Ball n).inter (isClosed_le hs_cont continuous_const)
    have hS2_cl : IsClosed S2 := (isClosed_l1Ball n).inter
      ((isClosed_le continuous_const hs_cont).inter (isClosed_le hs_cont continuous_const))
    have hS3_cl : IsClosed S3 := (isClosed_l1Ball n).inter (isClosed_le continuous_const hs_cont)
    have hH1_cont : ContinuousOn H1 S1 := by
      have hmap : ContinuousOn (fun x => (3 : ℝ) • x) S1 := (continuous_id.const_smul (3 : ℝ)).continuousOn
      have hmaps : MapsTo (fun x => (3 : ℝ) • x) S1 (l1Ball n) := fun x hx => by
        show (∑ i : Fin n, |((3 : ℝ) • x) i|) ≤ 1
        rw [hsmul_l1, abs_of_pos (by norm_num : (0 : ℝ) < 3)]; exact hx.2
      exact (hg_cont.comp hmap hmaps).sub continuousOn_const
    have hH2_cont : ContinuousOn H2 S2 := by
      have hsc : ContinuousOn (fun x => (3 : ℝ) / s x) S2 :=
        continuousOn_const.div hs_cont.continuousOn (fun x hx => by linarith [hx.2.1])
      have hmap : ContinuousOn (fun x => ((3 : ℝ) / s x) • x) S2 := hsc.smul continuousOn_id
      have hmaps : MapsTo (fun x => ((3 : ℝ) / s x) • x) S2 (l1Ball n) := fun x hx => by
        show (∑ i : Fin n, |(((3 : ℝ) / s x) • x) i|) ≤ 1
        have hs_pos : 0 < s x := by linarith [hx.2.1]
        rw [hsmul_l1, abs_of_pos (div_pos (by norm_num) hs_pos)]
        dsimp only [s] at hs_pos ⊢
        have hsum_ne : (∑ i : Fin n, |x i|) ≠ 0 := by linarith
        rw [show 3 / (3 * ∑ i, |x i|) * ∑ i, |x i| = 1 by field_simp]
      exact (hg_cont.comp hmap hmaps).sub
        ((continuousOn_const.sub hs_cont.continuousOn).smul continuousOn_const)
    have hH3_cont : ContinuousOn H3 S3 := by
      have hden_cont : ContinuousOn (fun x => s x * (s x - 1)) S3 :=
        hs_cont.continuousOn.mul (hs_cont.continuousOn.sub continuousOn_const)
      have hden_ne : ∀ x ∈ S3, s x * (s x - 1) ≠ 0 := fun x hx => by
        have hx2 : 2 ≤ s x := hx.2
        exact mul_ne_zero (by linarith) (by linarith)
      have hmap1 : ContinuousOn (fun x => ((3 : ℝ) / (s x * (s x - 1))) • x) S3 :=
        (continuousOn_const.div hden_cont hden_ne).smul continuousOn_id
      have hmap2 : ContinuousOn (fun x => ((3 * (2 - s x)) / (s x * (s x - 1))) • x) S3 :=
        ((continuousOn_const.mul (continuousOn_const.sub hs_cont.continuousOn)).div hden_cont hden_ne).smul continuousOn_id
      have hmaps1 : MapsTo (fun x => ((3 : ℝ) / (s x * (s x - 1))) • x) S3 (l1Ball n) := fun x hx => by
        show (∑ i : Fin n, |(((3 : ℝ) / (s x * (s x - 1))) • x) i|) ≤ 1
        have hs2 : 2 ≤ s x := hx.2
        have hdp : 0 < s x * (s x - 1) := mul_pos (by linarith) (by linarith)
        rw [hsmul_l1, abs_of_pos (div_pos (by norm_num) hdp)]
        have hsum_eq : (∑ i : Fin n, |x i|) = s x / 3 := by dsimp only [s]; ring
        rw [hsum_eq, show (3 : ℝ) / (s x * (s x - 1)) * (s x / 3) = 1 / (s x - 1) by field_simp,
          div_le_one (by linarith)]
        linarith
      have hmaps2 : MapsTo (fun x => ((3 * (2 - s x)) / (s x * (s x - 1))) • x) S3 (l1Ball n) := fun x hx => by
        show (∑ i : Fin n, |(((3 * (2 - s x)) / (s x * (s x - 1))) • x) i|) ≤ 1
        have hs2 : 2 ≤ s x := hx.2
        have hdp : 0 < s x * (s x - 1) := mul_pos (by linarith) (by linarith)
        rw [hsmul_l1, abs_div, abs_of_pos hdp, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3),
          abs_of_nonpos (by linarith : 2 - s x ≤ 0)]
        have hsum_eq : (∑ i : Fin n, |x i|) = s x / 3 := by dsimp only [s]; ring
        rw [hsum_eq, show 3 * -(2 - s x) / (s x * (s x - 1)) * (s x / 3) = (s x - 2) / (s x - 1) by field_simp; ring,
          div_le_one (by linarith)]
        linarith
      exact (hg_cont.comp hmap1 hmaps1).sub (hg_cont.comp hmap2 hmaps2)
    have hH_eq1 : Set.EqOn H H1 S1 := fun x hx => by
      have hx2 : s x ≤ 1 := hx.2
      dsimp only [H]; rw [if_pos hx2]
    have hH_eq2 : Set.EqOn H H2 S2 := fun x hx => by
      dsimp only [H]
      by_cases h1 : s x ≤ 1
      · have hs1 : s x = 1 := le_antisymm h1 hx.2.1
        rw [if_pos h1]; dsimp only [H1, H2]; rw [hs1]; norm_num
      · rw [if_neg h1, if_pos hx.2.2]
    have hH_eq3 : Set.EqOn H H3 S3 := fun x hx => by
      dsimp only [H]
      have hx2 : 2 ≤ s x := hx.2
      by_cases h1 : s x ≤ 1
      · linarith
      · rw [if_neg h1]
        by_cases h2 : s x ≤ 2
        · have hs2 : s x = 2 := le_antisymm h2 hx.2
          rw [if_pos h2]; dsimp only [H2, H3]; rw [hs2]; norm_num [hg0]
        · rw [if_neg h2]
    have hcov : l1Ball n = (S1 ∪ S2) ∪ S3 := by
      ext x; simp only [S1, S2, S3, Set.mem_union, Set.mem_inter_iff]
      constructor
      · intro hx
        by_cases h1 : s x ≤ 1
        · exact Or.inl (Or.inl ⟨hx, h1⟩)
        · by_cases h2 : s x ≤ 2
          · exact Or.inl (Or.inr ⟨hx, le_of_not_ge h1, h2⟩)
          · exact Or.inr ⟨hx, le_of_not_ge h2⟩
      · rintro ((⟨hx, _⟩ | ⟨hx, _⟩) | ⟨hx, _⟩) <;> exact hx
    rw [hcov]
    have h12 : ContinuousOn H (S1 ∪ S2) :=
      (hH1_cont.congr hH_eq1).union_of_isClosed (hH2_cont.congr hH_eq2) hS1_cl hS2_cl
    exact h12.union_of_isClosed (hH3_cont.congr hH_eq3) (hS1_cl.union hS2_cl) hS3_cl
  exact borsuk_ulam_l1_ball hn_pos H hH_cont hH_odd hH_nz

/-! ### Part 4: Alexandrov's Mapping Lemma -/

theorem alexandrov_mapping_lemma :
    ∀ (n : ℕ) (A B : Type u) [TopologicalSpace A] [TopologicalSpace B]
    [T2Space A] [T2Space B] [FirstCountableTopology B]
    [ChartedSpace (Fin n → ℝ) A] [ChartedSpace (Fin n → ℝ) B]
    (f : A → B), Continuous f → Function.Injective f →
    (∀ b : B, ∃ a : A, f a ∈ connectedComponent b) →
    (∀ (a : ℕ → A) (b : B),
      Filter.Tendsto (f ∘ a) Filter.atTop (nhds b) →
      ∃ (a₀ : A) (s : ℕ → ℕ), f a₀ = b ∧ StrictMono s ∧
        Filter.Tendsto (a ∘ s) Filter.atTop (nhds a₀)) →
    Function.Surjective f := by
  intro n A B _ _ _ _ _ _ _ f hf_cont hf_inj hconn hseq
  -- Step 1: `Set.range f` is open in `B` by Brouwer's Invariance of Domain on local charts
  have hopen : IsOpen (Set.range f) := by
    rw [isOpen_iff_mem_nhds]
    rintro b ⟨a, rfl⟩
    let eA := chartAt (Fin n → ℝ) a
    let eB := chartAt (Fin n → ℝ) (f a)
    let W : Set A := eA.source ∩ f ⁻¹' eB.source
    have hW_open : IsOpen W := eA.open_source.inter (eB.open_source.preimage hf_cont)
    have haW : a ∈ W := ⟨mem_chart_source _ a, mem_chart_source _ (f a)⟩
    have hW_subA : W ⊆ eA.source := Set.inter_subset_left
    have hW_subB : f '' W ⊆ eB.source := by
      rintro _ ⟨x, hx, rfl⟩; exact hx.2
    let U : Set (Fin n → ℝ) := eA '' W
    have hU_open : IsOpen U := eA.isOpen_image_of_subset_source hW_open hW_subA
    have hU_subA : U ⊆ eA.target := by
      rintro _ ⟨x, hx, rfl⟩; exact eA.map_source (hW_subA hx)
    let φ : (Fin n → ℝ) → (Fin n → ℝ) := fun x => eB (f (eA.symm x))
    have hsymm_maps : MapsTo eA.symm U W := by
      rintro _ ⟨x, hx, rfl⟩
      rwa [eA.left_inv (hW_subA hx)]
    have hφ_cont : ContinuousOn φ U :=
      eB.continuousOn.comp (hf_cont.continuousOn.comp (eA.continuousOn_symm.mono hU_subA) hsymm_maps)
        (fun x hx => (hsymm_maps hx).2)
    have hφ_inj : Set.InjOn φ U := by
      intro x₁ hx₁ x₂ hx₂ hEq
      have h1 : f (eA.symm x₁) = f (eA.symm x₂) :=
        eB.injOn (hsymm_maps hx₁).2 (hsymm_maps hx₂).2 hEq
      have h2 : eA.symm x₁ = eA.symm x₂ := hf_inj h1
      exact eA.symm.injOn (hU_subA hx₁) (hU_subA hx₂) h2
    have hφU_open : IsOpen (φ '' U) := invariance_of_domain hU_open hφ_cont hφ_inj
    have hφU_eq : φ '' U = eB '' (f '' W) := by
      ext z
      constructor
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        exact ⟨f x, ⟨x, hx, rfl⟩, by dsimp only [φ]; rw [eA.left_inv (hW_subA hx)]⟩
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        exact ⟨eA x, ⟨x, hx, rfl⟩, by dsimp only [φ]; rw [eA.left_inv (hW_subA hx)]⟩
    have hfW_open : IsOpen (f '' W) := by
      have h1 : IsOpen (eB.symm '' (eB '' (f '' W))) :=
        eB.symm.isOpen_image_of_subset_source (hφU_eq ▸ hφU_open)
          (by rintro _ ⟨y, hy, rfl⟩; exact eB.map_source (hW_subB hy))
      have h2 : eB.symm '' (eB '' (f '' W)) = f '' W := by
        ext y
        constructor
        · rintro ⟨_, ⟨y', hy', rfl⟩, rfl⟩; rwa [eB.left_inv (hW_subB hy')]
        · intro hy; exact ⟨eB y, ⟨y, hy, rfl⟩, eB.left_inv (hW_subB hy)⟩
      rwa [h2] at h1
    exact Filter.mem_of_superset (hfW_open.mem_nhds ⟨a, haW, rfl⟩)
      (by rintro _ ⟨x, _, rfl⟩; exact ⟨x, rfl⟩)
  -- Step 2: `Set.range f` is closed in `B` by sequential closedness + `FirstCountableTopology B`
  have hclosed : IsClosed (Set.range f) := by
    apply IsSeqClosed.isClosed
    intro u b hu htend
    choose a ha using hu
    have hfa : f ∘ a = u := funext ha
    rw [← hfa] at htend
    obtain ⟨a₀, _, hfa₀, _, _⟩ := hseq a b htend
    exact ⟨a₀, hfa₀⟩
  -- Step 3: `Set.range f` is clopen and meets every connected component, so `Set.range f = Set.univ`
  have hclopen : IsClopen (Set.range f) := ⟨hclosed, hopen⟩
  intro b
  obtain ⟨a, ha⟩ := hconn b
  have hcc_eq : connectedComponent (f a) = connectedComponent b :=
    (connectedComponent_eq ha).symm
  have hsub' : connectedComponent (f a) ⊆ Set.range f :=
    hclopen.connectedComponent_subset ⟨a, rfl⟩
  exact hsub' (hcc_eq.symm ▸ mem_connectedComponent)

end TopologyParts

end Mo327142Dev

theorem OMA.solution : type_of% @OMA.S_mo_327142.main :=
  Mo327142Dev.alexandrov_mapping_lemma

