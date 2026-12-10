import OMAStatements.S_mo_426245
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Abel

open OMA.S_mo_426245

private def bump (x y z : F) : F :=
  if x = y ∧ y = z then η else 0

private theorem bump_eq (x y z : F) :
    bump x y z = (if x = y ∧ y = z then η else 0) := rfl

private theorem base_sum : ∀ x y z w : F,
    (x + y + z) + (x + y + w) + y = (x + y + z) + (x + z + w) + z := by
  decide +kernel

private theorem bump_sum : ∀ x y z w : F,
    bump x y z + bump x y w + bump (x + y + z) (x + y + w) y =
      bump x y z + bump x z w + bump (x + y + z) (x + z + w) z := by
  decide +kernel

private theorem exchange (x y z w : A) :
    o (o x y z) (o x y w) y = o (o x y z) (o x z w) z := by
  apply Prod.ext
  · exact base_sum x.1 y.1 z.1 w.1
  · simp only [o, ← bump_eq]
    calc
      _ = ((x.2 + y.2 + z.2) + (x.2 + y.2 + w.2) + y.2) +
          (bump x.1 y.1 z.1 + bump x.1 y.1 w.1 +
            bump (x.1 + y.1 + z.1) (x.1 + y.1 + w.1) y.1) := by abel
      _ = ((x.2 + y.2 + z.2) + (x.2 + z.2 + w.2) + z.2) +
          (bump x.1 y.1 z.1 + bump x.1 z.1 w.1 +
            bump (x.1 + y.1 + z.1) (x.1 + z.1 + w.1) z.1) := by
        rw [base_sum, bump_sum]
      _ = _ := by abel

set_option maxHeartbeats 5000000 in
theorem OMA.solution : type_of% @OMA.S_mo_426245.main := by
  refine ⟨?_, ?_, ?_, exchange, ?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · simp only [Distinct3]
    repeat' apply And.intro
    all_goals decide +kernel
