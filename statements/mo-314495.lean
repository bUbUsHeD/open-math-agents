import Mathlib

/-!
# Intersections of initial segments of linear orders

Source: https://mathoverflow.net/questions/314495
Credit: @bUbUsHeD

The question asks for the leading coefficient of the maximum for each fixed number of
orders and singles out three orders. In §4 of *K-Chains Problem and Why it Matters for
Extremal Contexts* (https://ceur-ws.org/Vol-2123/paper1.pdf), Chornomaz proposes a
configuration of normalized volume 2/3 for three orders. This gives coefficient
(2/3)/3! = 1/9 for the unnormalized count. Theorem 9 proves optimality under symmetry.
-/

namespace OMA.S_mo_314495

open Filter
open scoped Topology

/-- Each permutation gives the ranks of the points in one linear order.
The cut in each order is attained at a point of the ground set. -/
def initialIntersection {n k : ℕ} (rank : Fin k → Equiv.Perm (Fin n))
    (cut : Fin k → Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun x => ∀ i, rank i x ≤ rank i (cut i)

/-- Distinct feasible sets, with equal intersections counted only once. -/
def feasibleSets {n k : ℕ} (rank : Fin k → Equiv.Perm (Fin n)) :
    Finset (Finset (Fin n)) :=
  Finset.univ.image (initialIntersection rank)

/-- The largest number of feasible sets over all families of k orders on n points. -/
noncomputable def maxFeasible (n k : ℕ) : ℕ :=
  Finset.univ.sup fun rank : Fin k → Equiv.Perm (Fin n) => (feasibleSets rank).card

/-- The unrestricted extremal counts have leading terms c(k) n^k, with the
three-order coefficient predicted by Chornomaz's construction. -/
theorem main : ∃ c : ℕ → ℝ, c 3 = 1 / 9 ∧ ∀ k : ℕ, 0 < k →
    0 < c k ∧ Tendsto (fun n : ℕ => (maxFeasible n k : ℝ) / (n : ℝ) ^ k)
      atTop (𝓝 (c k)) := by
  sorry

end OMA.S_mo_314495
