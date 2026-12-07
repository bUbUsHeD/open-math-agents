import Mathlib

/-!
# The residue conjecture in MathOverflow question 386245

Source: https://mathoverflow.net/questions/386245

The source conjectures that the residue at `a = 1/2` of
`(integral F(s) ds + C log(s-a)) / (s-a)^2` is zero, where
`C = 1/(4e) - 1/(2 sqrt(e))` and `F` is the double series below.
Both indices run over the positive integers; the derivative in each summand
is the derivative of zeta evaluated at `m*n*s`, not the derivative of the
composite function of `s`.

We express this residue as the regularized finite part of `F` at `a`.
Indeed, only `(m,n) = (1,2)` and `(2,1)` contribute a pole there. Since
`zeta'(z)/zeta(z) = -1/(z-1) + O(1)`, their combined residue is `-C`.
The remaining series is locally normally convergent near `a`. Thus
`F(s) + C/(s-a)` extends holomorphically to `a`. If `G` is the numerator
in the source, then `G' = F + C/(s-a)`, and the requested residue is
`G'(a)`, independently of the integration constant or local logarithm branch.

This states the author's zero-value conjecture, not a proved identity.
The unconditional MathOverflow wording is used; a related Math Stack
Exchange post mentions the Riemann hypothesis, which is not an assumption
in the cited MathOverflow question.
-/

namespace OMA.S_mo_386245

open Filter
open scoped Topology

/-- The double series, with the source's order of summation. -/
noncomputable def F (s : ℂ) : ℂ :=
  ∑' m : ℕ+, (ArithmeticFunction.moebius (m : ℕ) : ℂ) *
    ∑' n : ℕ+, Complex.exp (-(n : ℂ) / 2) *
      deriv riemannZeta ((m : ℂ) * (n : ℂ) * s) /
        ((n : ℂ) * riemannZeta ((m : ℂ) * (n : ℂ) * s))

/-- The coefficient of the logarithmic correction, written using exponentials. -/
noncomputable def logCorrection : ℂ :=
  Complex.exp (-1) / 4 - Complex.exp (-(1 / 2 : ℂ)) / 2

/-- The residue specified in the source is zero. -/
theorem main :
    Tendsto (fun s : ℂ => F s + logCorrection / (s - 1 / 2))
      (𝓝[≠] (1 / 2 : ℂ)) (𝓝 0) := by
  sorry

end OMA.S_mo_386245
