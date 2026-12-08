import Main
import GoldenDedekind

/-!
# The zeta function of `ℚ(√5)`: continuation and zeros

`GoldenDedekind.dedekindZeta_eq_zeta_mul_L` identifies Mathlib's `NumberField.dedekindZeta K`
(a Dirichlet series, `Re s > 1`) with `ζ(s) · L(s, χ₅)` for every quadratic field `K` containing a
square root of 5. The product `ζ(s) · L(s, χ₅)` is defined on all of `ℂ`; by `Main`
(`riemannHypothesis`, `LFunction_eq_zero_re`) its zeros in the open critical strip have real
part `1/2`.
-/

open NumberField

namespace Unconditional

/-- The Riemann hypothesis for the Dedekind zeta function of `ℚ(√5)`: the function
`ζ(s) · L(s, χ₅)` agrees with `ζ_K(s)` for `Re s > 1`, and all its zeros with `0 < Re s < 1` lie on
the line `Re s = 1/2`. -/
theorem dedekind_golden_critical_line {K : Type*} [Field K] [NumberField K]
    (h2 : Module.finrank ℚ K = 2) (x : K) (hx : x ^ 2 = 5) :
    (∀ s : ℂ, 1 < s.re →
        dedekindZeta K s = riemannZeta s * DirichletCharacter.LFunction GoldenSeries.chi5 s) ∧
      ∀ s : ℂ, 0 < s.re → s.re < 1 →
        riemannZeta s * DirichletCharacter.LFunction GoldenSeries.chi5 s = 0 → s.re = 1 / 2 := by
  refine ⟨fun s hs => GoldenDedekind.dedekindZeta_eq_zeta_mul_L h2 x hx hs, fun s h0 h1 hz => ?_⟩
  rcases mul_eq_zero.mp hz with hz | hl
  · apply riemannHypothesis s hz
    · rintro ⟨n, hn⟩
      have hre := congrArg Complex.re hn
      simp at hre
      have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      linarith
    · intro hs
      subst s
      norm_num at h1
  · exact LFunction_eq_zero_re 5 GoldenSeries.chi5 s h0 h1 hl

/-- The same for the concrete field `ℚ[X]/(X² − 5)`. -/
theorem dedekind_QSqrtFive_critical_line :
    (∀ s : ℂ, 1 < s.re → dedekindZeta GoldenDedekind.QSqrtFive s =
        riemannZeta s * DirichletCharacter.LFunction GoldenSeries.chi5 s) ∧
      ∀ s : ℂ, 0 < s.re → s.re < 1 →
        riemannZeta s * DirichletCharacter.LFunction GoldenSeries.chi5 s = 0 → s.re = 1 / 2 :=
  dedekind_golden_critical_line GoldenDedekind.finrank_QSqrtFive _ GoldenDedekind.root_sq

end Unconditional

#print axioms Unconditional.dedekind_golden_critical_line
#print axioms Unconditional.dedekind_QSqrtFive_critical_line
