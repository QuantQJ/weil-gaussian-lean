import Main
import FleetGoldenHeckeBridge
import FleetDaneshEndToEnd

/-!
Two further statements with no hypothesis on zeros, from the theorems `riemannHypothesis` and
`LFunction_eq_zero_re` of module `Main` of L. Alpöge's Lean library (20 November 2026).
-/

namespace Unconditional

/-- Every zero of `ζ(s) · L(s, χ₅)` in the open critical strip has real part `1/2`, where `χ₅`
is the quadratic character modulo 5.  `goldenL` is this analytic product; its identification
with the Dedekind zeta function of `ℚ(√5)` is not part of the statement. -/
theorem golden_critical_line (s : ℂ) (h0 : 0 < s.re) (h1 : s.re < 1)
    (hz : FleetGoldenHeckeBridge.goldenL s = 0) : s.re = 1 / 2 := by
  rcases (FleetGoldenHeckeBridge.golden_zero_iff s).mp hz with hz | hl
  · apply riemannHypothesis s hz
    · rintro ⟨n, hn⟩
      have hre := congrArg Complex.re hn
      simp at hre
      have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      linarith
    · intro hs
      subst s
      norm_num at h1
  · exact LFunction_eq_zero_re 5 FleetGoldenHeckeBridge.chi5 s h0 h1 hl

/-- The arithmetic two-interval inequality of P. Danesh's criterion, for every admissible width. -/
theorem arithmetic_two_interval {w : ℝ → ℝ} {Lstar : ℝ}
    (hw : FleetDaneshCriterion.WidthFn w Lstar) :
    FleetDaneshEndToEnd.ArithmeticBound w 0 :=
  (FleetDaneshEndToEnd.RH_iff_arithmetic hw).mp riemannHypothesis

/-- The same with width `1/L`. -/
theorem arithmetic_two_interval_inv :
    FleetDaneshEndToEnd.ArithmeticBound (fun L => 1 / L) 0 :=
  FleetDaneshEndToEnd.RH_iff_arithmetic_inv.mp riemannHypothesis

end Unconditional

#print axioms Unconditional.golden_critical_line
#print axioms Unconditional.arithmetic_two_interval
#print axioms Unconditional.arithmetic_two_interval_inv
