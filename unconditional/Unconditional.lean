import Main
import AlpogeRHWiring
import FleetLeastNonresidue

/-!
Consequences of the Riemann hypothesis and of the Riemann hypothesis for Dirichlet L-functions,
with no hypothesis: the inputs are the theorems `riemannHypothesis` and
`LFunction_ne_zero_of_half_lt_re` of module `Main` of L. Alpöge's Lean library (20 November 2026),
which this file imports.  Lean 4.33.1, the toolchain of that library.
-/

namespace Unconditional

open GaussianTest OffLineDetection Reduction ZeroSumLimit TraceInterface
open scoped CompactlySupported Convolution ContDiff

/-- The least quadratic nonresidue modulo an odd prime `p` is at most `C (log p)^A`,
for every `A > 2`. -/
theorem nonresidue_log_power {A : ℝ} (hA : 2 < A) :
    ∃ C : ℝ, ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 →
      ∃ n : ℕ, 0 < n ∧ (n : ℝ) ≤ C * Real.log p ^ A ∧
        ¬IsSquare (n : ZMod p) := by
  apply FleetLeastNonresidue.exists_nonresidue_le_of_zeroFree
    (θ₀ := 1 / 2) (by norm_num) (by norm_num)
  · intro p hp hp2 s hs
    haveI : NeZero p := ⟨hp.out.ne_zero⟩
    exact LFunction_ne_zero_of_half_lt_re p
      (FleetLeastNonresidue.legendreChar p) s hs
      (Or.inl (FleetLeastNonresidue.legendreChar_ne_one p hp2))
  · norm_num
    exact hA

/-- All the equivalents of the Riemann hypothesis collected in `AlpogeRHWiring.Consequences`. -/
theorem consequences : AlpogeRHWiring.Consequences :=
  AlpogeRHWiring.consequences riemannHypothesis

/-- Gaussian zero sums are nonnegative. -/
theorem heat_positivity :
    ∀ b : ℝ, 0 < b → b ≤ 1 → ∀ α : ℝ,
      0 ≤ (∑' x : Index, gaussHat b α (t x)).re :=
  AlpogeRHWiring.heat_positivity riemannHypothesis

/-- The arithmetic side of the explicit formula is nonnegative on Gaussians. -/
theorem gaussian_arithmetic_positivity :
    ∀ b : ℝ, 0 < b → b ≤ 1 → ∀ α : ℝ,
      0 ≤ (FleetFullLineArithmetic.rhs (gauss b α)).re :=
  AlpogeRHWiring.rhs_positivity riemannHypothesis

/-- The number of squarefree integers up to `x` is `6x/π² + O(x^(2/5+ε))`. -/
theorem squarefree_error :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ x : ℝ, 1 ≤ x →
      |(FleetSquarefreeError.Q x : ℝ) - 6 * x / Real.pi ^ 2| ≤
        C * x ^ (2 / 5 + ε) :=
  AlpogeRHWiring.squarefreeError riemannHypothesis

/-- The right-hand side of Formal Conjectures' `weil_positivity_criterion`, with no hypothesis
(`RiemannHypothesis.weil_positivity_criterion_rhs` there). -/
theorem weil_positivity_criterion_rhs {g : C_c(ℝ, ℝ)} (hg : ContDiff ℝ ∞ g)
    (h : FleetWeilCriterion.IsTestFunction g) :
    FleetWeilCriterion.weilArchimedean (g ⋆ fun x ↦ g (-x)) +
      ∑' p : Nat.Primes, FleetWeilCriterion.weilNonArchimedean p (g ⋆ fun x ↦ g (-x)) ≤ 0 :=
  consequences.weilPositivity g hg h

end Unconditional

#print axioms Unconditional.nonresidue_log_power
#print axioms Unconditional.consequences
#print axioms Unconditional.heat_positivity
#print axioms Unconditional.gaussian_arithmetic_positivity
#print axioms Unconditional.squarefree_error
#print axioms Unconditional.weil_positivity_criterion_rhs
