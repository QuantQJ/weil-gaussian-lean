import TraceRealizationRH
import FleetStandardExplicitFormula
import FleetFiniteRealizationCriterion
import FleetPrimeSideConsequences
import FleetWeightedFeasibilityRH
import FleetTraceBoundRH
import FleetArithmeticBoundRH
import FleetPrimePoleBoundRH
import FleetPrimeOnlyRH
import FleetLowZeroFree
import FleetPrimeTarget
import FleetFiniteHeadRH
import FleetHeatPositivityRH
import FleetSignedTrace
import FleetHeadContourConverse
import FleetLandauTransfer
import FleetSmoothWindowStrip
import FleetDaneshCriterion
import FleetWeilPositivity
import FleetPsiStrip
import FleetSquarefreeError

/-!
# Wiring a proof of the Riemann Hypothesis into this repository

## The external input

On 2026-11-20 Levent Alpöge (working with Claude) published a Lean library whose
`src/Main.lean` ends in

```lean
theorem riemannHypothesis : RiemannHypothesis := rhOfAll
```

where `RiemannHypothesis` is Mathlib's own definition
(`Mathlib/NumberTheory/LSeries/RiemannZeta.lean`). Source: `alpo.ge/lean.tar.gz.part01..14`;
mirror read for this file: `github.com/CocoSgt/riemann-hypothesis-lean` at commit
`7cbf7a0c32fca1badf05931879a37c3f8a2b03b4`.

That library is about 175,000 files pinned to Lean `v4.33.1` and Mathlib `0df444a3`; this
repository is on Lean `v4.35.0`. It is therefore **not imported here**. Following the
convention of `QuasiRHWiring.lean`, the input is carried as a **hypothesis**, never an
`axiom`: every theorem below shows `RiemannHypothesis` in its own signature, so nothing is
silently conditional. Nothing in this file has been checked against Alpöge's library by
this repository's build.

## What this file does

Every `RiemannHypothesis ↔ X` and `RiemannHypothesis → X` already proved in this repository
is turned around into `RiemannHypothesis → X`, collected in one place. Once Alpöge's
`riemannHypothesis` is importable on this toolchain, the single term

```lean
AlpogeRHWiring.consequences riemannHypothesis
```

makes every statement in `Consequences` unconditional.
-/

set_option autoImplicit false
noncomputable section
open Complex
open scoped Real
open GaussianTest OffLineDetection Reduction ZeroSumLimit TraceInterface

namespace AlpogeRHWiring

variable (h : RiemannHypothesis)
include h

/-! ## Zeros -/

/-- Every nontrivial zero has real part `1/2`, in the repository's own vocabulary. -/
theorem re_eq_half {ρ : ℂ} (hρ : IsNontrivialZero ρ) : ρ.re = 1 / 2 :=
  riemannHypothesis_iff.mp h ρ hρ

/-- The supremum of `|Re ρ − 1/2|` over nontrivial zeros is `0`. -/
theorem zeroDev_eq_zero : FleetHeadContour.zeroDev = 0 :=
  FleetHeadContour.RH_iff_zeroDev_eq_zero.mp h

/-! ## The spectrum (Hilbert–Pólya side) -/

/-- A real tempered spectrum realizing the explicit formula exists. -/
theorem exists_real_spectrum :
    ∃ γ : Index → ℝ, Summable (fun x => 1 / (1 + (γ x) ^ 2)) ∧ RealSpectrumRealizes γ :=
  TraceRealizationRH.RH_iff_exists_real_spectrum.mp h

/-- The same against the standard (Gamma-factor) form of the explicit formula. -/
theorem exists_standard_spectrum :
    ∃ (ι : Type) (γ : ι → ℝ), Summable (fun i => 1 / (1 + (γ i) ^ 2)) ∧
      FleetStandardExplicitFormula.RealSpectrumRealizesStandard γ :=
  FleetStandardExplicitFormula.RH_iff_exists_standard_spectrum.mp h

/-- Finite real spectra approximate the arithmetic side. -/
theorem finiteArithmeticApproximation :
    FleetFiniteRealizationCriterion.FiniteArithmeticApproximation :=
  FleetFiniteRealizationCriterion.RH_iff_finite_arithmetic_approximation.mp h

/-- Uniform feasibility at every width. -/
theorem uniformFeasibility {b : ℝ} (hb : 0 < b) :
    FleetRationalBankCriterion.UniformFeasibility b :=
  (FleetPrimeSideConsequences.RH_iff_uniformFeasibility hb).mp h

/-- Weighted feasibility at every stage with one budget. -/
theorem weightedFeasible :
    ∃ M : ℝ, ∀ n : ℕ,
      FleetDualConverse.WeightedFeasible FleetDualInequality.R M (1 / ((n : ℝ) + 1)) n :=
  FleetWeightedFeasibilityRH.RH_iff_weightedFeasible.mp h

/-- The prime-side dual inequality at every stage with one positive budget. -/
theorem dualIneq :
    ∃ M : ℝ, 0 < M ∧ ∀ n : ℕ,
      FleetDualConverse.DualIneq FleetDualInequality.R M (1 / ((n : ℝ) + 1)) n :=
  FleetWeightedFeasibilityRH.RH_iff_dualIneq.mp h

/-! ## Gaussian traces: zero side, arithmetic side, primes only -/

/-- The Gaussian zero trace is `O(b^{-1/2})` at every centre. -/
theorem zero_trace_bound :
    ∀ α : ℝ, ∃ C' : ℝ, ∀ b : ℝ, 0 < b → b ≤ 1 →
      ‖∑' x : Index, gaussHat b α (ordinate (canonical x))‖ ≤ Real.sqrt (π / b) * C' :=
  FleetTraceBoundRH.RH_iff_zero_trace_bound'.mp h

/-- The arithmetic side is `O(b^{-1/2})` at every centre. -/
theorem arithmetic_bound :
    ∀ α : ℝ, ∃ C' : ℝ, ∀ b : ℝ, 0 < b → b ≤ 1 →
      ‖GaussianTraceFormula.weilRHSInf (gauss b α)‖ ≤ Real.sqrt (π / b) * C' :=
  FleetArithmeticBoundRH.RH_iff_arithmetic_bound.mp h

/-- Pole minus primes is `O(b^{-1/2})`: no zero and no Gamma factor in the statement. -/
theorem pole_prime_bound :
    ∀ α : ℝ, ∃ C' : ℝ, ∀ b : ℝ, 0 < b → b ≤ 1 →
      ‖FleetPrimePoleBoundRH.poleMinusPrimes b α‖ ≤ Real.sqrt (π / b) * C' :=
  FleetPrimePoleBoundRH.RH_iff_pole_prime_bound.mp h

/-- The two-sided prime-power sum is `O(b^{-1/2})` at every height `|α| ≥ 1/2`. -/
theorem primeSumSym_bound :
    ∀ α : ℝ, 1 / 2 ≤ |α| → ∃ C'' : ℝ, ∀ b : ℝ, 0 < b → b ≤ 1 →
      ‖FleetPrimeSideConsequences.primeSumSym b α‖ ≤ Real.sqrt (π / b) * C'' :=
  FleetLowZeroFree.RH_iff_primeSumSym_bound.mp h

/-- The same over primes only. -/
theorem primeOnlySym_bound :
    ∀ α : ℝ, 1 / 2 ≤ |α| → ∃ C'' : ℝ, ∀ b : ℝ, 0 < b → b ≤ 1 →
      ‖FleetPrimeOnlyRH.primeOnlySym b α‖ ≤ Real.sqrt (π / b) * C'' :=
  FleetLowZeroFree.RH_iff_primeOnlySym_bound.mp h

/-- **`PrimeTarget` holds**: the real Gaussian-smoothed cosine sum over primes is
`O(b^{-1/2})` at every height `|α| ≥ 1/2`. -/
theorem primeTarget : FleetPrimeTarget.PrimeTarget :=
  FleetPrimeTarget.RH_iff_PrimeTarget.mp h

/-- The finite Möbius head is `O(√(π/b))` at every height `|α| ≥ 1/2`. -/
theorem head_bound :
    ∀ α : ℝ, 1 / 2 ≤ |α| → ∃ C : ℝ, ∀ b : ℝ, 0 < b → b ≤ 1 →
      |FleetFiniteHeadRH.head b α (FleetFiniteHeadRH.cut b)| ≤ Real.sqrt (π / b) * C :=
  FleetFiniteHeadRH.RH_iff_head_bound.mp h

/-! ## Positivity -/

/-- Heat positivity of the zero trace. -/
theorem heat_positivity :
    ∀ b : ℝ, 0 < b → b ≤ 1 → ∀ α : ℝ, 0 ≤ (∑' x : Index, gaussHat b α (t x)).re :=
  FleetHeatPositivityRH.RH_iff_heat_positivity.mp h

/-- The arithmetic side of every Gaussian has nonnegative real part. -/
theorem rhs_positivity :
    ∀ b : ℝ, 0 < b → b ≤ 1 → ∀ α : ℝ,
      0 ≤ (FleetFullLineArithmetic.rhs (gauss b α)).re :=
  FleetHeatPositivityRH.RH_iff_rhs_positivity.mp h

/-- The signed trace is nonnegative at every `(b, α)`. -/
theorem signedTrace_nonneg {b : ℝ} (hb : 0 < b) (α : ℝ) :
    0 ≤ FleetSignedTrace.signedTrace b α :=
  FleetSignedTrace.signedTrace_nonneg_of_RH h hb α

/-- Weil positivity, in the form of Formal Conjectures' `weil_positivity_criterion`. -/
theorem weilPositivity : FleetWeilCriterion.WeilPositivity :=
  FleetWeilCriterion.weilPositivity_of_RH h

/-- The two-interval Cauchy–Schwarz bound (Danesh criterion), reciprocal width. -/
theorem twoIntervalBound_inv :
    FleetDaneshCriterion.TwoIntervalBound (fun L => 1 / L) 0 :=
  FleetDaneshCriterion.RH_iff_twoInterval_inv.mp h

/-! ## Windows -/

/-- The subexponential window bound for the Möbius polynomial. -/
theorem windowSubexpBound : FleetHeadContour.WindowSubexpBound :=
  FleetHeadContour.RH_iff_windowSubexp'.mp h

/-- Every positive smooth window rate holds. -/
theorem smoothWindowRate {c : ℝ} (hc : 0 < c) : FleetSmoothWindow.SmoothWindowRate c :=
  FleetSmoothWindow.RH_iff_smoothWindowRate.mp h c hc

/-! ## Classical arithmetic consequences -/

/-- `|ψ(x) − x| ≤ C x^{1/2+ε}` for `x ≥ 2`, every `ε > 0`. -/
theorem psi_error {ε : ℝ} (hε : 0 < ε) :
    ∃ C, ∀ x : ℝ, 2 ≤ x → |Chebyshev.psi x - x| ≤ C * x ^ (1 / 2 + ε) :=
  FleetPsiStrip.psi_error_of_RH h hε

/-- Squarefree counting: `Q(x) − 6x/π² ≪ x^{2/5+ε}`. -/
theorem squarefreeError :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ x : ℝ, 1 ≤ x →
      |(FleetSquarefreeError.Q x : ℝ) - 6 * x / Real.pi ^ 2| ≤ C * x ^ (2 / 5 + ε) :=
  FleetSquarefreeError.squarefreeError_of_RH h

omit h

/-! ## One term discharges everything -/

/-- The named targets of this repository, bundled. -/
structure Consequences : Prop where
  zeroDev : FleetHeadContour.zeroDev = 0
  spectrum : ∃ γ : Index → ℝ, Summable (fun x => 1 / (1 + (γ x) ^ 2)) ∧ RealSpectrumRealizes γ
  finiteApproximation : FleetFiniteRealizationCriterion.FiniteArithmeticApproximation
  uniformFeasibility : ∀ b : ℝ, 0 < b → FleetRationalBankCriterion.UniformFeasibility b
  primeTarget : FleetPrimeTarget.PrimeTarget
  weilPositivity : FleetWeilCriterion.WeilPositivity
  twoInterval : FleetDaneshCriterion.TwoIntervalBound (fun L => 1 / L) 0
  windowSubexp : FleetHeadContour.WindowSubexpBound
  smoothWindow : ∀ c : ℝ, 0 < c → FleetSmoothWindow.SmoothWindowRate c
  psi : ∀ ε : ℝ, 0 < ε →
    ∃ C, ∀ x : ℝ, 2 ≤ x → |Chebyshev.psi x - x| ≤ C * x ^ (1 / 2 + ε)

/-- **The glue.** Apply this to Alpöge's `riemannHypothesis`. -/
theorem consequences (h : RiemannHypothesis) : Consequences where
  zeroDev := zeroDev_eq_zero h
  spectrum := exists_real_spectrum h
  finiteApproximation := finiteArithmeticApproximation h
  uniformFeasibility := fun _ hb => uniformFeasibility h hb
  primeTarget := primeTarget h
  weilPositivity := weilPositivity h
  twoInterval := twoIntervalBound_inv h
  windowSubexp := windowSubexpBound h
  smoothWindow := fun _ hc => smoothWindowRate h hc
  psi := fun _ hε => psi_error h hε

/-- Conversely each bundled target that is an equivalence gives RH back, so `Consequences`
is itself equivalent to RH: the bundle loses nothing. -/
theorem consequences_iff : Consequences ↔ RiemannHypothesis :=
  ⟨fun c => FleetPrimeTarget.RH_iff_PrimeTarget.mpr c.primeTarget, consequences⟩

end AlpogeRHWiring

#print axioms AlpogeRHWiring.consequences
#print axioms AlpogeRHWiring.consequences_iff
#print axioms AlpogeRHWiring.squarefreeError
#print axioms AlpogeRHWiring.weightedFeasible
#print axioms AlpogeRHWiring.head_bound
