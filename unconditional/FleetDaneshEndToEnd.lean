import FleetDaneshCrossCorrelation
import FleetDaneshArithmeticKernel
import FleetDaneshNormalizedCriterion

/-!
# End-to-end arithmetic two-interval criterion

The arithmetic expressions below contain no zero data. The main theorem is an
equivalence with a uniform arithmetic inequality, not a proof of that inequality.
All short-support positivity and normalization hypotheses are discharged.
-/
noncomputable section
open Complex MeasureTheory Set Filter Topology
open scoped Real ContDiff
namespace FleetDaneshEndToEnd
open FleetDaneshCriterion FleetDaneshPositiveInterval FleetWeilCriterion
open FleetDaneshPositivity FleetDaneshAutoBounds FleetDaneshCrossCorrelation
open FleetDaneshArithmeticKernel FleetDaneshNormalizedCriterion

/-- Short-support diagonal energy: pole terms minus the physical archimedean functional.
No zero sum or prime sum occurs in this definition. -/
def diagonalArithmetic (f : ℝ → ℝ) : ℝ :=
  2*(∫ x, f x*Real.exp (x/2))*(∫ x, f x*Real.exp (-x/2)) - weilArchimedean (auto f)

lemma auto_vanish_interval {f : ℝ → ℝ} {a d : ℝ}
    (hs : ∀ x, f x ≠ 0 → x ∈ Icc a (a+d)) :
    ∀ u, d < |u| → auto f u = 0 := by
  intro u hu
  rw [auto_apply]
  apply integral_eq_zero_of_ae
  filter_upwards [] with t
  by_cases ht : f t = 0
  · simp [ht]
  by_cases htu : f (t-u) = 0
  · simp [htu]
  have h1 := hs t ht
  have h2 := hs (t-u) htu
  have hb : |u| ≤ d := abs_le.mpr ⟨by linarith [h1.1,h1.2,h2.1,h2.2], by linarith [h1.1,h1.2,h2.1,h2.2]⟩
  exact False.elim (not_le_of_gt hu hb)

/-- Exact diagonal identity; compact support removes all prime shifts. -/
theorem Q_eq_diagonalArithmetic {f : ℝ → ℝ} {a d : ℝ}
    (hf : ContDiff ℝ ∞ f) (hd : d < Real.log 2)
    (hs : ∀ x, f x ≠ 0 → x ∈ Icc a (a+d)) :
    Q (cpx f) = (diagonalArithmetic f : ℂ) := by
  have hR : ∀ x, |a|+|a+d|+1 < |x| → f x = 0 := by
    intro x hx
    by_contra hn
    have hh := hs x hn
    have hb : |x| ≤ |a|+|a+d| := by
      rw [abs_le]
      constructor <;> linarith [hh.1,hh.2,neg_abs_le a,le_abs_self (a+d),abs_nonneg a,abs_nonneg (a+d)]
    linarith
  have hv := auto_vanish_interval hs
  have hp : (∑' p : Nat.Primes, weilNonArchimedean p (auto f)) = 0 := by
    rw [show (∑' p : Nat.Primes, weilNonArchimedean p (auto f)) =
      FleetWeilNonArch.vonMangoldtSum (auto f) from FleetWeilNonArch.sum_weilNonArchimedean_eq hv,
      vonMangoldtSum_eq_zero_of_short hd hv]
  rw [Q_eq_explicit hf (show 0 ≤ |a|+|a+d|+1 by positivity) hR]
  simp only [weilSum, hp, add_zero, diagonalArithmetic]

/-- Positivity of the purely arithmetic diagonal on short-supported nonzero tests. -/
theorem diagonalArithmetic_pos {f : ℝ → ℝ} {a d : ℝ}
    (hf : ContDiff ℝ ∞ f) (hf0 : f ≠ 0) (hd : 0 < d) (hsmall : d ≤ threshold)
    (hs : ∀ x, f x ≠ 0 → x ∈ Icc a (a+d)) : 0 < diagonalArithmetic f := by
  have hp := (short_support_positive hf hf0 hd hsmall hs).1
  rwa [Q_eq_diagonalArithmetic hf (hsmall.trans_lt threshold_lt_log_two) hs, Complex.ofReal_re] at hp

/-- The exact moving-interval arithmetic cross term. -/
def crossArithmetic (w : ℝ → ℝ) (L : ℝ) (f g : ℝ → ℝ) : ℝ :=
  arithmeticRHS (L-2*w L) L (correlation f g)

/-- The complete arithmetic ratio, independent of the zeros. -/
def arithmeticRatio (w : ℝ → ℝ) (L : ℝ) (f g : ℝ → ℝ) : ℝ :=
  |crossArithmetic w L f g| / Real.sqrt (diagonalArithmetic f * diagonalArithmetic g)

/-- Quantification is over every admissible real pair at every sufficiently large span. -/
def ArithmeticBound (w : ℝ → ℝ) (η : ℝ) : Prop :=
  ∃ L₀ : ℝ, ∀ L, L₀ ≤ L → ∀ f g : ℝ → ℝ, FleetDaneshCriterion.Admissible w L f g →
    arithmeticRatio w L f g ≤ Real.exp (η*L)

/-- The arithmetic and normalized zero-side ratios are exactly identical on small separated pairs. -/
theorem ratio_eq {w : ℝ → ℝ} {L : ℝ} {f g : ℝ → ℝ}
    (h : FleetDaneshCriterion.Admissible w L f g) (hw : 0 < w L)
    (hsmall : w L ≤ threshold) (hsep : 0 < L-2*w L) :
    normalizedRatio (cpx f) (cpx g) = arithmeticRatio w L f g := by
  have hf := Q_eq_diagonalArithmetic h.1 (hsmall.trans_lt threshold_lt_log_two)
    (a := 0) (d := w L) (by simpa using h.2.2.2.2.1)
  have hg := Q_eq_diagonalArithmetic h.2.1 (hsmall.trans_lt threshold_lt_log_two)
    (a := L-w L) (d := w L) (by simpa using h.2.2.2.2.2)
  unfold normalizedRatio arithmeticRatio crossArithmetic
  rw [B_cpx_symm f g, B_eq_arithmetic_admissible h hw.le hsep, hf, hg,
    Complex.ofReal_re, Complex.ofReal_re, Complex.norm_real, Real.norm_eq_abs]

lemma eventually_small_separated {w : ℝ → ℝ} {Lstar : ℝ} (hw : WidthFn w Lstar) :
    ∃ T : ℝ, ∀ L, T ≤ L → 0 < w L ∧ w L ≤ threshold ∧ 0 < L-2*w L := by
  obtain ⟨T,hT⟩ := eventually_small_width hw
  refine ⟨max T 3, fun L hL => ?_⟩
  obtain ⟨hp,hs⟩ := hT L ((le_max_left _ _).trans hL)
  have h3 : 3 ≤ L := (le_max_right _ _).trans hL
  exact ⟨hp,hs,by have := threshold_le_one; linarith⟩

/-- Every allowance has an exact arithmetic reformulation. -/
theorem normalized_iff_arithmetic {w : ℝ → ℝ} {Lstar η : ℝ} (hw : WidthFn w Lstar) :
    NormalizedBound w η ↔ ArithmeticBound w η := by
  obtain ⟨T,hT⟩ := eventually_small_separated hw
  constructor
  · rintro ⟨L₀,hL₀⟩
    refine ⟨max T L₀,fun L hL f g hfg => ?_⟩
    obtain ⟨hp,hs,hsep⟩ := hT L ((le_max_left _ _).trans hL)
    rw [← ratio_eq hfg hp hs hsep]
    exact hL₀ L ((le_max_right _ _).trans hL) f g hfg
  · rintro ⟨L₀,hL₀⟩
    refine ⟨max T L₀,fun L hL f g hfg => ?_⟩
    obtain ⟨hp,hs,hsep⟩ := hT L ((le_max_left _ _).trans hL)
    rw [ratio_eq hfg hp hs hsep]
    exact hL₀ L ((le_max_right _ _).trans hL) f g hfg

/-- End-to-end equivalence. This does not assert ArithmeticBound unconditionally. -/
theorem RH_iff_arithmetic {w : ℝ → ℝ} {Lstar : ℝ} (hw : WidthFn w Lstar) :
    RiemannHypothesis ↔ ArithmeticBound w 0 :=
  (RH_iff_normalized hw).trans (normalized_iff_arithmetic hw)

theorem RH_iff_arithmetic_inv : RiemannHypothesis ↔ ArithmeticBound (fun L => 1/L) 0 :=
  RH_iff_arithmetic widthFn_inv

/-- The arithmetic inequality with allowance eta confines zeros to the eta strip. -/
theorem strip_of_arithmetic {w : ℝ → ℝ} {Lstar η : ℝ} (hw : WidthFn w Lstar)
    (hη : 0 ≤ η) (hB : ArithmeticBound w η) :
    ∀ ρ : ℂ, Reduction.IsNontrivialZero ρ → |ρ.re-1/2| ≤ η :=
  strip_of_normalized hw hη ((normalized_iff_arithmetic hw).mpr hB)

/-- A zero to the right of the critical line forces arithmetic violations at arbitrarily large spans. -/
theorem arithmetic_violation_of_offline_zero {w : ℝ → ℝ} {Lstar : ℝ}
    (hw : WidthFn w Lstar) {ρ : ℂ} (hρ : Reduction.IsNontrivialZero ρ)
    {η : ℝ} (hη : 0 ≤ η) (hlt : η < ρ.re-1/2) (L₀ : ℝ) :
    ∃ L, L₀ < L ∧ ∃ f g : ℝ → ℝ, FleetDaneshCriterion.Admissible w L f g ∧
      Real.exp (η*L) < arithmeticRatio w L f g := by
  obtain ⟨T,hT⟩ := eventually_small_separated hw
  obtain ⟨L,hL,f,g,hfg,hbad⟩ := normalized_violation_of_offline_zero hw hρ hη hlt (max T L₀)
  obtain ⟨hp,hs,hsep⟩ := hT L ((le_max_left _ _).trans hL.le)
  refine ⟨L,(le_max_right _ _).trans_lt hL,f,g,hfg,?_⟩
  rwa [ratio_eq hfg hp hs hsep] at hbad

end FleetDaneshEndToEnd
