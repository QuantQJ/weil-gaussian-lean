import FleetDaneshPositivity
import FleetDaneshArithmeticKernel

/-! Mixed real correlation, its exact support and the Weil explicit-formula bridge. -/
set_option autoImplicit false
noncomputable section
open Complex MeasureTheory Set Filter Topology
open scoped Convolution ContDiff
namespace FleetDaneshCrossCorrelation
open FleetDaneshCriterion FleetWeilCriterion

/-- Correlation oriented from the left test `f` to the right test `g`. -/
def correlation (f g : ℝ → ℝ) : ℝ → ℝ := g ⋆ fun x => f (-x)

lemma correlation_apply_sub (f g : ℝ → ℝ) (u : ℝ) :
    correlation f g u = ∫ t, g t * f (t - u) := by
  simp only [correlation, convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul, neg_sub]

lemma correlation_apply (f g : ℝ → ℝ) (u : ℝ) :
    correlation f g u = ∫ x, g (x + u) * f x := by
  rw [correlation_apply_sub]
  have h := integral_add_right_eq_self (fun t => g t * f (t - u)) (μ := volume) u
  simpa only [add_sub_cancel_right] using h.symm

lemma correlation_contDiff {f g : ℝ → ℝ} (hg : HasCompactSupport g)
    (hf : ContDiff ℝ ∞ f) (hgs : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (correlation f g) := by
  exact hg.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ) hgs
    (hf.continuous.comp continuous_neg).locallyIntegrable

lemma correlation_vanish {f g : ℝ → ℝ} {A : ℝ}
    (hfA : ∀ x, A < |x| → f x = 0) (hgA : ∀ x, A < |x| → g x = 0) :
    ∀ u, 2 * A < |u| → correlation f g u = 0 := by
  intro u hu
  rw [correlation_apply_sub]
  apply integral_eq_zero_of_ae
  filter_upwards [] with t
  by_cases ht : A < |t|
  · simp [hgA t ht]
  · push Not at ht
    have htu : A < |t - u| := by
      have h := abs_sub_abs_le_abs_sub u t
      rw [abs_sub_comm u t] at h
      linarith
    simp [hfA _ htu]

lemma correlation_support {f g : ℝ → ℝ} {w L : ℝ}
    (hf : ∀ x, f x ≠ 0 → x ∈ Icc 0 w)
    (hg : ∀ x, g x ≠ 0 → x ∈ Icc (L-w) L) :
    ∀ u, correlation f g u ≠ 0 → u ∈ Icc (L - 2*w) L := by
  intro u hu
  by_contra hnot
  apply hu
  rw [correlation_apply]
  apply integral_eq_zero_of_ae
  filter_upwards [] with x
  by_cases hfx : f x = 0
  · simp [hfx]
  by_cases hgx : g (x+u) = 0
  · simp [hgx]
  obtain ⟨hf0,hfw⟩ := hf x hfx
  obtain ⟨hg0,hgL⟩ := hg (x+u) hgx
  exact False.elim (hnot ⟨by linarith, by linarith⟩)

lemma integrable_fubini {f g : ℝ → ℝ} (hfcont : Continuous f) (hcont : Continuous g) {A : ℝ}
    (hfA : ∀ x, A < |x| → f x = 0) (hA : ∀ x, A < |x| → g x = 0) (z : ℂ) :
    Integrable (fun p : ℝ × ℝ => (g p.1 : ℂ) * (f (p.1 - p.2) : ℂ) * Complex.exp (I * z * p.2))
      (volume.prod volume) := by
  have hc : Continuous (fun p : ℝ × ℝ =>
      (g p.1 : ℂ) * (f (p.1 - p.2) : ℂ) * Complex.exp (I * z * p.2)) := by fun_prop
  apply hc.integrable_of_hasCompactSupport
  refine HasCompactSupport.intro ((isCompact_Icc (a := -A) (b := A)).prod
    (isCompact_Icc (a := -(2 * A)) (b := 2 * A))) ?_
  intro p hp
  simp only [Set.mem_prod, Set.mem_Icc, not_and_or, not_le] at hp
  by_cases h1 : A < |p.1|
  · simp [hA _ h1]
  · push Not at h1
    have h2 : 2 * A < |p.2| := by
      rcases hp with h | h
      · exfalso; rcases h with h | h <;> linarith [abs_le.mp h1]
      · rcases h with h | h
        · rw [abs_of_neg (by linarith [abs_nonneg p.1, abs_le.mp h1])]; linarith
        · rw [abs_of_pos (by linarith [abs_nonneg p.1, abs_le.mp h1])]; linarith
    have : A < |p.1 - p.2| := by
      have := abs_sub_abs_le_abs_sub p.2 p.1
      rw [abs_sub_comm p.2 p.1] at this
      linarith
    simp [hfA _ this]

/-- Factorisation of the mixed correlation transform at every complex point. -/
theorem ft_correlation {f g : ℝ → ℝ} (hfcont : Continuous f) (hcont : Continuous g) {A : ℝ}
    (hfA : ∀ x, A < |x| → f x = 0) (hA : ∀ x, A < |x| → g x = 0) (z : ℂ) :
    ft (correlation f g) z = ft g z * ft f (-z) := by
  have hI := integrable_fubini hfcont hcont hfA hA z
  have step1 : ft (correlation f g) z =
      ∫ x : ℝ, ∫ t : ℝ, (g t : ℂ) * (f (t - x) : ℂ) * Complex.exp (I * z * x) := by
    unfold ft
    congr 1
    funext x
    rw [correlation_apply_sub, ← integral_complex_ofReal, ← integral_mul_const]
    congr 1
    funext t
    push_cast
    ring
  have hswap := integral_integral_swap (μ := volume) (ν := volume)
    (f := fun t x : ℝ => (g t : ℂ) * (f (t - x) : ℂ) * Complex.exp (I * z * x)) hI
  rw [step1, ← hswap]
  have inner : ∀ t : ℝ, (∫ x : ℝ, (g t : ℂ) * (f (t - x) : ℂ) * Complex.exp (I * z * x)) =
      ((g t : ℂ) * Complex.exp (I * z * t)) * ft f (-z) := by
    intro t
    have hsub := integral_sub_left_eq_self
      (fun v : ℝ => (g t : ℂ) * (f v : ℂ) * Complex.exp (I * z * (t - v))) (μ := volume) t
    have he : (fun x : ℝ => (g t : ℂ) * (f (t - x) : ℂ) * Complex.exp (I * z * x)) =
        fun x : ℝ => (g t : ℂ) * (f (t - x) : ℂ) * Complex.exp (I * z * ((t : ℂ) - ((t - x : ℝ) : ℂ))) := by
      funext x
      push_cast
      ring_nf
    rw [he, hsub]
    unfold ft
    rw [← integral_const_mul]
    congr 1
    funext v
    rw [show I * z * ((t : ℂ) - (v : ℂ)) = I * z * t + I * (-z) * v by ring, Complex.exp_add]
    ring
  simp_rw [inner]
  rw [integral_mul_const]
  rfl


lemma admissible_correlation {f g : ℝ → ℝ} {A : ℝ} (hA : 0 ≤ A)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hfA : ∀ x, A < |x| → f x = 0) (hgA : ∀ x, A < |x| → g x = 0) :
    FleetWeilCriterion.Admissible (correlation f g) (2*A+1) (2*A) where
  smooth := correlation_contDiff (hasCompactSupport_of_radius hgA) hf hg
  B_nonneg := by linarith
  B_lt := by linarith
  vanish := correlation_vanish hfA hgA

/-- Exact mixed-form explicit formula with both pole terms retained. -/
theorem B_eq_weil_of_admissible {f g : ℝ → ℝ} {A a b : ℝ}
    (hf : Continuous f) (hg : Continuous g)
    (hfA : ∀ x, A < |x| → f x = 0) (hgA : ∀ x, A < |x| → g x = 0)
    (hc : FleetWeilCriterion.Admissible (correlation f g) a b) :
    B (cpx g) (cpx f) =
      (((∫ u, correlation f g u * Real.exp (-u/2)) +
        (∫ u, correlation f g u * Real.exp (u/2)) - weilSum (correlation f g) : ℝ) : ℂ) := by
  have he := explicit_formula_weilSum ZeroSumLimit.multEnum_canonical hc
  have ht : ∀ x : ZeroSumLimit.Index,
      TestFunctions.hfun a (cF (correlation f g)) (Reduction.ordinate (ZeroSumLimit.canonical x)) =
        term (cpx g) (cpx f) x := by
    intro x
    rw [show cF (correlation f g) = fun u => (correlation f g u : ℂ) from rfl,
      hfun_ofReal_eq_ft hc.B_nonneg hc.B_lt hc.vanish,
      ft_correlation hf hg hfA hgA]
    unfold term
    rw [FleetDaneshPositivity.H_conj_real, FleetDaneshPositivity.H_eq_ft,
      FleetDaneshPositivity.H_eq_ft]
    congr 1; congr 1; unfold zc Reduction.ordinate; ring
  have hsum := he.tsum_eq
  simp_rw [ht] at hsum
  rw [Gt_zero_eq, Gt_one_eq,
    show cF (correlation f g) = fun u => (correlation f g u : ℂ) from rfl,
    hfun_ofReal_eq_ft hc.B_nonneg hc.B_lt hc.vanish,
    hfun_ofReal_eq_ft hc.B_nonneg hc.B_lt hc.vanish,
    ft_half_I, ft_neg_half_I] at hsum
  simpa only [Complex.ofReal_sub, Complex.ofReal_add, B] using hsum

/-- The bridge applies to arbitrary smooth compact real tests, with a common radius. -/
theorem B_eq_weil {f g : ℝ → ℝ} {A : ℝ} (hA : 0 ≤ A)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hfA : ∀ x, A < |x| → f x = 0) (hgA : ∀ x, A < |x| → g x = 0) :
    B (cpx g) (cpx f) =
      (((∫ u, correlation f g u * Real.exp (-u/2)) +
        (∫ u, correlation f g u * Real.exp (u/2)) - weilSum (correlation f g) : ℝ) : ℂ) :=
  B_eq_weil_of_admissible hf.continuous hg.continuous hfA hgA
    (admissible_correlation hA hf hg hfA hgA)

/-- The same exact formula for a pair already in the criterion's admissible form. -/
theorem B_eq_weil_admissible {w : ℝ → ℝ} {L : ℝ} {f g : ℝ → ℝ}
    (h : FleetDaneshCriterion.Admissible w L f g) :
    B (cpx g) (cpx f) =
      (((∫ u, correlation f g u * Real.exp (-u/2)) +
        (∫ u, correlation f g u * Real.exp (u/2)) - weilSum (correlation f g) : ℝ) : ℂ) := by
  apply B_eq_weil (A := |L| + |w L| + 1) (by positivity) h.1 h.2.1
  · intro x hx
    by_contra hn
    obtain ⟨h0,hw⟩ := h.2.2.2.2.1 x hn
    rw [abs_of_nonneg h0] at hx
    linarith [le_abs_self (w L), abs_nonneg L]
  · intro x hx
    by_contra hn
    obtain ⟨hlo,hhi⟩ := h.2.2.2.2.2 x hn
    have hab : |x| ≤ |L| + |w L| := by
      rw [abs_le]
      constructor <;> linarith [neg_abs_le L, le_abs_self L, le_abs_self (w L), abs_nonneg (w L)]
    linarith

lemma correlation_nonneg {f g : ℝ → ℝ} (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x)
    (u : ℝ) : 0 ≤ correlation f g u := by
  rw [correlation_apply]
  exact integral_nonneg (fun x => mul_nonneg (hg _) (hf _))

/-- The moving finite-prime-window formula for the very same admissible tests.
The correlation is supported on `[L-2w(L), L]`, so only integers in the
corresponding exponential window enter the arithmetic side. -/
theorem B_eq_arithmetic_admissible {w : ℝ → ℝ} {L : ℝ} {f g : ℝ → ℝ}
    (h : FleetDaneshCriterion.Admissible w L f g)
    (hw : 0 ≤ w L) (hlo : 0 < L - 2 * w L) :
    B (cpx g) (cpx f) =
      (FleetDaneshArithmeticKernel.arithmeticRHS (L - 2*w L) L (correlation f g) : ℂ) := by
  have hgc : HasCompactSupport g := HasCompactSupport.intro
    (isCompact_Icc (a := L - w L) (b := L)) (fun x hx => by
      by_contra hn
      exact hx (h.2.2.2.2.2 x hn))
  rw [B_eq_weil_admissible h,
    FleetDaneshArithmeticKernel.weil_rhs_eq_arithmetic
      (correlation_contDiff hgc h.1 h.2.1) hlo (by linarith)
      (correlation_support h.2.2.2.2.1 h.2.2.2.2.2)]

end FleetDaneshCrossCorrelation
