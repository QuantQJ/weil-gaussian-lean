import FleetWeilPositivity
import HilbertPolya

/-!
# The operator from the prime side

`weilSum` (in `FleetWeilPositivity`) is defined from the primes and the archimedean term only.
For a real test function `g` (smooth, compact support, the two moment conditions) put

  `Q g = -weilSum (auto g)`      (arithmetic; no zeros in the definition).

* `spectral g` — the sequence `x ↦ ft g (height x)`, an element of `ℓ²(Index)`;
* `norm_sq_spectral` — `‖spectral g‖² = Q g`: the arithmetic form is the `ℓ²` norm;
* `operator_spectral` — the operator of `HilbertPolya` acts on `spectral g` as `g ↦ i·g'`.

So on the space of test functions with the prime-side form `Q`, differentiation `g ↦ i g'` is
carried isometrically to multiplication by the zero heights.
-/

open Complex MeasureTheory
open scoped ContDiff InnerProductSpace
open Reduction ZeroSumLimit FleetWeilCriterion

namespace HilbertPolya

/-- The transform of `g` read at the zero heights. -/
noncomputable def spec (g : ℝ → ℝ) (x : Index) : ℂ := ft g (height x)

/-- **Arithmetic form = spectral sum.** -/
theorem hasSum_normSq {g : ℝ → ℝ} (hs : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
    (ht : IsTestFunction g) :
    HasSum (fun x : Index => Complex.normSq (spec g x)) (-(weilSum (auto g))) := by
  have hE := weil_explicit_formula multEnum_canonical hs hc ht
  have h2 : (fun i : Index => ft g (ordinate (canonical i)) * ft g (-ordinate (canonical i)))
      = fun i => ((Complex.normSq (spec g i) : ℝ) : ℂ) := by
    funext i
    rw [← height_cast, ft_mul_ft_neg_real]
    rfl
  rw [h2] at hE
  have := Complex.hasSum_re hE
  simpa using this

theorem memℓp_spec {g : ℝ → ℝ} (hs : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
    (ht : IsTestFunction g) : Memℓp (spec g) 2 := by
  apply memℓp_gen
  have h := (hasSum_normSq hs hc ht).summable
  convert h using 1
  funext x
  rw [Complex.normSq_eq_norm_sq]
  simp

/-- The test function `g` as a vector of `ℓ²(Index)`. -/
noncomputable def spectral {g : ℝ → ℝ} (hs : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
    (ht : IsTestFunction g) : H Index := ⟨spec g, memℓp_spec hs hc ht⟩

/-- **The prime-side form is the squared norm.** -/
theorem norm_sq_spectral {g : ℝ → ℝ} (hs : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
    (ht : IsTestFunction g) : ‖spectral hs hc ht‖ ^ 2 = -(weilSum (auto g)) := by
  have h1 := lp.hasSum_norm (p := 2) (by norm_num) (spectral hs hc ht)
  have h2 := hasSum_normSq hs hc ht
  have h3 : (fun x : Index => ‖(spectral hs hc ht : H Index) x‖ ^ (2 : ENNReal).toReal)
      = fun x : Index => Complex.normSq (spec g x) := by
    funext x
    rw [Complex.normSq_eq_norm_sq]
    simp [spectral]
  rw [h3] at h1
  have := h1.unique h2
  simpa using this

/-! ## Differentiation becomes multiplication by the heights -/

theorem ft_deriv {g : ℝ → ℝ} (hs : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) (z : ℂ) :
    ft (deriv g) z = -I * z * ft g z := by
  have hdiff : Differentiable ℝ g := hs.differentiable (by simp)
  have hcd : Continuous (deriv g) := hs.continuous_deriv (by simp)
  let u : ℝ → ℂ := fun x => (g x : ℂ)
  let u' : ℝ → ℂ := fun x => ((deriv g x : ℝ) : ℂ)
  let v : ℝ → ℂ := fun x => Complex.exp (I * z * x)
  let v' : ℝ → ℂ := fun x => I * z * Complex.exp (I * z * x)
  have hu : ∀ x, HasDerivAt u (u' x) x := fun x => (hdiff x).hasDerivAt.ofReal_comp
  have hv : ∀ x, HasDerivAt v (v' x) x := by
    intro x
    have h1 : HasDerivAt (fun x : ℝ => I * z * (x : ℂ)) (I * z) x := by
      simpa using ((hasDerivAt_id x).ofReal_comp).const_mul (I * z)
    have h2 := h1.cexp
    simpa [v, v', mul_comm] using h2
  have huc : Continuous u := Complex.continuous_ofReal.comp hs.continuous
  have hu'c : Continuous u' := Complex.continuous_ofReal.comp hcd
  have hvc : Continuous v :=
    Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
  have hv'c : Continuous v' := continuous_const.mul hvc
  have hucs : HasCompactSupport u := hc.comp_left Complex.ofReal_zero
  have hu'cs : HasCompactSupport u' := hc.deriv.comp_left Complex.ofReal_zero
  have i1 : Integrable (u * v') := (huc.mul hv'c).integrable_of_hasCompactSupport hucs.mul_right
  have i2 : Integrable (u' * v) := (hu'c.mul hvc).integrable_of_hasCompactSupport hu'cs.mul_right
  have i3 : Integrable (u * v) := (huc.mul hvc).integrable_of_hasCompactSupport hucs.mul_right
  have key := integral_mul_deriv_eq_deriv_mul_of_integrable (fun x _ => hu x) (fun x _ => hv x)
    i1 i2 i3
  have e1 : ∫ x, u x * v' x = I * z * ∫ x : ℝ, (g x : ℂ) * Complex.exp (I * z * x) := by
    rw [← integral_const_mul]
    congr 1
    funext x
    simp only [u, v']
    ring
  rw [e1] at key
  unfold ft
  have e2 : (∫ x, u' x * v x) = ∫ x : ℝ, ((deriv g x : ℝ) : ℂ) * Complex.exp (I * z * x) := rfl
  rw [← e2]
  linear_combination key

theorem contDiff_deriv {g : ℝ → ℝ} (hs : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (deriv g) :=
  (contDiff_infty_iff_deriv.mp hs).2

theorem isTestFunction_deriv {g : ℝ → ℝ} (hs : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
    (ht : IsTestFunction g) : IsTestFunction (deriv g) := by
  constructor
  · have h := ft_deriv hs hc (-(I / 2))
    rw [ft_neg_half_I, ft_neg_half_I, ht.1] at h
    simpa using h
  · have h := ft_deriv hs hc (I / 2)
    rw [ft_half_I, ft_half_I, ht.2] at h
    simpa using h

theorem height_mul_spec {g : ℝ → ℝ} (hs : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) (x : Index) :
    (height x : ℂ) * spec g x = I * spec (deriv g) x := by
  unfold spec
  rw [ft_deriv hs hc]
  have : I * (-I * (height x : ℂ) * ft g (height x)) = -(I * I) * ((height x : ℂ) * ft g (height x)) := by
    ring
  rw [this, I_mul_I]
  ring

theorem spectral_mem {g : ℝ → ℝ} (hs : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
    (ht : IsTestFunction g) : spectral hs hc ht ∈ operator.domain := by
  show Memℓp (fun x => (height x : ℂ) * spec g x) 2
  have h := (memℓp_spec (contDiff_deriv hs) hc.deriv (isTestFunction_deriv hs hc ht)).const_smul I
  convert h using 1
  funext x
  rw [height_mul_spec hs hc]
  rfl

/-- **The operator on the arithmetic side is `g ↦ i·g'`.** -/
theorem operator_spectral {g : ℝ → ℝ} (hs : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
    (ht : IsTestFunction g) :
    (operator ⟨spectral hs hc ht, spectral_mem hs hc ht⟩ : H Index) =
      I • spectral (contDiff_deriv hs) hc.deriv (isTestFunction_deriv hs hc ht) := by
  ext x
  show (height x : ℂ) * spec g x = I * spec (deriv g) x
  exact height_mul_spec hs hc x

end HilbertPolya

#print axioms HilbertPolya.norm_sq_spectral
#print axioms HilbertPolya.operator_spectral
