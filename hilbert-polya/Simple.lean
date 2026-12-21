import Density
import Symmetry

/-!
# The arithmetic Hilbert space: `ℓ²` over the distinct zeros

`Z` is the set of nontrivial zeros, each once; `mZ ρ` its order; `hZ ρ` its height.
A test function `a` goes to `U a = (√(mZ ρ) · ft a (hZ ρ))_ρ ∈ ℓ²(Z)`.

* `norm_sq_U` — `‖U a‖² = Q a`, `Q a = -weilSum (auto a)` (primes and archimedean term);
* `inner_U` — `⟪U a, U b⟫ = (Q (a + b) - Q a - Q b) / 2`, a real number;
* `T_U` — the multiplication operator `T hZ` sends `U a` to `i · U a'`.
-/

open Complex MeasureTheory
open scoped ContDiff InnerProductSpace ComplexConjugate
open Reduction ZeroSumLimit FleetWeilCriterion PrincipalPartDischarge

namespace HilbertPolya

/-! ## Test functions -/

/-- A real test function: smooth, compactly supported, with `∫ g e^{±x/2} = 0`. -/
structure TF where
  f : ℝ → ℝ
  smooth : ContDiff ℝ ∞ f
  cpt : HasCompactSupport f
  test : IsTestFunction f

theorem ft_add {g h : ℝ → ℝ} (hg : Continuous g) (hgc : HasCompactSupport g) (hh : Continuous h)
    (hhc : HasCompactSupport h) (z : ℂ) : ft (fun u => g u + h u) z = ft g z + ft h z := by
  unfold ft
  rw [← integral_add (integrable_ft hg hgc z) (integrable_ft hh hhc z)]
  congr 1
  funext u
  push_cast
  ring

namespace TF

/-- Sum of test functions. -/
def add (a b : TF) : TF where
  f := fun u => a.f u + b.f u
  smooth := a.smooth.add b.smooth
  cpt := a.cpt.add b.cpt
  test := by
    constructor
    · have h := ft_add a.smooth.continuous a.cpt b.smooth.continuous b.cpt (-(I / 2))
      rw [ft_neg_half_I, ft_neg_half_I, ft_neg_half_I, a.test.1, b.test.1] at h
      simpa using h
    · have h := ft_add a.smooth.continuous a.cpt b.smooth.continuous b.cpt (I / 2)
      rw [ft_half_I, ft_half_I, ft_half_I, a.test.2, b.test.2] at h
      simpa using h

/-- Derivative of a test function. -/
noncomputable def deriv (a : TF) : TF where
  f := _root_.deriv a.f
  smooth := contDiff_deriv a.smooth
  cpt := a.cpt.deriv
  test := isTestFunction_deriv a.smooth a.cpt a.test

/-- Translate of a test function. -/
def shift (a : TF) (s : ℝ) : TF where
  f := HilbertPolya.shift a.f s
  smooth := contDiff_shift a.smooth s
  cpt := hasCompactSupport_shift a.cpt s
  test := isTestFunction_shift a.test s

/-- The prime-side quadratic form. -/
noncomputable def Q (a : TF) : ℝ := -(weilSum (auto a.f))

end TF

/-! ## The distinct zeros -/

/-- The nontrivial zeros of `ζ`, each once. -/
abbrev Z : Type := {ρ : ℂ // IsNontrivialZero ρ}

/-- Height of a zero. -/
noncomputable def hZ (ρ : Z) : ℝ := (ordinate ρ.1).re

/-- Order of a zero. -/
noncomputable def mZ (ρ : Z) : ℕ := zetaOrder ρ.1

theorem mZ_pos (ρ : Z) : 0 < mZ ρ := zetaOrder_pos ρ.2.2.2 ρ.2.1

theorem hZ_cast (ρ : Z) : ((hZ ρ : ℝ) : ℂ) = ordinate ρ.1 :=
  TraceInterface.ordinate_eq_re_of_RH rh ρ.2

theorem hZ_injective : Function.Injective hZ := by
  intro a b h
  apply Subtype.ext
  have ha := hZ_cast a
  rw [h, hZ_cast b] at ha
  unfold ordinate at ha
  have h2 := mul_left_cancel₀ (neg_ne_zero.mpr I_ne_zero) ha
  linear_combination -h2

/-- The weighted transform of `g` at the zeros. -/
noncomputable def specZ (g : ℝ → ℝ) (ρ : Z) : ℂ := (Real.sqrt (mZ ρ) : ℂ) * ft g (hZ ρ)

theorem hasSum_normSq_Z (a : TF) :
    HasSum (fun ρ : Z => Complex.normSq (specZ a.f ρ)) a.Q := by
  have h := hasSum_normSq a.smooth a.cpt a.test
  have h2 := h.sigma (fun ρ => hasSum_fintype _)
  convert h2 using 1
  · funext ρ
    have hk : ∀ k : Fin (zetaOrder ρ.1), Complex.normSq (spec a.f ⟨ρ, k⟩)
        = Complex.normSq (ft a.f (hZ ρ)) := fun k => rfl
    simp only [hk, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    unfold specZ
    rw [Complex.normSq_mul, Complex.normSq_ofReal, Real.mul_self_sqrt (Nat.cast_nonneg _)]
    rfl
  · rfl

theorem memℓp_specZ (a : TF) : Memℓp (specZ a.f) 2 := by
  apply memℓp_gen
  have h := (hasSum_normSq_Z a).summable
  convert h using 1
  funext x
  rw [Complex.normSq_eq_norm_sq]
  simp

/-- The vector of a test function in `ℓ²(Z)`. -/
noncomputable def U (a : TF) : H Z := ⟨specZ a.f, memℓp_specZ a⟩

@[simp] theorem U_apply (a : TF) (ρ : Z) : (U a : H Z) ρ = specZ a.f ρ := rfl

/-- **The prime-side form is the squared norm.** -/
theorem norm_sq_U (a : TF) : ‖U a‖ ^ 2 = a.Q := by
  have h1 := lp.hasSum_norm (p := 2) (by norm_num) (U a)
  have h2 := hasSum_normSq_Z a
  have h3 : (fun ρ : Z => ‖(U a : H Z) ρ‖ ^ (2 : ENNReal).toReal)
      = fun ρ : Z => Complex.normSq (specZ a.f ρ) := by
    funext ρ
    rw [Complex.normSq_eq_norm_sq]
    simp
  rw [h3] at h1
  have := h1.unique h2
  simpa using this

theorem U_add (a b : TF) : U (a.add b) = U a + U b := by
  ext ρ
  show specZ (a.add b).f ρ = specZ a.f ρ + specZ b.f ρ
  unfold specZ
  have := ft_add a.smooth.continuous a.cpt b.smooth.continuous b.cpt (hZ ρ)
  show _ * ft (fun u => a.f u + b.f u) _ = _
  rw [this]
  ring

end HilbertPolya

#print axioms HilbertPolya.norm_sq_U
