import Arithmetic
import Fiber

/-!
# The test functions fill the space

Translating a test function multiplies its spectral vector by a phase; applying `D² − 1/4` to any
smooth compactly supported function gives a test function. With `Fiber.tsum_fiber_eq_zero` this
shows: a vector of `ℓ²(Index)` orthogonal to every `spectral g` has zero sum over each set of
indices sharing a zero.
-/

open Complex MeasureTheory
open scoped ContDiff InnerProductSpace
open Reduction ZeroSumLimit FleetWeilCriterion

namespace HilbertPolya

/-! ## Translation -/

/-- Translate by `s`. -/
def shift (g : ℝ → ℝ) (s : ℝ) : ℝ → ℝ := fun u => g (u - s)

theorem ft_shift (g : ℝ → ℝ) (s : ℝ) (z : ℂ) : ft (shift g s) z = exp (I * z * s) * ft g z := by
  unfold ft shift
  have h := integral_sub_right_eq_self (μ := volume) (fun v : ℝ => (g v : ℂ) * exp (I * z * ((v + s : ℝ) : ℂ))) s
  have e1 : (fun x : ℝ => (g (x - s) : ℂ) * exp (I * z * (((x - s) + s : ℝ) : ℂ)))
      = fun u : ℝ => (g (u - s) : ℂ) * exp (I * z * (u : ℂ)) := by
    funext u; simp
  rw [e1] at h
  rw [h, ← integral_const_mul]
  congr 1
  funext v
  rw [show I * z * ((v + s : ℝ) : ℂ) = I * z * s + I * z * v by push_cast; ring, Complex.exp_add]
  ring

theorem contDiff_shift {g : ℝ → ℝ} (hs : ContDiff ℝ ∞ g) (s : ℝ) : ContDiff ℝ ∞ (shift g s) :=
  hs.comp (contDiff_id.sub contDiff_const)

theorem hasCompactSupport_shift {g : ℝ → ℝ} (hc : HasCompactSupport g) (s : ℝ) :
    HasCompactSupport (shift g s) :=
  hc.comp_homeomorph (Homeomorph.subRight s)

theorem isTestFunction_shift {g : ℝ → ℝ} (ht : IsTestFunction g) (s : ℝ) :
    IsTestFunction (shift g s) := by
  constructor
  · have h := ft_shift g s (-(I / 2))
    rw [ft_neg_half_I, ft_neg_half_I, ht.1] at h
    simpa using h
  · have h := ft_shift g s (I / 2)
    rw [ft_half_I, ft_half_I, ht.2] at h
    simpa using h

theorem spec_shift (g : ℝ → ℝ) (s : ℝ) (x : Index) :
    spec (shift g s) x = exp (I * (height x : ℂ) * s) * spec g x :=
  ft_shift g s _

/-! ## Linearity of the transform, and `D² − 1/4` -/

theorem integrable_ft {h : ℝ → ℝ} (hcont : Continuous h) (hc : HasCompactSupport h) (z : ℂ) :
    Integrable fun u : ℝ => (h u : ℂ) * exp (I * z * u) :=
  ((Complex.continuous_ofReal.comp hcont).mul
    (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))).integrable_of_hasCompactSupport
    (hc.comp_left Complex.ofReal_zero).mul_right

/-- `P h = h'' − h/4`. -/
noncomputable def P (h : ℝ → ℝ) : ℝ → ℝ := fun u => deriv (deriv h) u - (1 / 4) * h u

theorem contDiff_P {h : ℝ → ℝ} (hs : ContDiff ℝ ∞ h) : ContDiff ℝ ∞ (P h) :=
  (contDiff_deriv (contDiff_deriv hs)).sub (contDiff_const.mul hs)

theorem hasCompactSupport_P {h : ℝ → ℝ} (hc : HasCompactSupport h) : HasCompactSupport (P h) :=
  hc.deriv.deriv.sub hc.mul_left

theorem ft_P {h : ℝ → ℝ} (hs : ContDiff ℝ ∞ h) (hc : HasCompactSupport h) (z : ℂ) :
    ft (P h) z = -(z ^ 2 + 1 / 4) * ft h z := by
  have h2 : ft (deriv (deriv h)) z = -I * z * (-I * z * ft h z) := by
    rw [ft_deriv (contDiff_deriv hs) hc.deriv, ft_deriv hs hc]
  have hI1 := integrable_ft (contDiff_deriv (contDiff_deriv hs)).continuous hc.deriv.deriv z
  have hI2 := (integrable_ft hs.continuous hc z).const_mul (1 / 4 : ℂ)
  have hsplit : ft (P h) z = ft (deriv (deriv h)) z - (1 / 4 : ℂ) * ft h z := by
    unfold ft P
    rw [← integral_const_mul, ← integral_sub hI1 hI2]
    congr 1
    funext u
    push_cast
    ring
  rw [hsplit, h2]
  have : -I * z * (-I * z * ft h z) = (I * I) * (z ^ 2 * ft h z) := by ring
  rw [this, I_mul_I]
  ring

theorem isTestFunction_P {h : ℝ → ℝ} (hs : ContDiff ℝ ∞ h) (hc : HasCompactSupport h) :
    IsTestFunction (P h) := by
  have hz1 : (-(I / 2)) ^ 2 + 1 / 4 = (0 : ℂ) := by
    rw [neg_sq, div_pow, I_sq]; norm_num
  have hz2 : (I / 2) ^ 2 + 1 / 4 = (0 : ℂ) := by
    rw [div_pow, I_sq]; norm_num
  constructor
  · have h1 := ft_P hs hc (-(I / 2))
    rw [hz1, neg_zero, zero_mul, ft_neg_half_I] at h1
    exact_mod_cast h1
  · have h1 := ft_P hs hc (I / 2)
    rw [hz2, neg_zero, zero_mul, ft_half_I] at h1
    exact_mod_cast h1

/-! ## A test function that sees a given height -/

theorem exists_spec_ne_zero (γ0 : ℝ) :
    ∃ g : ℝ → ℝ, ∃ (_ : ContDiff ℝ ∞ g) (_ : HasCompactSupport g) (_ : IsTestFunction g),
      ft g γ0 ≠ 0 := by
  let b : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  have hb : ContDiff ℝ ∞ (b : ℝ → ℝ) := b.contDiff
  have hbc : HasCompactSupport (b : ℝ → ℝ) := b.hasCompactSupport
  have hbpos : 0 < ∫ u, b u := b.integral_pos
  let hC : ℝ → ℝ := fun u => b u * Real.cos (γ0 * u)
  let hS : ℝ → ℝ := fun u => b u * Real.sin (γ0 * u)
  have hCs : ContDiff ℝ ∞ hC := hb.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))
  have hSs : ContDiff ℝ ∞ hS := hb.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))
  have hCc : HasCompactSupport hC := hbc.mul_right
  have hSc : HasCompactSupport hS := hbc.mul_right
  have key : ft hC γ0 - I * ft hS γ0 = ((∫ u, b u : ℝ) : ℂ) := by
    unfold ft
    rw [← integral_const_mul, ← integral_sub (integrable_ft hCs.continuous hCc _)
      ((integrable_ft hSs.continuous hSc _).const_mul I),
      show ((∫ u, b u : ℝ) : ℂ) = ∫ u : ℝ, ((b u : ℝ) : ℂ) from integral_ofReal.symm]
    congr 1
    funext u
    simp only [hC, hS]
    push_cast
    have e : exp (I * γ0 * u) = Complex.cos (γ0 * u) + Complex.sin (γ0 * u) * I := by
      rw [← Complex.exp_mul_I]; congr 1; ring
    rw [e]
    have h1 := Complex.cos_sq_add_sin_sq ((γ0 : ℂ) * u)
    linear_combination (b u : ℂ) * h1 - (b u : ℂ) * Complex.sin (γ0 * u) ^ 2 * Complex.I_sq
  have hne : ft hC γ0 ≠ 0 ∨ ft hS γ0 ≠ 0 := by
    by_contra hcon
    push Not at hcon
    rw [hcon.1, hcon.2] at key
    simp only [mul_zero, sub_zero] at key
    exact hbpos.ne' (by exact_mod_cast key.symm)
  have hfac : (-(((γ0 : ℂ)) ^ 2 + 1 / 4)) ≠ 0 := by
    have h1 : (((γ0 : ℂ)) ^ 2 + 1 / 4) = ((γ0 ^ 2 + 1 / 4 : ℝ) : ℂ) := by push_cast; ring
    have h2 : (γ0 ^ 2 + 1 / 4 : ℝ) ≠ 0 := by positivity
    rw [h1, neg_ne_zero]
    exact_mod_cast h2
  rcases hne with h | h
  · exact ⟨P hC, contDiff_P hCs, hasCompactSupport_P hCc, isTestFunction_P hCs hCc, by
      rw [ft_P hCs hCc]; exact mul_ne_zero hfac h⟩
  · exact ⟨P hS, contDiff_P hSs, hasCompactSupport_P hSc, isTestFunction_P hSs hSc, by
      rw [ft_P hSs hSc]; exact mul_ne_zero hfac h⟩

/-! ## Orthogonal to every test function ⇒ zero on each zero -/

/-- If `c ∈ ℓ²(Index)` is orthogonal to `spectral g` for every test function `g`, then for each
index `x0` the entries of `c` at the indices with the same height sum to zero. -/
theorem fiber_sum_eq_zero (c : H Index)
    (horth : ∀ (g : ℝ → ℝ) (hs : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
      (ht : IsTestFunction g), ⟪spectral hs hc ht, c⟫_ℂ = 0)
    (x0 : Index) : ∑' x : Index, (if height x = height x0 then c x else 0) = 0 := by
  classical
  obtain ⟨g, hs, hc, ht, hne⟩ := exists_spec_ne_zero (height x0)
  let a : Index → ℂ := fun x => ⟪spec g x, c x⟫_ℂ
  have hsum : Summable fun x => ‖a x‖ :=
    summable_norm_iff.mpr (lp.summable_inner (spectral hs hc ht) c)
  have hzero : ∀ s : ℝ, ∑' x, a x * exp (I * ((-height x : ℝ) : ℂ) * s) = 0 := by
    intro s
    have h := horth (shift g s) (contDiff_shift hs s) (hasCompactSupport_shift hc s)
      (isTestFunction_shift ht s)
    rw [lp.inner_eq_tsum] at h
    rw [← h]
    congr 1
    funext x
    show a x * _ = ⟪spec (shift g s) x, c x⟫_ℂ
    have hconj : (starRingEnd ℂ) (exp (I * (height x : ℂ) * s))
        = exp (I * ((-height x : ℝ) : ℂ) * s) := by
      rw [← Complex.exp_conj]
      congr 1
      simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
      push_cast
      ring
    rw [spec_shift, show exp (I * (height x : ℂ) * s) * spec g x
      = exp (I * (height x : ℂ) * s) • spec g x from rfl, inner_smul_left, hconj]
    exact mul_comm _ _
  have hf := tsum_fiber_eq_zero a (fun x => -height x) hsum hzero (-height x0)
  have e : ∀ x, (if -height x = -height x0 then a x else 0)
      = (starRingEnd ℂ) (ft g (height x0)) * (if height x = height x0 then c x else 0) := by
    intro x
    by_cases hx : height x = height x0
    · simp only [hx, ite_true]
      show ⟪spec g x, c x⟫_ℂ = _
      unfold spec
      rw [hx, RCLike.inner_apply]
      ring
    · have hx' : ¬ (-height x = -height x0) := fun h => hx (neg_injective h)
      simp [hx, hx']
  simp_rw [e] at hf
  rw [tsum_mul_left] at hf
  exact (mul_eq_zero.mp hf).resolve_left ((map_ne_zero _).mpr hne)

end HilbertPolya

#print axioms HilbertPolya.fiber_sum_eq_zero
