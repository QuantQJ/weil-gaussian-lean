import FleetDaneshCriterion

/-!
# The algebraic normalization bridge

This file only converts the multiplicative bound into the normalized ratio
when the two diagonal values are real and strictly positive. Positivity is an
explicit hypothesis; no Riemann hypothesis or short-support estimate is used.
-/

set_option autoImplicit false
noncomputable section

namespace FleetDaneshCriterion

/-- Norm of a real complex number with nonnegative real part. -/
lemma norm_eq_re_of_im_zero_of_nonneg {q : ℂ} (him : q.im = 0) (hre : 0 ≤ q.re) :
    ‖q‖ = q.re := by
  have hq : q = (q.re : ℂ) := by
    apply Complex.ext <;> simp [him]
  calc ‖q‖ = ‖(q.re : ℂ)‖ := congrArg norm hq
    _ = q.re := Complex.norm_of_nonneg hre

/-- Pure algebra: the ratio and squared bound agree for positive real diagonal values. -/
theorem normalized_le_exp_iff {b qf qg : ℂ} {η L : ℝ}
    (hf_im : qf.im = 0) (hg_im : qg.im = 0)
    (hf_pos : 0 < qf.re) (hg_pos : 0 < qg.re) :
    ‖b‖ / Real.sqrt (qf.re * qg.re) ≤ Real.exp (η * L) ↔
      ‖b‖ ^ 2 ≤ Real.exp (2 * η * L) * (‖qf‖ * ‖qg‖) := by
  have hp : 0 < qf.re * qg.re := mul_pos hf_pos hg_pos
  have hs : 0 < Real.sqrt (qf.re * qg.re) := Real.sqrt_pos.2 hp
  have he : Real.exp (η * L) ^ 2 = Real.exp (2 * η * L) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rw [div_le_iff₀ hs, ← sq_le_sq₀ (norm_nonneg b)
    (mul_nonneg (Real.exp_pos _).le hs.le), mul_pow, Real.sq_sqrt hp.le, he,
    norm_eq_re_of_im_zero_of_nonneg hf_im hf_pos.le,
    norm_eq_re_of_im_zero_of_nonneg hg_im hg_pos.le]

/-- Danesh's ratio; its use as a normalization requires positive real diagonal values. -/
def normalizedRatio (f g : ℝ → ℂ) : ℝ :=
  ‖B f g‖ / Real.sqrt ((Q f).re * (Q g).re)

/-- Normalization for the existing zero-side forms and real test functions. -/
theorem normalizedRatio_cpx_le_exp_iff {φ ψ : ℝ → ℝ} {η L : ℝ}
    (hφ_im : (Q (cpx φ)).im = 0) (hψ_im : (Q (cpx ψ)).im = 0)
    (hφ_pos : 0 < (Q (cpx φ)).re) (hψ_pos : 0 < (Q (cpx ψ)).re) :
    normalizedRatio (cpx φ) (cpx ψ) ≤ Real.exp (η * L) ↔
      ‖B (cpx φ) (cpx ψ)‖ ^ 2 ≤
        Real.exp (2 * η * L) * (‖Q (cpx φ)‖ * ‖Q (cpx ψ)‖) :=
  normalized_le_exp_iff hφ_im hψ_im hφ_pos hψ_pos

end FleetDaneshCriterion
