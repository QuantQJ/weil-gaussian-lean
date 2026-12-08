import FleetDaneshAutoBounds

noncomputable section
open Complex MeasureTheory Set
open scoped Real ContDiff
namespace FleetDaneshPoleBound
open FleetWeilCriterion FleetDaneshAutoBounds

lemma moment_product_eq {g : ℝ → ℝ} (hc : Continuous g) {A : ℝ}
    (hA : ∀ x, A < |x| → g x = 0) :
    (∫ x, g x * Real.exp (x/2)) * (∫ x, g x * Real.exp (-x/2)) =
      ∫ x, auto g x * Real.exp (x/2) := by
  have h := ft_auto hc hA (-(I/2))
  rw [neg_neg, ft_neg_half_I, ft_neg_half_I, ft_half_I] at h
  exact_mod_cast h.symm

lemma integral_auto_exp_le {g : ℝ → ℝ} (hc : Continuous g) {A : ℝ} (hA0 : 0 ≤ A)
    (hA : ∀ x, A < |x| → g x = 0) :
    |∫ x, auto g x * Real.exp (x/2)| ≤ 4*A*Real.exp A*auto g 0 := by
  have heq : (∫ x, auto g x * Real.exp (x/2)) =
      ∫ x in -(2*A)..(2*A), auto g x * Real.exp (x/2) := by
    rw [intervalIntegral.integral_of_le (by linarith), ← integral_Icc_eq_integral_Ioc]
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    have hx' : 2*A < |x| := by
      simp only [mem_Icc, not_and_or, not_le] at hx
      rcases hx with hx | hx
      · rw [abs_of_neg (by linarith)]; linarith
      · exact hx.trans_le (le_abs_self _)
    rw [auto_vanish hA x hx', zero_mul]
  have hb : ‖∫ x in -(2*A)..(2*A), auto g x * Real.exp (x/2)‖ ≤
      (auto g 0 * Real.exp A) * |2*A-(-(2*A))| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro x hx
    have hx' : x ≤ 2*A := by
      rw [uIoc_of_le (by linarith)] at hx
      exact hx.2
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul (abs_auto_le hc hA x) (Real.exp_le_exp.mpr (by linarith))
      (Real.exp_pos _).le (auto_zero_nonneg g)
  rw [Real.norm_eq_abs, ← heq, abs_of_nonneg (show 0 ≤ 2*A-(-(2*A)) by linarith)] at hb
  nlinarith

/-- A sufficient pole bound; deliberately not claimed to be the paper's sharp constant. -/
theorem abs_pole_le {g : ℝ → ℝ} (hc : Continuous g) {A : ℝ} (hA0 : 0 ≤ A)
    (hA : ∀ x, A < |x| → g x = 0) :
    |2 * (∫ x, g x * Real.exp (x/2)) * (∫ x, g x * Real.exp (-x/2))| ≤
      8*A*Real.exp A*auto g 0 := by
  rw [mul_assoc, moment_product_eq hc hA, abs_mul]
  rw [abs_of_pos (by norm_num : (0:ℝ)<2)]
  have h := integral_auto_exp_le hc hA0 hA
  nlinarith

end FleetDaneshPoleBound
