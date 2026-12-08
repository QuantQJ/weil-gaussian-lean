import FleetDaneshCriterion
import FleetWeilPositivity

/-! Bridge for the real tests in Danesh's two-interval criterion.
No RH assumption, added axiom, or moment-vanishing condition is used. -/
noncomputable section
open Complex MeasureTheory Set Filter Topology
open scoped Real ContDiff
namespace FleetDaneshPositivity
open FleetDaneshCriterion FleetWeilCriterion

lemma H_eq_ft (g : ℝ → ℝ) (z : ℂ) :
    H (cpx g) z = ft g (-I * z) := by
  unfold H cpx ft
  congr 1
  funext x
  congr 1
  congr 1
  ring_nf
  simp [Complex.I_sq]

lemma H_conj_real (g : ℝ → ℝ) (z : ℂ) :
    (starRingEnd ℂ) (H (cpx g) (-(starRingEnd ℂ) z)) = H (cpx g) (-z) := by
  unfold H cpx
  rw [← integral_conj]
  apply integral_congr_ae
  filter_upwards [] with x
  simp only [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_neg,
    RingHomCompTriple.comp_apply, RingHom.id_apply]

lemma term_eq_ft (g : ℝ → ℝ) (x : ZeroSumLimit.Index) :
    term (cpx g) (cpx g) x =
      ft g (Reduction.ordinate (ZeroSumLimit.canonical x)) *
        ft g (-Reduction.ordinate (ZeroSumLimit.canonical x)) := by
  unfold term
  rw [H_conj_real, H_eq_ft, H_eq_ft]
  congr 1; congr 1; unfold zc Reduction.ordinate; ring

/-- Exact diagonal explicit formula. Pole terms are retained. -/
theorem Q_eq_explicit {g : ℝ → ℝ} (hs : ContDiff ℝ ∞ g) {A : ℝ} (hA0 : 0 ≤ A)
    (hA : ∀ x, A < |x| → g x = 0) :
    Q (cpx g) =
      (((2 * (∫ x, g x * Real.exp (x / 2)) * (∫ x, g x * Real.exp (-x / 2)) -
        weilSum (auto g) : ℝ) : ℂ)) := by
  have h := admissible_auto hs hA0 hA
  have hE := explicit_formula_weilSum ZeroSumLimit.multEnum_canonical h
  have hft : ∀ z : ℂ, TestFunctions.hfun (2 * A + 1) (cF (auto g)) z = ft g z * ft g (-z) := by
    intro z
    rw [show cF (auto g) = fun u => ((auto g u : ℝ) : ℂ) from rfl,
      hfun_ofReal_eq_ft h.B_nonneg h.B_lt h.vanish, ft_auto hs.continuous hA]
  rw [Gt_zero_eq, Gt_one_eq, hft, hft, neg_neg, ft_half_I, ft_neg_half_I] at hE
  have heq := hE.tsum_eq
  unfold Q B
  simp_rw [term_eq_ft]
  rw [← show (fun i => TestFunctions.hfun (2 * A + 1) (cF (auto g))
      (Reduction.ordinate (ZeroSumLimit.canonical i))) =
      (fun i => ft g (Reduction.ordinate (ZeroSumLimit.canonical i)) *
        ft g (-Reduction.ordinate (ZeroSumLimit.canonical i))) from funext (fun i => hft _)]
  rw [heq]
  push_cast
  ring

/-- Reality of the diagonal follows unconditionally from the explicit formula. -/
theorem Q_im_eq_zero {g : ℝ → ℝ} (hs : ContDiff ℝ ∞ g) {A : ℝ} (hA0 : 0 ≤ A)
    (hA : ∀ x, A < |x| → g x = 0) : (Q (cpx g)).im = 0 := by
  rw [Q_eq_explicit hs hA0 hA]
  rfl

end FleetDaneshPositivity
