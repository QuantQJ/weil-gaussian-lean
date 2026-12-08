import FleetWeilPositivity
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Elementary short-support bound for the archimedean functional

This module proves the analytic estimate needed for unconditional short-support
positivity, directly in physical space. No Plancherel theorem or asymptotic
estimate for the digamma function is required. For a function bounded above by
its nonnegative value at zero and supported in `[-δ, δ]`, `0 < δ ≤ 1`,

`weilArchimedean f ≤ f 0 * (log (4π) + γ + δ + (log δ)/2)`.

On `(0, δ)` the integrand is at most `f 0`. On `(δ, 1)` it is at most
`-f 0/(2x)`, and beyond `1` it is nonpositive. The logarithmic term therefore
forces negativity as the support shrinks. Autocorrelations satisfy the required
pointwise upper bound; combining this result with the pole-term bound and the
absence of prime contributions yields strict short-support positivity.
-/

noncomputable section
open MeasureTheory Set
open scoped Real

namespace FleetDaneshShortSupport
open FleetWeilCriterion

lemma exp_sub_exp_neg_pos {x : ℝ} (hx : 0 < x) :
    0 < Real.exp x - Real.exp (-x) := by
  exact sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith))

/-- A uniform bound for the regular part of the archimedean integrand. -/
lemma weilIntegrand_le_at_zero {f : ℝ → ℝ} {x : ℝ}
    (hx : 0 < x) (h0 : 0 ≤ f 0) (hp : f x ≤ f 0) (hm : f (-x) ≤ f 0) :
    weilIntegrand f x ≤ f 0 := by
  have hE : 1 ≤ Real.exp (x / 2) := Real.one_le_exp (by linarith)
  have hneg : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hs : Real.exp (x / 2) * Real.exp (x / 2) = Real.exp x := by
    rw [← Real.exp_add]; congr 1; ring
  have hinv : Real.exp (-x / 2) * Real.exp (x / 2) = 1 := by
    rw [← Real.exp_add, show -x / 2 + x / 2 = 0 by ring, Real.exp_zero]
  unfold weilIntegrand
  apply (div_le_iff₀ (exp_sub_exp_neg_pos hx)).mpr
  calc
    (f x + f (-x) - 2 * Real.exp (-x / 2) * f 0) * Real.exp (x / 2)
        ≤ (2 * f 0 - 2 * Real.exp (-x / 2) * f 0) * Real.exp (x / 2) :=
      mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
    _ = 2 * f 0 * (Real.exp (x / 2) - 1) := by nlinarith [hinv]
    _ ≤ f 0 * (Real.exp x - Real.exp (-x)) := by
      have h := sq_nonneg (Real.exp (x / 2) - 1)
      have ht : 2 * (Real.exp (x / 2) - 1) ≤ Real.exp x - Real.exp (-x) := by
        nlinarith [hs]
      nlinarith [mul_nonneg h0 (sub_nonneg.mpr ht)]

lemma exp_sub_exp_neg_le {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.exp x - Real.exp (-x) ≤ 4 * x := by
  have hp := Real.abs_exp_sub_one_le (x := x) (by simpa [abs_of_nonneg hx] using hx1)
  have hm := Real.abs_exp_sub_one_le (x := -x) (by simpa [abs_neg, abs_of_nonneg hx] using hx1)
  rw [abs_of_nonneg hx] at hp
  rw [abs_neg, abs_of_nonneg hx] at hm
  have hp' := (abs_le.mp hp).2
  have hm' := (abs_le.mp hm).1
  linarith

/-- The negative tail has logarithmically divergent mass as the support shrinks. -/
lemma weilIntegrand_tail_le {f : ℝ → ℝ} {x : ℝ}
    (hx : 0 < x) (hx1 : x ≤ 1) (h0 : 0 ≤ f 0)
    (hp : f x = 0) (hm : f (-x) = 0) :
    weilIntegrand f x ≤ -(f 0 / (2 * x)) := by
  have hinv : Real.exp (-x / 2) * Real.exp (x / 2) = 1 := by
    rw [← Real.exp_add, show -x / 2 + x / 2 = 0 by ring, Real.exp_zero]
  have he : weilIntegrand f x = -(2 * f 0) / (Real.exp x - Real.exp (-x)) := by
    unfold weilIntegrand
    rw [hp, hm]
    congr 1
    nlinarith [hinv]
  rw [he, neg_div, neg_le_neg_iff]
  apply (div_le_div_iff₀ (by positivity : 0 < 2 * x) (exp_sub_exp_neg_pos hx)).mpr
  have := mul_le_mul_of_nonneg_left (exp_sub_exp_neg_le hx.le hx1) h0
  nlinarith

/-- Integrability of the physical archimedean kernel, extracted from its regularized form. -/
lemma integrableOn_weilIntegrand {f : ℝ → ℝ} {a B : ℝ} (h : Admissible f a B) :
    IntegrableOn (weilIntegrand f) (Ioi 0) := by
  have hq : IntegrableOn (fun v => 2 * f 0 * (Real.exp (-v) / (1 + Real.exp (-v)))) (Ioi 0) := by
    have hqc : Continuous (fun v : ℝ => 2 * f 0 * (Real.exp (-v) / (1 + Real.exp (-v)))) :=
      continuous_const.mul ((Real.continuous_exp.comp continuous_neg).div
        (continuous_const.add (Real.continuous_exp.comp continuous_neg)) (fun v => by positivity))
    refine ((exp_neg_integrableOn_Ioi 0 one_pos).const_mul (2 * |f 0|)).mono'
      hqc.aestronglyMeasurable ((ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun v _ => ?_))
    rw [Real.norm_eq_abs, abs_mul, abs_mul, show |(2 : ℝ)| = 2 by norm_num,
      abs_of_pos (by positivity : 0 < Real.exp (-v) / (1 + Real.exp (-v)))]
    refine le_trans (mul_le_mul_of_nonneg_left (div_le_self (Real.exp_pos _).le ?_)
      (by positivity)) (le_of_eq ?_)
    · linarith [Real.exp_pos (-v)]
    · ring_nf
  refine (h.integrableOn_phiW_div.sub hq).congr_fun (fun v hv => ?_) measurableSet_Ioi
  simp only [Pi.sub_apply]
  rw [phiW_div_eq f (mem_Ioi.mp hv)]
  ring

/-- An elementary physical-space short-support estimate. -/
theorem weilArchimedean_short_bound {f : ℝ → ℝ} {a B δ : ℝ}
    (h : Admissible f a B) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (h0 : 0 ≤ f 0) (hb : ∀ x, f x ≤ f 0)
    (hv : ∀ x, δ < |x| → f x = 0) :
    weilArchimedean f ≤
      f 0 * (Real.log (4 * Real.pi) + Real.eulerMascheroniConstant + δ + Real.log δ / 2) := by
  have hi := integrableOn_weilIntegrand h
  have hiδ : IntegrableOn (weilIntegrand f) (Ioi δ) := hi.mono_set (fun x hx => lt_trans hδ hx)
  have hi1 : IntegrableOn (weilIntegrand f) (Ioi 1) := hi.mono_set (fun x hx => show 0 < x from lt_trans (by norm_num : (0 : ℝ) < 1) hx)
  have hid : IntervalIntegrable (weilIntegrand f) volume 0 δ :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hδ.le).mpr (hi.mono_set Ioc_subset_Ioi_self)
  have hid1 : IntervalIntegrable (weilIntegrand f) volume δ 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hδ1).mpr (hiδ.mono_set Ioc_subset_Ioi_self)
  have hsmall : (∫ x in 0..δ, weilIntegrand f x) ≤ δ * f 0 := by
    have hm := intervalIntegral.integral_mono_on_of_le_Ioo hδ.le hid
      (intervalIntegrable_const (c := f 0))
      (fun x hx => weilIntegrand_le_at_zero hx.1 h0 (hb x) (hb (-x)))
    simpa using hm
  have hlarge : (∫ x in Ioi (1 : ℝ), weilIntegrand f x) ≤ 0 := by
    apply integral_nonpos_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    change 1 < x at hx
    have hxδ : δ < x := lt_of_le_of_lt hδ1 hx
    have hp := hv x (by simpa [abs_of_pos (lt_trans zero_lt_one hx)] using hxδ)
    have hm := hv (-x) (by simpa [abs_neg, abs_of_pos (lt_trans zero_lt_one hx)] using hxδ)
    unfold weilIntegrand
    rw [hp, hm]
    apply div_nonpos_of_nonpos_of_nonneg
    · apply mul_nonpos_of_nonpos_of_nonneg
      · have ht : 0 ≤ 2 * Real.exp (-x / 2) * f 0 := by positivity
        linarith
      · exact (Real.exp_pos _).le
    · exact (exp_sub_exp_neg_pos (lt_trans zero_lt_one hx)).le
  have hcont : ContinuousOn (fun x : ℝ => -(f 0 / (2 * x))) (Icc δ 1) := by
    apply ContinuousOn.neg
    apply continuousOn_const.div (continuousOn_const.mul continuousOn_id)
    intro x hx
    have hx0 : 0 < x := lt_of_lt_of_le hδ hx.1
    exact ne_of_gt (mul_pos (by norm_num) hx0)
  have hmid := intervalIntegral.integral_mono_on_of_le_Ioo hδ1 hid1
    (hcont.intervalIntegrable_of_Icc hδ1) (fun x hx =>
      weilIntegrand_tail_le (lt_trans hδ hx.1) hx.2.le h0
        (hv x (by simpa [abs_of_pos (lt_trans hδ hx.1)] using hx.1))
        (hv (-x) (by simpa [abs_neg, abs_of_pos (lt_trans hδ hx.1)] using hx.1)))
  have hmidval : (∫ x in δ..1, -(f 0 / (2 * x))) = f 0 * Real.log δ / 2 := by
    have he : (fun x : ℝ => -(f 0 / (2 * x))) = fun x => (-(f 0) / 2) * x⁻¹ := by
      funext x; simp [div_eq_mul_inv]; ring
    rw [he, intervalIntegral.integral_const_mul, integral_inv_of_pos hδ zero_lt_one]
    rw [Real.log_div (by norm_num) (ne_of_gt hδ), Real.log_one]
    ring
  rw [hmidval] at hmid
  have heδ := intervalIntegral.integral_interval_add_Ioi hi hiδ
  have he1 := intervalIntegral.integral_interval_add_Ioi hiδ hi1
  rw [weilArchimedean_eq]
  nlinarith

end FleetDaneshShortSupport
