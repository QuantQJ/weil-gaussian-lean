import FleetWeilPositivity

noncomputable section
open MeasureTheory Set
open scoped Real ContDiff
namespace FleetDaneshAutoBounds
open FleetWeilCriterion

lemma auto_zero (g : ℝ → ℝ) : auto g 0 = ∫ t, (g t)^2 := by
  simp [auto_apply, pow_two]

lemma integrable_sq {g : ℝ → ℝ} (hc : Continuous g) {A : ℝ}
    (hA : ∀ x, A < |x| → g x = 0) : Integrable (fun t => (g t)^2) := by
  apply (hc.pow 2).integrable_of_hasCompactSupport
  exact hasCompactSupport_of_radius (fun x hx => by change (g x)^2 = 0; rw [hA x hx]; norm_num)

lemma auto_zero_nonneg (g : ℝ → ℝ) : 0 ≤ auto g 0 := by
  rw [auto_zero]
  exact integral_nonneg (fun _ => sq_nonneg _)

lemma auto_zero_pos {g : ℝ → ℝ} (hc : Continuous g) {A : ℝ}
    (hA : ∀ x, A < |x| → g x = 0) (hne : g ≠ 0) : 0 < auto g 0 := by
  have hex : ∃ x, g x ≠ 0 := Function.ne_iff.mp hne
  obtain ⟨x, hx⟩ := hex
  rw [auto_zero]
  exact integral_pos_of_integrable_nonneg_nonzero (hc.pow 2) (integrable_sq hc hA)
    (fun _ => sq_nonneg _) (pow_ne_zero 2 hx)

lemma auto_even (g : ℝ → ℝ) (x : ℝ) : auto g (-x) = auto g x := by
  simp only [auto_apply, sub_neg_eq_add]
  have h := integral_sub_right_eq_self (fun t : ℝ => g t * g (t + x)) (μ := volume) x
  simp only [sub_add_cancel] at h
  rw [← h]
  congr 1
  funext t
  ring

lemma abs_auto_le {g : ℝ → ℝ} (hc : Continuous g) {A : ℝ}
    (hA : ∀ x, A < |x| → g x = 0) (x : ℝ) : |auto g x| ≤ auto g 0 := by
  have hi := integrable_sq hc hA
  have hs : Integrable (fun t : ℝ => (g (t-x))^2) := hi.comp_sub_right x
  have hp : Integrable (fun t : ℝ => g t * g (t-x)) := by
    apply (hc.mul (hc.comp (continuous_id.sub continuous_const))).integrable_of_hasCompactSupport
    exact hasCompactSupport_of_radius (fun t ht => by change g t * g (t-x) = 0; rw [hA t ht, zero_mul])
  have hpoint : ∀ t : ℝ, |g t * g (t-x)| ≤ ((g t)^2 + (g (t-x))^2)/2 := by
    intro t
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (g t - g (t-x)), sq_nonneg (g t + g (t-x))]
  rw [auto_apply, auto_zero]
  calc |∫ t, g t * g (t-x)| ≤ ∫ t, |g t * g (t-x)| := abs_integral_le_integral_abs
    _ ≤ ∫ t, ((g t)^2 + (g (t-x))^2)/2 := integral_mono hp.abs ((hi.add hs).div_const 2) hpoint
    _ = ∫ t, (g t)^2 := by
      rw [integral_div, integral_add hi hs, integral_sub_right_eq_self (fun t : ℝ => (g t)^2) (μ := volume) x]
      ring

lemma vonMangoldtSum_eq_zero_of_short {f : ℝ → ℝ} {d : ℝ} (hd : d < Real.log 2)
    (hf : ∀ x, d < |x| → f x = 0) : FleetWeilNonArch.vonMangoldtSum f = 0 := by
  unfold FleetWeilNonArch.vonMangoldtSum
  have hz : ∀ n : ℕ, ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-(1 / 2) : ℝ) * (f (Real.log n) + f (-Real.log n)) = 0 := by
    intro n
    by_cases hn : 2 ≤ n
    · have hl : Real.log 2 ≤ Real.log (n : ℝ) :=
        Real.log_le_log (by norm_num) (by exact_mod_cast hn)
      have hp : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
      rw [hf (Real.log n) (by rw [abs_of_nonneg hp]; linarith),
        hf (-Real.log n) (by rw [abs_neg, abs_of_nonneg hp]; linarith)]
      ring
    · have hn' : n = 0 ∨ n = 1 := by omega
      rcases hn' with rfl | rfl <;> simp
  simp_rw [hz]
  simp

end FleetDaneshAutoBounds
