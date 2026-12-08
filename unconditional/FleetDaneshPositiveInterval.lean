import FleetDaneshPositivity
import FleetDaneshPoleBound
import FleetDaneshShortSupport
import FleetDaneshNormalization

/-! Unconditional positivity for sufficiently short real tests, and local normalization.
The threshold below is sufficient, not asserted sharp. No moving-interval prime formula
or final RH equivalence is assembled here. -/
noncomputable section
open Complex MeasureTheory Set
open scoped Real ContDiff
namespace FleetDaneshPositiveInterval
open FleetDaneshCriterion FleetWeilCriterion FleetDaneshAutoBounds
open FleetDaneshPositivity FleetDaneshPoleBound FleetDaneshShortSupport

def archConstant : ℝ := Real.log (4*Real.pi) + Real.eulerMascheroniConstant

def threshold : ℝ := min (Real.log 2 / 2)
  (Real.exp (-(2*(|archConstant|+4*Real.exp 1+3))))

lemma threshold_pos : 0 < threshold := by
  unfold threshold
  exact lt_min (by positivity) (Real.exp_pos _)

lemma threshold_lt_log_two : threshold < Real.log 2 := by
  have h : 0 < Real.log 2 := Real.log_pos (by norm_num)
  exact (min_le_left _ _).trans_lt (by linarith)

lemma threshold_le_one : threshold ≤ 1 := by
  apply (min_le_right _ _).trans
  exact Real.exp_le_one_iff.mpr (by linarith [abs_nonneg archConstant, Real.exp_pos (1:ℝ)])

lemma threshold_log_bound : Real.log threshold ≤ -(2*(|archConstant|+4*Real.exp 1+3)) := by
  have h := Real.log_le_log threshold_pos (min_le_right (Real.log 2 / 2)
    (Real.exp (-(2*(|archConstant|+4*Real.exp 1+3)))))
  rwa [Real.log_exp] at h

/-- Uniform coercivity on a fixed small centered interval. -/
theorem centered_coercive {g : ℝ → ℝ} (hs : ContDiff ℝ ∞ g)
    (hg : ∀ x, threshold/2 < |x| → g x = 0) :
    2*auto g 0 ≤ (Q (cpx g)).re := by
  have hT := threshold_pos
  have hT1 := threshold_le_one
  have hA : 0 ≤ threshold/2 := by positivity
  have ha := admissible_auto hs hA hg
  have hv : ∀ x, threshold < |x| → auto g x = 0 := by
    intro x hx
    apply auto_vanish hg
    linarith
  have hab : ∀ x, auto g x ≤ auto g 0 := fun x => (le_abs_self _).trans (abs_auto_le hs.continuous hg x)
  have harch := weilArchimedean_short_bound ha hT hT1 (auto_zero_nonneg g) hab hv
  have hp := abs_pole_le hs.continuous hA hg
  have hE : 0 ≤ auto g 0 := auto_zero_nonneg g
  have hexp : Real.exp (threshold/2) ≤ Real.exp 1 := Real.exp_le_exp.mpr (by linarith)
  have hpole : |2*(∫ x, g x*Real.exp (x/2))*(∫ x, g x*Real.exp (-x/2))| ≤
      4*Real.exp 1*auto g 0 := by
    apply hp.trans
    have hx := mul_le_mul_of_nonneg_right hexp hE
    have hx' := mul_le_mul_of_nonneg_right hT1 (mul_nonneg (Real.exp_pos (threshold/2)).le hE)
    nlinarith
  have harch' : weilArchimedean (auto g) ≤ (-4*Real.exp 1-2)*auto g 0 := by
    apply harch.trans
    have hl := threshold_log_bound
    have hc := le_abs_self archConstant
    have hb : archConstant+threshold+Real.log threshold/2 ≤ -4*Real.exp 1-2 := by linarith
    have hh := mul_le_mul_of_nonneg_left hb hE
    dsimp [archConstant] at hh
    nlinarith
  have hprime : weilSum (auto g) = weilArchimedean (auto g) := by
    unfold weilSum
    have he : (∑' p : Nat.Primes, weilNonArchimedean p (auto g)) =
        FleetWeilNonArch.vonMangoldtSum (auto g) :=
      FleetWeilNonArch.sum_weilNonArchimedean_eq hv
    rw [he, vonMangoldtSum_eq_zero_of_short threshold_lt_log_two hv, add_zero]
  rw [Q_eq_explicit hs hA hg, Complex.ofReal_re, hprime]
  have hpneg := (abs_le.mp hpole).1
  linarith

/-- A nonzero smooth real test of sufficiently short centered support has positive energy. -/
theorem centered_positive {g : ℝ → ℝ} (hs : ContDiff ℝ ∞ g)
    (hg : ∀ x, threshold/2 < |x| → g x = 0) (hne : g ≠ 0) :
    0 < (Q (cpx g)).re := by
  have he := auto_zero_pos hs.continuous hg hne
  have hc := centered_coercive hs hg
  linarith

/-- Translation gives positivity and reality on any interval of length at most threshold. -/
theorem short_support_positive {f : ℝ → ℝ} {a d : ℝ}
    (hf : ContDiff ℝ ∞ f) (hne : f ≠ 0) (_hd : 0 < d) (hdT : d ≤ threshold)
    (hs : ∀ x, f x ≠ 0 → x ∈ Set.Icc a (a+d)) :
    0 < (Q (cpx f)).re ∧ (Q (cpx f)).im = 0 := by
  let c : ℝ := a+d/2
  let g : ℝ → ℝ := fun x => f (x+c)
  have hg : ContDiff ℝ ∞ g := hf.comp (contDiff_id.add contDiff_const)
  have hg0 : g ≠ 0 := by
    intro hz
    apply hne
    funext x
    have h := congrFun hz (x-c)
    simpa [g] using h
  have hgs : ∀ x, threshold/2 < |x| → g x = 0 := by
    intro x hx
    by_contra hn
    have hi := hs (x+c) hn
    have ha : -(d/2) ≤ x ∧ x ≤ d/2 := by
      dsimp [c] at hi
      constructor <;> linarith [hi.1, hi.2]
    have hab : |x| ≤ threshold/2 := abs_le.mpr ⟨by linarith [ha.1], by linarith [ha.2]⟩
    linarith
  have he : cpx g = tr (-c) (cpx f) := by
    funext x
    simp [cpx, g, tr]
  have hQ : Q (cpx g) = Q (cpx f) := by rw [he, Q_tr]
  have hp := centered_positive hg hgs hg0
  have hr := Q_im_eq_zero hg (show 0 ≤ threshold/2 by have := threshold_pos; positivity) hgs
  rw [hQ] at hp hr
  exact ⟨hp, hr⟩

/-- The normalized and multiplicative inequalities coincide on short supported real tests.
This supplies the normalization bridge only; no global criterion is assembled. -/
theorem normalized_iff_multiplicative {f g : ℝ → ℝ} {a b d e η L : ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hf0 : f ≠ 0) (hg0 : g ≠ 0)
    (hd : 0 < d) (he : 0 < e) (hdT : d ≤ threshold) (heT : e ≤ threshold)
    (hfs : ∀ x, f x ≠ 0 → x ∈ Set.Icc a (a+d))
    (hgs : ∀ x, g x ≠ 0 → x ∈ Set.Icc b (b+e)) :
    normalizedRatio (cpx f) (cpx g) ≤ Real.exp (η*L) ↔
      ‖B (cpx f) (cpx g)‖^2 ≤ Real.exp (2*η*L)*(‖Q (cpx f)‖*‖Q (cpx g)‖) := by
  obtain ⟨hfp,hfr⟩ := short_support_positive hf hf0 hd hdT hfs
  obtain ⟨hgp,hgr⟩ := short_support_positive hg hg0 he heT hgs
  exact normalizedRatio_cpx_le_exp_iff hfr hgr hfp hgp

end FleetDaneshPositiveInterval
