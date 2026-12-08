import FleetDaneshPositiveInterval
import FleetDaneshComplexPositive

/-! Eventual normalization of the checked two-interval criterion.
The quantified bound remains a criterion, not an unconditional arithmetic assertion. -/
noncomputable section
open Complex MeasureTheory Set Filter Topology
open scoped ContDiff
namespace FleetDaneshNormalizedCriterion
open FleetDaneshCriterion FleetDaneshPositiveInterval

/-- Danesh's normalized bound on all real admissible pairs at all sufficiently large spans. -/
def NormalizedBound (w : ℝ → ℝ) (η : ℝ) : Prop :=
  ∃ L₀ : ℝ, ∀ L, L₀ ≤ L → ∀ f g : ℝ → ℝ, Admissible w L f g →
    normalizedRatio (cpx f) (cpx g) ≤ Real.exp (η*L)

lemma pair_normalization {w : ℝ → ℝ} {L η : ℝ} {f g : ℝ → ℝ}
    (hw : 0 < w L) (hsmall : w L ≤ threshold) (h : Admissible w L f g) :
    normalizedRatio (cpx f) (cpx g) ≤ Real.exp (η*L) ↔
      ‖B (cpx f) (cpx g)‖^2 ≤ Real.exp (2*η*L)*(‖Q (cpx f)‖*‖Q (cpx g)‖) := by
  rcases h with ⟨hf,hg,hf0,hg0,hfs,hgs⟩
  exact normalized_iff_multiplicative (a := 0) (b := L-w L) hf hg hf0 hg0 hw hw hsmall hsmall
    (by simpa using hfs) (by simpa using hgs)

lemma eventually_small_width {w : ℝ → ℝ} {Lstar : ℝ} (hw : WidthFn w Lstar) :
    ∃ L₁ : ℝ, ∀ L, L₁ ≤ L → 0 < w L ∧ w L ≤ threshold := by
  have hs : ∀ᶠ L in atTop, w L < threshold :=
    hw.tendsto_zero.eventually (gt_mem_nhds threshold_pos)
  obtain ⟨T,hT⟩ := eventually_atTop.mp hs
  refine ⟨max T Lstar, fun L hL => ⟨hw.pos L ((le_max_right _ _).trans hL), ?_⟩⟩
  exact (hT L ((le_max_left _ _).trans hL)).le

/-- The exact bridge from multiplicative to normalized eventual bounds, for every allowance. -/
theorem multiplicative_iff_normalized {w : ℝ → ℝ} {Lstar η : ℝ} (hw : WidthFn w Lstar) :
    TwoIntervalBound w η ↔ NormalizedBound w η := by
  obtain ⟨T,hT⟩ := eventually_small_width hw
  constructor
  · rintro ⟨L₀,hL₀⟩
    refine ⟨max T L₀, fun L hL f g hfg => ?_⟩
    obtain ⟨hp,hs⟩ := hT L ((le_max_left _ _).trans hL)
    exact (pair_normalization hp hs hfg).mpr (hL₀ L ((le_max_right _ _).trans hL) f g hfg)
  · rintro ⟨L₀,hL₀⟩
    refine ⟨max T L₀, fun L hL f g hfg => ?_⟩
    obtain ⟨hp,hs⟩ := hT L ((le_max_left _ _).trans hL)
    exact (pair_normalization hp hs hfg).mp (hL₀ L ((le_max_right _ _).trans hL) f g hfg)

/-- The normalized criterion, with short-support positivity discharged. -/
theorem RH_iff_normalized {w : ℝ → ℝ} {Lstar : ℝ} (hw : WidthFn w Lstar) :
    RiemannHypothesis ↔ NormalizedBound w 0 :=
  (RH_iff_twoInterval hw).trans (multiplicative_iff_normalized hw)

theorem RH_iff_normalized_inv : RiemannHypothesis ↔ NormalizedBound (fun L => 1/L) 0 :=
  RH_iff_normalized widthFn_inv

/-- The quantitative strip implication survives normalization. -/
theorem strip_of_normalized {w : ℝ → ℝ} {Lstar η : ℝ} (hw : WidthFn w Lstar)
    (hη : 0 ≤ η) (hB : NormalizedBound w η) :
    ∀ ρ : ℂ, Reduction.IsNontrivialZero ρ → |ρ.re-1/2| ≤ η :=
  abs_re_sub_half_le_of_twoInterval hw hη ((multiplicative_iff_normalized hw).mpr hB)

/-- Off-line zeros force normalized violations arbitrarily far out. -/
theorem normalized_violation_of_offline_zero {w : ℝ → ℝ} {Lstar : ℝ}
    (hw : WidthFn w Lstar) {ρ : ℂ} (hρ : Reduction.IsNontrivialZero ρ)
    {η : ℝ} (hη : 0 ≤ η) (hlt : η < ρ.re-1/2) (L₀ : ℝ) :
    ∃ L, L₀ < L ∧ ∃ f g : ℝ → ℝ, Admissible w L f g ∧
      Real.exp (η*L) < normalizedRatio (cpx f) (cpx g) := by
  obtain ⟨T,hT⟩ := eventually_small_width hw
  obtain ⟨L,hL,f,g,hfg,hbad⟩ := violation_of_offline_zero hw hρ hη hlt (max T (L₀+1))
  obtain ⟨hp,hs⟩ := hT L ((le_max_left _ _).trans hL)
  refine ⟨L, by have := (le_max_right T (L₀+1)).trans hL; linarith, f,g,hfg, ?_⟩
  apply lt_of_not_ge
  intro hn
  have hh := (pair_normalization hp hs hfg).mp hn
  linarith

end FleetDaneshNormalizedCriterion
