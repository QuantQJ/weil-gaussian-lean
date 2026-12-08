import FleetDaneshPositiveInterval
import FleetDaneshComplexDecomposition

/-! Complex-valued short-support positivity and normalization. No RH hypothesis. -/
noncomputable section
open Complex MeasureTheory Set
open scoped ContDiff
namespace FleetDaneshComplexPositive
open FleetDaneshCriterion FleetDaneshPositiveInterval

lemma real_short_nonneg {f : ℝ → ℝ} {a d : ℝ}
    (hf : ContDiff ℝ ∞ f) (hd : 0 < d) (hdT : d ≤ threshold)
    (hs : ∀ x, f x ≠ 0 → x ∈ Set.Icc a (a+d)) :
    0 ≤ (Q (cpx f)).re ∧ (Q (cpx f)).im = 0 := by
  by_cases hz : f = 0
  · subst f
    simp [Q, B, term, H, cpx]
  · obtain ⟨hp,hr⟩ := short_support_positive hf hz hd hdT hs
    exact ⟨hp.le,hr⟩

lemma Q_eq_re_add_im {f : ℝ → ℂ} {a d : ℝ} (hf : ContDiff ℝ ∞ f)
    (hs : ∀ x, f x ≠ 0 → x ∈ Set.Icc a (a+d)) :
    Q f = Q (cpx (fun x => (f x).re)) + Q (cpx (fun x => (f x).im)) := by
  have hr : ContDiff ℝ ∞ (fun x => (f x).re) := Complex.reCLM.contDiff.comp hf
  have hi : ContDiff ℝ ∞ (fun x => (f x).im) := Complex.imCLM.contDiff.comp hf
  let R := |a|+|a+d|+1
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hvan : ∀ x, R ≤ |x| → f x = 0 := by
    intro x hx
    by_contra hn
    have hh := hs x hn
    have hb : |x| ≤ |a|+|a+d| := by
      rw [abs_le]
      constructor <;> linarith [hh.1, hh.2, le_abs_self a, neg_abs_le a, le_abs_self (a+d), abs_nonneg a, abs_nonneg (a+d)]
    dsimp [R] at hx
    linarith
  have h := Q_complex_decomposition hR hr hi
    (fun x hx => by rw [hvan x hx]; rfl) (fun x hx => by rw [hvan x hx]; rfl)
  have he : (fun x => ((f x).re : ℂ) + I*((f x).im : ℂ)) = f := by
    funext x
    apply Complex.ext <;> simp
  rwa [he] at h

/-- Nonzero smooth complex tests on sufficiently short intervals have real positive energy. -/
theorem short_support_positive_complex {f : ℝ → ℂ} {a d : ℝ}
    (hf : ContDiff ℝ ∞ f) (hne : f ≠ 0) (hd : 0 < d) (hdT : d ≤ threshold)
    (hs : ∀ x, f x ≠ 0 → x ∈ Set.Icc a (a+d)) :
    0 < (Q f).re ∧ (Q f).im = 0 := by
  have hr : ContDiff ℝ ∞ (fun x => (f x).re) := Complex.reCLM.contDiff.comp hf
  have hi : ContDiff ℝ ∞ (fun x => (f x).im) := Complex.imCLM.contDiff.comp hf
  have hrs : ∀ x, (f x).re ≠ 0 → x ∈ Set.Icc a (a+d) := by
    intro x hx; apply hs x; intro hz; exact hx (by simp [hz])
  have his : ∀ x, (f x).im ≠ 0 → x ∈ Set.Icc a (a+d) := by
    intro x hx; apply hs x; intro hz; exact hx (by simp [hz])
  obtain ⟨hrn,hrr⟩ := real_short_nonneg hr hd hdT hrs
  obtain ⟨hin,hir⟩ := real_short_nonneg hi hd hdT his
  have he := Q_eq_re_add_im hf hs
  constructor
  · rw [he, Complex.add_re]
    by_cases hz : (fun x => (f x).re) = 0
    · have hn : (fun x => (f x).im) ≠ 0 := by
        intro hz'
        apply hne
        funext x
        apply Complex.ext
        · exact congrFun hz x
        · exact congrFun hz' x
      have hp := (short_support_positive hi hn hd hdT his).1
      linarith
    · have hp := (short_support_positive hr hz hd hdT hrs).1
      linarith
  · rw [he, Complex.add_im, hrr, hir, add_zero]

/-- On short complex tests, normalization is justified without assuming diagonal positivity. -/
theorem normalized_iff_multiplicative_complex {f g : ℝ → ℂ} {a b d e η L : ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hf0 : f ≠ 0) (hg0 : g ≠ 0)
    (hd : 0 < d) (he : 0 < e) (hdT : d ≤ threshold) (heT : e ≤ threshold)
    (hfs : ∀ x, f x ≠ 0 → x ∈ Set.Icc a (a+d))
    (hgs : ∀ x, g x ≠ 0 → x ∈ Set.Icc b (b+e)) :
    normalizedRatio f g ≤ Real.exp (η*L) ↔
      ‖B f g‖^2 ≤ Real.exp (2*η*L)*(‖Q f‖*‖Q g‖) := by
  obtain ⟨hfp,hfr⟩ := short_support_positive_complex hf hf0 hd hdT hfs
  obtain ⟨hgp,hgr⟩ := short_support_positive_complex hg hg0 he heT hgs
  exact normalized_le_exp_iff hfr hgr hfp hgp

end FleetDaneshComplexPositive
