import FleetDaneshCriterion

/-!
# Complex decomposition of Danesh's form

Functional-equation symmetry of the completed zeta function preserves zero
multiplicities. Reindexing by that reflection proves symmetry on real tests,
so the mixed term in the sesquilinear expansion cancels unconditionally.
-/
noncomputable section
open Complex MeasureTheory Filter Topology
open scoped ContDiff
namespace FleetDaneshCriterion

lemma completed_order_eq_zeta {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    analyticOrderAt completedRiemannZeta s = analyticOrderAt riemannZeta s := by
  have hs0 : s ≠ 0 := by intro h; simp [h] at hs
  have hc : AnalyticAt ℂ completedRiemannZeta s := by
    have he : completedRiemannZeta = fun z => completedRiemannZeta₀ z - 1 / z - 1 / (1 - z) :=
      funext completedRiemannZeta_eq
    rw [he]
    exact ((differentiable_completedZeta₀.analyticAt s).sub
      (analyticAt_const.div analyticAt_id hs0)).sub
      (analyticAt_const.div (analyticAt_const.sub analyticAt_id) (sub_ne_zero.mpr hs1.symm))
  have hi := differentiable_Gammaℝ_inv.analyticAt s
  have he : riemannZeta =ᶠ[𝓝 s] (fun z => completedRiemannZeta z * (Gammaℝ z)⁻¹) := by
    filter_upwards [eventually_ne_nhds hs0] with z hz
    rw [riemannZeta_def_of_ne_zero hz, div_eq_mul_inv]
  rw [analyticOrderAt_congr he]
  change analyticOrderAt completedRiemannZeta s =
    analyticOrderAt (completedRiemannZeta * (fun z => (Gammaℝ z)⁻¹)) s
  rw [analyticOrderAt_mul hc hi,
    hi.analyticOrderAt_eq_zero.mpr (inv_ne_zero (Gammaℝ_ne_zero_of_re_pos hs)), add_zero]

/-- Functional-equation reflection preserves zero multiplicities. -/
lemma zetaOrder_one_sub {ρ : ℂ} (hρ : Reduction.IsNontrivialZero ρ) :
    PrincipalPartDischarge.zetaOrder (1 - ρ) = PrincipalPartDischarge.zetaOrder ρ := by
  have hr := ZeroSymmetry.isNontrivialZero_one_sub hρ
  have hc : analyticOrderAt completedRiemannZeta (1 - ρ) =
      analyticOrderAt completedRiemannZeta ρ := by
    have hh := analyticOrderAt_comp_of_deriv_ne_zero
      (f := completedRiemannZeta) (g := fun z : ℂ => 1 - z) (z₀ := ρ)
      (by fun_prop) (by simp)
    have he : completedRiemannZeta ∘ (fun z : ℂ => 1 - z) = completedRiemannZeta :=
      funext completedRiemannZeta_one_sub
    rw [he] at hh
    exact hh.symm
  rw [completed_order_eq_zeta (ZetaStrip.re_pos_of_isNontrivialZero hr) hr.2.2,
    completed_order_eq_zeta (ZetaStrip.re_pos_of_isNontrivialZero hρ) hρ.2.2] at hc
  simp only [PrincipalPartDischarge.zetaOrder, dif_neg hr.2.2, dif_neg hρ.2.2]
  exact congrArg ENat.toNat hc

def reflectedIndex (x : ZeroSumLimit.Index) : ZeroSumLimit.Index :=
  ⟨⟨1 - x.1.val, ZeroSymmetry.isNontrivialZero_one_sub x.1.2⟩,
    ⟨x.2.val, by
      rw [zetaOrder_one_sub x.1.2]
      exact x.2.isLt⟩⟩

lemma reflectedIndex_involutive : Function.Involutive reflectedIndex := by
  intro x
  apply Sigma.ext
  · apply Subtype.ext
    simp [reflectedIndex]
  · apply (Fin.heq_ext_iff (by simp [reflectedIndex])).mpr
    rfl

def reflectionEquiv : ZeroSumLimit.Index ≃ ZeroSumLimit.Index :=
  reflectedIndex_involutive.toPerm reflectedIndex

lemma zc_reflection (x : ZeroSumLimit.Index) : zc (reflectionEquiv x) = -zc x := by
  change 1 - ZeroSumLimit.canonical x - 1 / 2 = -(ZeroSumLimit.canonical x - 1 / 2)
  ring

lemma H_conj_cpx (g : ℝ → ℝ) (z : ℂ) :
    (starRingEnd ℂ) (H (cpx g) (-(starRingEnd ℂ) z)) = H (cpx g) (-z) := by
  unfold H cpx
  rw [← integral_conj]
  apply integral_congr_ae
  filter_upwards [] with x
  simp only [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_neg,
    RingHomCompTriple.comp_apply, RingHom.id_apply]

/-- Reflection of the zeros proves symmetry of the real-test form unconditionally. -/
theorem B_cpx_symm (u v : ℝ → ℝ) : B (cpx u) (cpx v) = B (cpx v) (cpx u) := by
  unfold B
  rw [← reflectionEquiv.tsum_eq (term (cpx u) (cpx v))]
  apply tsum_congr
  intro x
  unfold term
  rw [H_conj_cpx, H_conj_cpx, zc_reflection, neg_neg, mul_comm]

lemma H_add_I_mul {u v : ℝ → ℂ}
    (hu : ∀ z : ℂ, Integrable (fun x : ℝ => u x * cexp (z * x)))
    (hv : ∀ z : ℂ, Integrable (fun x : ℝ => v x * cexp (z * x))) (z : ℂ) :
    H (fun x => u x + I * v x) z = H u z + I * H v z := by
  unfold H
  simp_rw [add_mul, mul_assoc]
  rw [integral_add (hu z) ((hv z).const_mul I), integral_const_mul]

/-- Exact expansion, including the antisymmetric mixed term. -/
theorem Q_add_I_mul {u v : ℝ → ℂ}
    (hu : ∀ z : ℂ, Integrable (fun x : ℝ => u x * cexp (z * x)))
    (hv : ∀ z : ℂ, Integrable (fun x : ℝ => v x * cexp (z * x)))
    (huu : Summable (term u u)) (hvv : Summable (term v v))
    (huv : Summable (term u v)) (hvu : Summable (term v u)) :
    Q (fun x => u x + I * v x) = Q u + Q v + I * (B v u - B u v) := by
  have ht : ∀ x, term (fun x => u x + I * v x) (fun x => u x + I * v x) x =
      term u u x + term v v x + I * (term v u x - term u v x) := by
    intro x
    unfold term
    rw [H_add_I_mul hu hv, H_add_I_mul hu hv]
    simp only [map_add, map_mul, Complex.conj_I]
    ring_nf
    simp [Complex.I_sq]
  unfold Q B
  simp_rw [ht]
  rw [Summable.tsum_add (huu.add hvv) ((hvu.sub huv).mul_left I),
    Summable.tsum_add huu hvv, tsum_mul_left, Summable.tsum_sub hvu huv]

/-- Cancellation is valid once the mixed form is known to be symmetric. -/
theorem Q_add_I_mul_of_B_symmetric {u v : ℝ → ℂ}
    (hu : ∀ z : ℂ, Integrable (fun x : ℝ => u x * cexp (z * x)))
    (hv : ∀ z : ℂ, Integrable (fun x : ℝ => v x * cexp (z * x)))
    (huu : Summable (term u u)) (hvv : Summable (term v v))
    (huv : Summable (term u v)) (hvu : Summable (term v u))
    (hsymm : B v u = B u v) :
    Q (fun x => u x + I * v x) = Q u + Q v := by
  rw [Q_add_I_mul hu hv huu hvv huv hvu, hsymm, sub_self, mul_zero, add_zero]

/-- Smooth compact real tests satisfy all convergence hypotheses of the expansion. -/
theorem Q_cpx_add_I_mul {u v : ℝ → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    (hsu : ∀ x, a ≤ |x| → u x = 0) (hsv : ∀ x, a ≤ |x| → v x = 0) :
    Q (fun x => (u x : ℂ) + I * (v x : ℂ)) =
      Q (cpx u) + Q (cpx v) + I * (B (cpx v) (cpx u) - B (cpx u) (cpx v)) := by
  obtain ⟨Ku, hKu⟩ := decay_of_contDiff (hu.of_le (by exact_mod_cast le_top)) ha hsu
  obtain ⟨Kv, hKv⟩ := decay_of_contDiff (hv.of_le (by exact_mod_cast le_top)) ha hsv
  exact Q_add_I_mul (integrable_cpx_mul_exp hu.continuous hsu)
    (integrable_cpx_mul_exp hv.continuous hsv) (summable_term hKu hKu)
    (summable_term hKv hKv) (summable_term hKu hKv) (summable_term hKv hKu)

/-- The energy of a complex test is the sum of the energies of its real and
imaginary components. No Riemann hypothesis is used. -/
theorem Q_complex_decomposition {u v : ℝ → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    (hsu : ∀ x, a ≤ |x| → u x = 0) (hsv : ∀ x, a ≤ |x| → v x = 0) :
    Q (fun x => (u x : ℂ) + I * (v x : ℂ)) = Q (cpx u) + Q (cpx v) := by
  rw [Q_cpx_add_I_mul ha hu hv hsu hsv, B_cpx_symm v u,
    sub_self, mul_zero, add_zero]

end FleetDaneshCriterion
