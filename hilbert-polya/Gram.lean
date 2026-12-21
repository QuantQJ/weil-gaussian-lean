import Simple

/-!
# The inner product from the prime side, and the operator on test functions
-/

open Complex MeasureTheory
open scoped ContDiff InnerProductSpace ComplexConjugate
open Reduction ZeroSumLimit FleetWeilCriterion PrincipalPartDischarge

namespace HilbertPolya

/-- Complex conjugation on the zeros. -/
noncomputable def conjZ : Z ≃ Z where
  toFun ρ := ⟨conj ρ.1, ZetaConj.isNontrivialZero_conj ρ.2⟩
  invFun ρ := ⟨conj ρ.1, ZetaConj.isNontrivialZero_conj ρ.2⟩
  left_inv ρ := Subtype.ext (Complex.conj_conj _)
  right_inv ρ := Subtype.ext (Complex.conj_conj _)

theorem hZ_conjZ (ρ : Z) : hZ (conjZ ρ) = -hZ ρ := by
  unfold hZ
  have h : ordinate (conjZ ρ).1 = -conj (ordinate ρ.1) := by
    unfold ordinate
    show -I * (conj ρ.1 - 1 / 2) = _
    simp only [map_mul, map_neg, map_sub, Complex.conj_I, map_div₀, map_one, Complex.conj_ofNat]
    ring
  rw [h]
  simp

theorem mZ_conjZ (ρ : Z) : mZ (conjZ ρ) = mZ ρ := zetaOrder_conj ρ.2

theorem specZ_conjZ (g : ℝ → ℝ) (ρ : Z) : specZ g (conjZ ρ) = conj (specZ g ρ) := by
  unfold specZ
  rw [mZ_conjZ, hZ_conjZ]
  push_cast
  rw [ft_conj]
  simp [Complex.conj_ofReal]

theorem inner_U_im (a b : TF) : (⟪U a, U b⟫_ℂ).im = 0 := by
  have h1 : ⟪U a, U b⟫_ℂ = ∑' ρ : Z, ⟪specZ a.f ρ, specZ b.f ρ⟫_ℂ := lp.inner_eq_tsum _ _
  have h2 : conj (∑' ρ : Z, ⟪specZ a.f ρ, specZ b.f ρ⟫_ℂ)
      = ∑' ρ : Z, ⟪specZ a.f ρ, specZ b.f ρ⟫_ℂ := by
    rw [Complex.conj_tsum]
    conv_rhs => rw [← conjZ.tsum_eq (fun ρ => ⟪specZ a.f ρ, specZ b.f ρ⟫_ℂ)]
    congr 1
    funext ρ
    rw [specZ_conjZ, specZ_conjZ, RCLike.inner_apply, RCLike.inner_apply]
    simp [mul_comm]
  rw [h1]
  exact Complex.conj_eq_iff_im.mp h2

/-- **The inner product is the polarization of the prime-side form.** -/
theorem inner_U (a b : TF) :
    ⟪U a, U b⟫_ℂ = ((((a.add b).Q - a.Q - b.Q) / 2 : ℝ) : ℂ) := by
  have hre : (⟪U a, U b⟫_ℂ).re = ((a.add b).Q - a.Q - b.Q) / 2 := by
    have h := norm_add_sq (𝕜 := ℂ) (U a) (U b)
    rw [← U_add, norm_sq_U, norm_sq_U, norm_sq_U] at h
    simp only [RCLike.re_to_complex] at h
    linarith
  apply Complex.ext
  · simpa using hre
  · simpa using inner_U_im a b

/-! ## The operator on test functions -/

theorem hZ_mul_specZ (a : TF) (ρ : Z) : (hZ ρ : ℂ) * specZ a.f ρ = I * specZ a.deriv.f ρ := by
  show _ = I * specZ (deriv a.f) ρ
  unfold specZ
  rw [ft_deriv a.smooth a.cpt]
  have h : I * ((Real.sqrt (mZ ρ) : ℂ) * (-I * (hZ ρ : ℂ) * ft a.f (hZ ρ)))
      = -(I * I) * ((hZ ρ : ℂ) * ((Real.sqrt (mZ ρ) : ℂ) * ft a.f (hZ ρ))) := by ring
  rw [h, I_mul_I]
  ring

theorem U_mem (a : TF) : U a ∈ (T hZ).domain := by
  show Memℓp (fun ρ => (hZ ρ : ℂ) * specZ a.f ρ) 2
  have h := (memℓp_specZ a.deriv).const_smul I
  convert h using 1
  funext ρ
  rw [hZ_mul_specZ]
  rfl

/-- **On test functions the operator is `a ↦ i·a'`.** -/
theorem T_U (a : TF) : (T hZ ⟨U a, U_mem a⟩ : H Z) = I • U a.deriv := by
  ext ρ
  exact hZ_mul_specZ a ρ

theorem U_shift (a : TF) (s : ℝ) (ρ : Z) :
    (U (a.shift s) : H Z) ρ = exp (I * (hZ ρ : ℂ) * s) * (U a : H Z) ρ := by
  show specZ (shift a.f s) ρ = _ * specZ a.f ρ
  unfold specZ
  rw [ft_shift]
  ring

end HilbertPolya

#print axioms HilbertPolya.inner_U
#print axioms HilbertPolya.T_U
