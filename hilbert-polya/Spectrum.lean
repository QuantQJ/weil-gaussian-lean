import PrimeOperator
import ZeroDensity

/-!
# The spectrum: resolvent away from the zeros, and simplicity of the eigenvalues
-/

open Complex
open scoped InnerProductSpace ComplexConjugate
open Reduction

namespace HilbertPolya

section Resolvent

variable {ι : Type*} (γ : ι → ℝ)

theorem hasSum_sq (f : H ι) : HasSum (fun x => ‖f x‖ ^ 2) (‖f‖ ^ 2) := by
  have h := lp.hasSum_norm (p := 2) (by norm_num) f
  simpa using h

/-- If `μ` stays at distance `δ > 0` from the values of `γ`, then `T γ - μ` is onto with an
inverse of norm at most `δ⁻¹`. -/
theorem resolvent (μ : ℂ) (δ : ℝ) (hδ : 0 < δ) (hgap : ∀ x, δ ≤ ‖(γ x : ℂ) - μ‖) (g : H ι) :
    ∃ f : (T γ).domain, (T γ f : H ι) - μ • (f : H ι) = g ∧ ‖(f : H ι)‖ ≤ δ⁻¹ * ‖g‖ := by
  have hne : ∀ x, (γ x : ℂ) - μ ≠ 0 := fun x h => by
    have := hgap x
    rw [h, norm_zero] at this
    linarith
  have hb : ∀ x, ‖g x / ((γ x : ℂ) - μ)‖ ≤ δ⁻¹ * ‖g x‖ := fun x => by
    rw [norm_div, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hδ (hgap x)) (norm_nonneg _)
  have hsq : ∀ x, ‖g x / ((γ x : ℂ) - μ)‖ ^ 2 ≤ δ⁻¹ ^ 2 * ‖g x‖ ^ 2 := fun x => by
    have := pow_le_pow_left₀ (norm_nonneg _) (hb x) 2
    rwa [mul_pow] at this
  have hgs : Summable fun x => ‖g x‖ ^ 2 := (hasSum_sq g).summable
  have hfs : Summable fun x => ‖g x / ((γ x : ℂ) - μ)‖ ^ 2 :=
    Summable.of_nonneg_of_le (fun x => by positivity) hsq (hgs.mul_left _)
  have hmem : Memℓp (fun x => g x / ((γ x : ℂ) - μ)) 2 := by
    apply memℓp_gen
    simpa using hfs
  let f0 : H ι := ⟨_, hmem⟩
  have hf0 : ∀ x, f0 x = g x / ((γ x : ℂ) - μ) := fun x => rfl
  have hdom : f0 ∈ (T γ).domain := by
    show Memℓp (fun x => (γ x : ℂ) * f0 x) 2
    have h := lp.memℓp (g + μ • f0)
    convert h using 1
    funext x
    show (γ x : ℂ) * f0 x = g x + μ * f0 x
    rw [hf0]
    field_simp [hne x]
    ring
  refine ⟨⟨f0, hdom⟩, ?_, ?_⟩
  · ext x
    show (γ x : ℂ) * f0 x - μ * f0 x = g x
    rw [hf0]
    field_simp [hne x]
  · have h1 := hasSum_sq f0
    have h2 := hasSum_sq g
    have hle : ‖f0‖ ^ 2 ≤ δ⁻¹ ^ 2 * ‖g‖ ^ 2 := by
      rw [← h1.tsum_eq, ← h2.tsum_eq, ← tsum_mul_left]
      exact hfs.tsum_le_tsum hsq (hgs.mul_left _)
    have h3 : ‖f0‖ ^ 2 ≤ (δ⁻¹ * ‖g‖) ^ 2 := by rwa [mul_pow]
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp h3

end Resolvent

theorem hZ_eq_im (ρ : Z) : hZ ρ = ρ.1.im := by
  have h := hZ_cast ρ
  unfold ordinate at h
  have h2 : ρ.1 = 1 / 2 + I * (hZ ρ : ℂ) := by
    rw [h]
    linear_combination (ρ.1 - 1 / 2) * I_mul_I
  have h3 := congrArg Complex.im h2
  simpa using h3.symm

/-- A point that is not a zero height is at positive distance from all of them. -/
theorem exists_gap (μ : ℂ) (hμ : ∀ ρ : Z, (hZ ρ : ℂ) ≠ μ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ρ : Z, δ ≤ ‖(hZ ρ : ℂ) - μ‖ := by
  classical
  have hfin : {ρ : Z | |hZ ρ - μ.re| ≤ 1}.Finite := by
    have h := ZeroDensity.finite_zeros_near_height μ.re
    have h2 := h.preimage (f := (Subtype.val : Z → ℂ)) Subtype.val_injective.injOn
    refine h2.subset ?_
    intro ρ hρ
    exact ⟨ρ.2, by rw [← hZ_eq_im]; exact hρ⟩
  have hfar : ∀ ρ : Z, ¬ (|hZ ρ - μ.re| ≤ 1) → 1 ≤ ‖(hZ ρ : ℂ) - μ‖ := fun ρ h => by
    have h1 : |hZ ρ - μ.re| ≤ ‖(hZ ρ : ℂ) - μ‖ := by
      have := Complex.abs_re_le_norm ((hZ ρ : ℂ) - μ)
      simpa using this
    linarith [not_le.mp h]
  by_cases hne : hfin.toFinset.Nonempty
  · obtain ⟨ρ0, -, hmin⟩ := hfin.toFinset.exists_min_image (fun ρ => ‖(hZ ρ : ℂ) - μ‖) hne
    refine ⟨min 1 ‖(hZ ρ0 : ℂ) - μ‖,
      lt_min one_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hμ ρ0))), fun ρ => ?_⟩
    by_cases h : |hZ ρ - μ.re| ≤ 1
    · exact (min_le_right _ _).trans (hmin ρ (hfin.mem_toFinset.mpr h))
    · exact (min_le_left _ _).trans (hfar ρ h)
  · exact ⟨1, one_pos, fun ρ => hfar ρ (fun h => hne ⟨ρ, hfin.mem_toFinset.mpr h⟩)⟩

theorem hZ_ne_of_not_zero (μ : ℂ) (hμ : ¬ IsNontrivialZero (1 / 2 + I * μ)) (ρ : Z) :
    (hZ ρ : ℂ) ≠ μ := by
  classical
  intro h
  exact hμ ((eigenvalue_iff_Z μ).mp ((eigenvalue_iff hZ μ).mpr ⟨ρ, h⟩))

/-- **Resolvent on `ℓ²(Z)`.** Away from the zeros, `T hZ - μ` has a bounded inverse. -/
theorem resolvent_Z (μ : ℂ) (hμ : ¬ IsNontrivialZero (1 / 2 + I * μ)) :
    ∃ C : ℝ, ∀ g : H Z, ∃ f : (T hZ).domain,
      (T hZ f : H Z) - μ • (f : H Z) = g ∧ ‖(f : H Z)‖ ≤ C * ‖g‖ := by
  obtain ⟨δ, hδ, hgap⟩ := exists_gap μ (hZ_ne_of_not_zero μ hμ)
  exact ⟨δ⁻¹, fun g => resolvent hZ μ δ hδ hgap g⟩

/-- **Simplicity on `ℓ²(Z)`.** Two eigenvectors for the same eigenvalue are proportional. -/
theorem eigenspace_one (μ : ℂ) (f g : (T hZ).domain) (hf : (f : H Z) ≠ 0)
    (hef : (T hZ f : H Z) = μ • (f : H Z)) (heg : (T hZ g : H Z) = μ • (g : H Z)) :
    ∃ c : ℂ, (g : H Z) = c • (f : H Z) := by
  obtain ⟨ρ0, h0⟩ : ∃ ρ0, (f : H Z) ρ0 ≠ 0 := by
    by_contra hcon
    simp only [not_exists, not_not] at hcon
    exact hf (by ext ρ; simpa using hcon ρ)
  have hμ : (hZ ρ0 : ℂ) = μ := by
    have h1 : (hZ ρ0 : ℂ) * (f : H Z) ρ0 = μ * (f : H Z) ρ0 :=
      congrArg (fun k : H Z => k ρ0) hef
    exact mul_right_cancel₀ h0 h1
  rw [← hμ] at hef heg
  refine ⟨(g : H Z) ρ0 / (f : H Z) ρ0, ?_⟩
  ext ρ
  show (g : H Z) ρ = (g : H Z) ρ0 / (f : H Z) ρ0 * (f : H Z) ρ
  by_cases h : ρ = ρ0
  · subst h
    field_simp
  · rw [eigenvector_single f ρ0 hef ρ h, eigenvector_single g ρ0 heg ρ h]
    simp

/-! ## On the Hilbert space of the primes -/

theorem primeOperator_eq (f : primeOperator.domain) :
    equivZ (primeOperator f : HP) = T hZ ⟨equivZ f, f.2⟩ := equivZ.apply_symm_apply _

/-- **Resolvent.** If `1/2 + iμ` is not a zero of `ζ`, then `primeOperator - μ` has a bounded
inverse: `μ` is not in the spectrum. -/
theorem primeOperator_resolvent (μ : ℂ) (hμ : ¬ IsNontrivialZero (1 / 2 + I * μ)) :
    ∃ C : ℝ, ∀ g : HP, ∃ f : primeOperator.domain,
      (primeOperator f : HP) - μ • (f : HP) = g ∧ ‖(f : HP)‖ ≤ C * ‖g‖ := by
  obtain ⟨C, hC⟩ := resolvent_Z μ hμ
  refine ⟨C, fun g => ?_⟩
  obtain ⟨f, hf, hn⟩ := hC (equivZ g)
  have hm : equivZ.symm (f : H Z) ∈ primeOperator.domain := by
    show equivZ (equivZ.symm (f : H Z)) ∈ (T hZ).domain
    rw [equivZ.apply_symm_apply]
    exact f.2
  refine ⟨⟨equivZ.symm (f : H Z), hm⟩, ?_, ?_⟩
  · apply equivZ.injective
    have h2 : (⟨equivZ (equivZ.symm (f : H Z)), hm⟩ : (T hZ).domain) = f :=
      Subtype.ext (equivZ.apply_symm_apply _)
    rw [map_sub, map_smul, primeOperator_eq]
    show (T hZ ⟨equivZ (equivZ.symm (f : H Z)), hm⟩ : H Z) - μ • equivZ (equivZ.symm (f : H Z)) = _
    rw [h2, equivZ.apply_symm_apply]
    exact hf
  · show ‖equivZ.symm (f : H Z)‖ ≤ C * ‖g‖
    rw [equivZ.symm.norm_map, ← equivZ.norm_map g]
    exact hn

/-- **Simplicity.** Two eigenvectors of `primeOperator` for the same eigenvalue are proportional. -/
theorem primeOperator_eigenspace_one (μ : ℂ) (f g : primeOperator.domain) (hf : (f : HP) ≠ 0)
    (hef : (primeOperator f : HP) = μ • (f : HP)) (heg : (primeOperator g : HP) = μ • (g : HP)) :
    ∃ c : ℂ, (g : HP) = c • (f : HP) := by
  have tr : ∀ k : primeOperator.domain, (primeOperator k : HP) = μ • (k : HP) →
      (T hZ ⟨equivZ k, k.2⟩ : H Z) = μ • equivZ (k : HP) := fun k hk => by
    rw [← primeOperator_eq, hk, map_smul]
  obtain ⟨c, hc⟩ := eigenspace_one μ ⟨equivZ f, f.2⟩ ⟨equivZ g, g.2⟩
    (fun h => hf (by simpa using congrArg equivZ.symm h)) (tr f hef) (tr g heg)
  refine ⟨c, equivZ.injective ?_⟩
  rw [map_smul]
  exact hc

end HilbertPolya

#print axioms HilbertPolya.primeOperator_resolvent
#print axioms HilbertPolya.primeOperator_eigenspace_one
