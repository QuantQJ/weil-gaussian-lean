import Prime

/-!
# The Hilbert space of the primes

`B a b = (Q(a + b) − Q(a) − Q(b)) / 2` is defined from the Weil functional alone. It gives a
positive semidefinite Hermitian form `ip` on complex test functions; `HP` is the completion.
`equivZ : HP ≃ₗᵢ[ℂ] ℓ²(Z)` is a unitary map onto `ℓ²` over the zeros.
-/

open Complex MeasureTheory
open scoped ContDiff InnerProductSpace ComplexConjugate
open Reduction FleetWeilCriterion

namespace HilbertPolya

/-- The symmetric bilinear form of the primes on real test functions. -/
noncomputable def B (a b : TF) : ℝ := ((a.add b).Q - a.Q - b.Q) / 2

theorem inner_U' (a b : TF) : ⟪U a, U b⟫_ℂ = (B a b : ℂ) := inner_U a b

/-- The Hermitian form of the primes on complex test functions. -/
noncomputable def ip (F G : E) : ℂ :=
  ((B (parts F).1 (parts G).1 + B (parts F).2 (parts G).2 : ℝ) : ℂ)
    + I * ((B (parts F).1 (parts G).2 - B (parts F).2 (parts G).1 : ℝ) : ℂ)

theorem ip_eq (F G : E) : ip F G = ⟪Uc F, Uc G⟫_ℂ := by
  unfold ip Uc
  rw [inner_add_left, inner_add_right, inner_add_right, inner_smul_left, inner_smul_left,
    inner_smul_right, inner_smul_right, inner_U', inner_U', inner_U', inner_U', Complex.conj_I]
  push_cast
  linear_combination ((B (parts F).2 (parts G).2 : ℂ)) * I_mul_I

/-- Complex test functions, as a type that carries the form of the primes. -/
def PreH : Type := E

noncomputable instance : AddCommGroup PreH := inferInstanceAs (AddCommGroup E)
noncomputable instance : Module ℂ PreH := inferInstanceAs (Module ℂ E)

/-- The underlying complex test function. -/
def toE (x : PreH) : E := x

theorem toE_add (x y : PreH) : toE (x + y) = toE x + toE y := rfl
theorem toE_smul (r : ℂ) (x : PreH) : toE (r • x) = r • toE x := rfl

/-- The form of the primes is a positive semidefinite Hermitian form. -/
noncomputable def core : PreInnerProductSpace.Core ℂ PreH where
  inner := fun x y => ip (toE x) (toE y)
  conj_inner_symm x y := by
    show conj (ip (toE y) (toE x)) = ip (toE x) (toE y)
    rw [ip_eq, ip_eq]
    exact inner_conj_symm _ _
  re_inner_nonneg x := by
    show 0 ≤ RCLike.re (ip (toE x) (toE x))
    rw [ip_eq]
    exact inner_self_nonneg
  add_left x y z := by
    show ip (toE (x + y)) (toE z) = ip (toE x) (toE z) + ip (toE y) (toE z)
    rw [toE_add, ip_eq, ip_eq, ip_eq, Uc_add, inner_add_left]
  smul_left x y r := by
    show ip (toE (r • x)) (toE y) = conj r * ip (toE x) (toE y)
    rw [toE_smul, ip_eq, ip_eq, Uc_smul, inner_smul_left]

noncomputable instance : SeminormedAddCommGroup PreH :=
  @InnerProductSpace.Core.toSeminormedAddCommGroup ℂ PreH _ _ _ core

noncomputable instance : InnerProductSpace ℂ PreH := InnerProductSpace.ofCore core

theorem inner_PreH (x y : PreH) : ⟪x, y⟫_ℂ = ip (toE x) (toE y) := rfl

/-- The map to `ℓ²(Z)` on `PreH`. -/
noncomputable def UcL' : PreH →ₗ[ℂ] H Z where
  toFun := fun x => Uc (toE x)
  map_add' := fun x y => Uc_add (toE x) (toE y)
  map_smul' := fun c x => Uc_smul c (toE x)

/-- The map to `ℓ²(Z)` as a linear isometry. -/
noncomputable def UcI : PreH →ₗᵢ[ℂ] H Z :=
  LinearMap.isometryOfInner UcL' (fun x y => (ip_eq (toE x) (toE y)).symm)

/-- **The Hilbert space of the primes**: the completion of the test functions. -/
abbrev HP : Type := UniformSpace.Completion PreH

/-- The isometry from the Hilbert space of the primes to `ℓ²(Z)`. -/
noncomputable def toZ : HP →ₗᵢ[ℂ] H Z :=
  LinearMap.extendOfIsometry (UcI.toLinearMap)
    (e := (UniformSpace.Completion.toComplₗᵢ : PreH →ₗᵢ[ℂ] HP).toLinearMap)
    UniformSpace.Completion.denseRange_coe
    (fun x => by
      show ‖UcI x‖ = ‖(x : HP)‖
      rw [UniformSpace.Completion.norm_coe]
      exact UcI.norm_map x)

theorem toZ_coe (x : PreH) : toZ (x : HP) = Uc (toE x) :=
  LinearMap.extendOfIsometry_eq (UcI.toLinearMap)
    (e := (UniformSpace.Completion.toComplₗᵢ : PreH →ₗᵢ[ℂ] HP).toLinearMap)
    UniformSpace.Completion.denseRange_coe _ x

/-- A real test function as a complex test function. -/
def ofTF (a : TF) : PreH := ⟨fun u => (a.f u : ℂ), a, TF.zero, fun u => by simp [TF.zero]⟩

theorem Uc_ofTF (a : TF) : Uc (toE (ofTF a)) = U a := by
  rw [Uc_eq (toE (ofTF a)) a TF.zero (fun u => by simp [ofTF, toE, TF.zero]), U_zero]
  simp

theorem toZ_surjective : Function.Surjective toZ := by
  have hsub : ((Submodule.span ℂ (Set.range U) : Submodule ℂ (H Z)) : Set (H Z))
      ⊆ (LinearMap.range toZ.toLinearMap : Set (H Z)) := by
    have : Submodule.span ℂ (Set.range U) ≤ LinearMap.range toZ.toLinearMap :=
      Submodule.span_le.mpr (by
        rintro _ ⟨a, rfl⟩
        exact ⟨(ofTF a : HP), by
          show toZ (ofTF a : HP) = U a
          rw [toZ_coe, Uc_ofTF]⟩)
    exact this
  have hdense : Dense (Set.range toZ) := by
    refine dense_span_U.mono ?_
    intro x hx
    obtain ⟨y, hy⟩ := hsub hx
    exact ⟨y, hy⟩
  have hclosed : IsClosed (Set.range toZ) :=
    (toZ.isometry.isUniformInducing.isComplete_range).isClosed
  have h : Set.range toZ = Set.univ := by
    rw [← hclosed.closure_eq]
    exact hdense.closure_eq
  exact Set.range_eq_univ.mp h

/-- **The Hilbert space of the primes is `ℓ²` over the zeros.** -/
noncomputable def equivZ : HP ≃ₗᵢ[ℂ] H Z := LinearIsometryEquiv.ofSurjective toZ toZ_surjective

theorem equivZ_coe (x : PreH) : equivZ (x : HP) = Uc (toE x) := toZ_coe x

end HilbertPolya

#print axioms HilbertPolya.core
#print axioms HilbertPolya.equivZ
