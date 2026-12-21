import Space
import Transport

/-!
# The operator on the Hilbert space of the primes

`HP` is the completion of the complex test functions under the Hermitian form of the primes
(`Space.lean`); nothing in its definition refers to the zeros of `ζ`.  `vec a : HP` is the vector of
a real test function `a`.
-/

open Complex
open scoped InnerProductSpace ComplexConjugate
open Reduction

namespace HilbertPolya

/-- The vector of a real test function in the Hilbert space of the primes. -/
noncomputable def vec (a : TF) : HP := ((ofTF a : PreH) : HP)

theorem equivZ_vec (a : TF) : equivZ (vec a) = U a := by
  unfold vec
  rw [equivZ_coe, Uc_ofTF]

/-- The inner product of test functions is the form of the primes. -/
theorem inner_vec (a b : TF) : ⟪vec a, vec b⟫_ℂ = (B a b : ℂ) := by
  rw [← equivZ.inner_map_map, equivZ_vec, equivZ_vec, inner_U']

theorem norm_sq_vec (a : TF) : ‖vec a‖ ^ 2 = a.Q := by
  rw [← equivZ.norm_map, equivZ_vec, norm_sq_U]

theorem dense_span_vec :
    Dense ((Submodule.span ℂ (Set.range vec) : Submodule ℂ HP) : Set HP) := by
  intro x
  have hx := dense_span_U (equivZ x)
  have h2 : equivZ.symm (equivZ x) ∈ closure (equivZ.symm ''
      ((Submodule.span ℂ (Set.range U) : Submodule ℂ (H Z)) : Set (H Z))) :=
    image_closure_subset_closure_image equivZ.symm.continuous ⟨_, hx, rfl⟩
  rw [equivZ.symm_apply_apply] at h2
  refine closure_mono ?_ h2
  rintro _ ⟨y, hy, rfl⟩
  have hle : Submodule.span ℂ (Set.range U)
      ≤ (Submodule.span ℂ (Set.range vec)).comap equivZ.symm.toLinearEquiv.toLinearMap :=
    Submodule.span_le.mpr (by
      rintro _ ⟨a, rfl⟩
      show equivZ.symm (U a) ∈ Submodule.span ℂ (Set.range vec)
      rw [← equivZ_vec a, equivZ.symm_apply_apply]
      exact Submodule.subset_span ⟨a, rfl⟩)
  exact hle hy

/-- **The operator on the Hilbert space of the primes.** -/
noncomputable def primeOperator : HP →ₗ.[ℂ] HP := transport equivZ (T hZ)

theorem primeOperator_isSelfAdjoint : IsSelfAdjoint primeOperator :=
  transport_isSelfAdjoint equivZ (T hZ) (isSelfAdjoint hZ) (dense_domain hZ)

theorem vec_mem (a : TF) : vec a ∈ primeOperator.domain := by
  show equivZ (vec a) ∈ (T hZ).domain
  rw [equivZ_vec]
  exact U_mem a

/-- On test functions the operator is `a ↦ i·a'`. -/
theorem primeOperator_vec (a : TF) :
    (primeOperator ⟨vec a, vec_mem a⟩ : HP) = I • vec a.deriv := by
  show equivZ.symm (T hZ ⟨equivZ (vec a), vec_mem a⟩) = _
  have h : (⟨equivZ (vec a), vec_mem a⟩ : (T hZ).domain) = ⟨U a, U_mem a⟩ :=
    Subtype.ext (equivZ_vec a)
  rw [h, T_U, map_smul, ← equivZ_vec a.deriv, equivZ.symm_apply_apply]

/-- **The eigenvalues are the zeros of `ζ`.** -/
theorem primeOperator_eigenvalue_iff (μ : ℂ) :
    (∃ f : primeOperator.domain, (f : HP) ≠ 0 ∧ (primeOperator f : HP) = μ • (f : HP))
      ↔ IsNontrivialZero (1 / 2 + I * μ) := by
  rw [← eigenvalue_iff_Z]
  constructor
  · rintro ⟨f, hf, he⟩
    refine ⟨⟨equivZ f, f.2⟩, fun h => hf ?_, ?_⟩
    · have := congrArg equivZ.symm h
      simpa using this
    · show (T hZ ⟨equivZ f, f.2⟩ : H Z) = μ • equivZ (f : HP)
      have h1 : equivZ (primeOperator f : HP) = T hZ ⟨equivZ f, f.2⟩ :=
        equivZ.apply_symm_apply _
      rw [← h1, he, map_smul]
  · rintro ⟨f, hf, he⟩
    have hm : equivZ.symm (f : H Z) ∈ primeOperator.domain := by
      show equivZ (equivZ.symm (f : H Z)) ∈ (T hZ).domain
      rw [equivZ.apply_symm_apply]
      exact f.2
    refine ⟨⟨equivZ.symm (f : H Z), hm⟩, fun h => hf ?_, ?_⟩
    · have := congrArg equivZ h
      simpa using this
    · show equivZ.symm (T hZ ⟨equivZ (equivZ.symm (f : H Z)), hm⟩) = μ • equivZ.symm (f : H Z)
      have h2 : (⟨equivZ (equivZ.symm (f : H Z)), hm⟩ : (T hZ).domain) = f :=
        Subtype.ext (equivZ.apply_symm_apply _)
      rw [h2, he, map_smul]

/-- **Uniqueness.** -/
theorem primeOperator_unique (S : HP →ₗ.[ℂ] HP) (hS : IsSelfAdjoint S)
    (hdom : ∀ a : TF, vec a ∈ S.domain)
    (hact : ∀ a : TF, (S ⟨vec a, hdom a⟩ : HP) = I • vec a.deriv) : S = primeOperator := by
  have hd : Dense (S.domain : Set HP) :=
    dense_span_vec.mono (Submodule.span_le.mpr (by rintro _ ⟨a, rfl⟩; exact hdom a))
  have hS' := transport_isSelfAdjoint equivZ.symm S hS hd
  have hU : ∀ a : TF, U a ∈ (transport equivZ.symm S).domain := fun a => by
    show equivZ.symm (U a) ∈ S.domain
    rw [← equivZ_vec a, equivZ.symm_apply_apply]
    exact hdom a
  have hT := unique_selfAdjoint (transport equivZ.symm S) hS' hU (fun a => by
    show equivZ.symm.symm (S ⟨equivZ.symm (U a), hU a⟩) = I • U a.deriv
    have h2 : (⟨equivZ.symm (U a), hU a⟩ : S.domain) = ⟨vec a, hdom a⟩ :=
      Subtype.ext (show equivZ.symm (U a) = vec a by
        rw [← equivZ_vec a, equivZ.symm_apply_apply])
    rw [h2, hact, LinearIsometryEquiv.symm_symm, map_smul, equivZ_vec])
  have key : ∀ (y : HP) (hy : y ∈ S.domain) (hy' : equivZ.symm (equivZ y) ∈ S.domain),
      (S ⟨equivZ.symm (equivZ y), hy'⟩ : HP) = S ⟨y, hy⟩ := fun y hy hy' =>
    congrArg (fun z => (S z : HP)) (Subtype.ext (equivZ.symm_apply_apply y))
  unfold primeOperator
  rw [← hT]
  refine LinearPMap.ext ?_ ?_
  · ext x
    show x ∈ S.domain ↔ equivZ.symm (equivZ x) ∈ S.domain
    rw [equivZ.symm_apply_apply]
  · intro x hf hg
    symm
    show equivZ.symm (equivZ.symm.symm (S ⟨equivZ.symm (equivZ x), hg⟩)) = S ⟨x, hf⟩
    rw [key x hf hg, LinearIsometryEquiv.symm_symm, equivZ.symm_apply_apply]

/-- **Main theorem, from the primes.**  `HP` and its inner product are defined from the Weil
functional alone.  On it there is exactly one self-adjoint operator acting as `a ↦ i·a'` on test
functions, and its eigenvalues are the nontrivial zeros of `ζ`. -/
theorem hilbertPolya_prime :
    (∀ a b : TF, ⟪vec a, vec b⟫_ℂ = (B a b : ℂ)) ∧
    Dense ((Submodule.span ℂ (Set.range vec) : Submodule ℂ HP) : Set HP) ∧
    IsSelfAdjoint primeOperator ∧
    (∀ a : TF, ∃ h : vec a ∈ primeOperator.domain,
      (primeOperator ⟨vec a, h⟩ : HP) = I • vec a.deriv) ∧
    (∀ S : HP →ₗ.[ℂ] HP, IsSelfAdjoint S →
      (∀ a : TF, ∃ h : vec a ∈ S.domain, (S ⟨vec a, h⟩ : HP) = I • vec a.deriv) →
        S = primeOperator) ∧
    (∀ μ : ℂ, (∃ f : primeOperator.domain, (f : HP) ≠ 0 ∧ (primeOperator f : HP) = μ • (f : HP))
      ↔ IsNontrivialZero (1 / 2 + I * μ)) :=
  ⟨inner_vec, dense_span_vec, primeOperator_isSelfAdjoint, fun a => ⟨vec_mem a, primeOperator_vec a⟩,
    fun S hS h => primeOperator_unique S hS (fun a => (h a).1) (fun a => (h a).2),
    primeOperator_eigenvalue_iff⟩

end HilbertPolya

#print axioms HilbertPolya.hilbertPolya_prime
