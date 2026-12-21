import Full

/-!
# The Hilbert–Pólya operator from the prime side: one statement

`Z` is the set of nontrivial zeros of `ζ`, `ℓ²(Z)` the Hilbert space, `U a` the vector of a test
function `a`, `a.Q = -weilSum (auto a.f)` the form given by the primes and the archimedean term.
-/

open Complex
open scoped InnerProductSpace
open Reduction

namespace HilbertPolya

theorem Q_nonneg (a : TF) : 0 ≤ a.Q := by
  rw [← norm_sq_U]
  positivity

/-- **Main theorem.** -/
theorem hilbertPolya_arithmetic :
    -- the form of the primes is the norm, and its polarization the inner product
    (∀ a : TF, ‖U a‖ ^ 2 = a.Q) ∧
    (∀ a b : TF, ⟪U a, U b⟫_ℂ = ((((a.add b).Q - a.Q - b.Q) / 2 : ℝ) : ℂ)) ∧
    -- test functions are dense
    Dense ((Submodule.span ℂ (Set.range U) : Submodule ℂ (H Z)) : Set (H Z)) ∧
    -- the operator is self-adjoint and is `a ↦ i·a'` on test functions
    IsSelfAdjoint (T hZ) ∧
    (∀ a : TF, ∃ h : U a ∈ (T hZ).domain, (T hZ ⟨U a, h⟩ : H Z) = I • U a.deriv) ∧
    -- it is the only self-adjoint operator that does so
    (∀ S : H Z →ₗ.[ℂ] H Z, IsSelfAdjoint S →
      (∀ a : TF, ∃ h : U a ∈ S.domain, (S ⟨U a, h⟩ : H Z) = I • U a.deriv) → S = T hZ) ∧
    -- its eigenvalues are the zeros of `ζ`, each simple
    (∀ μ : ℂ, (∃ f : (T hZ).domain, (f : H Z) ≠ 0 ∧ (T hZ f : H Z) = μ • (f : H Z))
      ↔ IsNontrivialZero (1 / 2 + I * μ)) ∧
    (∀ (f : (T hZ).domain) (ρ0 ρ : Z), (T hZ f : H Z) = (hZ ρ0 : ℂ) • (f : H Z) →
      ρ ≠ ρ0 → (f : H Z) ρ = 0) :=
  ⟨norm_sq_U, inner_U, dense_span_U, isSelfAdjoint hZ, fun a => ⟨U_mem a, T_U a⟩,
    fun S hS h => unique_selfAdjoint S hS (fun a => (h a).1) (fun a => (h a).2),
    eigenvalue_iff_Z, fun f ρ0 ρ h hρ => eigenvector_single f ρ0 h ρ hρ⟩

end HilbertPolya

#print axioms HilbertPolya.zetaOrder_conj
#print axioms HilbertPolya.hilbertPolya_arithmetic
