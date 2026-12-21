import TraceRealizationRH
import MultOp
import OAI.NumberTheory.ExtendedRiemannHypothesis.Main

/-!
# A Hilbert–Pólya operator for the Riemann zeta function

Input taken as given: `OAI.NumberTheory.ExtendedRiemannHypothesis.riemannHypothesis`
(OpenAI, family 384). On top of it:

* `height x` — the real height of the `x`-th nontrivial zero (zeros indexed with multiplicity);
* `operator` — multiplication by `height` on `ℓ²(Index)`;
* `hilbertPolya` — the operator is self-adjoint (`T† = T`), `μ` is an eigenvalue exactly when
  `1/2 + iμ` is a nontrivial zero, and the spectrum satisfies the explicit formula (trace
  formula) against the prime side;
* `exists_selfAdjoint_operator` — the same with only Mathlib terms in the statement.
-/

open Complex
open scoped InnerProductSpace
open Reduction ZeroSumLimit TraceInterface PrincipalPartDischarge

namespace HilbertPolya

/-- The Riemann hypothesis, from the OpenAI release. -/
theorem rh : RiemannHypothesis :=
  OAI.NumberTheory.ExtendedRiemannHypothesis.riemannHypothesis

/-- The height of the `x`-th nontrivial zero. -/
noncomputable def height (x : Index) : ℝ := (ordinate (canonical x)).re

theorem height_cast (x : Index) : ((height x : ℝ) : ℂ) = ordinate (canonical x) :=
  ordinate_eq_re_of_RH rh (multEnum_canonical.nontrivial x)

/-- Every indexed zero is `1/2 + i·height`. -/
theorem canonical_eq (x : Index) : canonical x = 1 / 2 + I * (height x : ℂ) := by
  rw [height_cast]
  unfold ordinate
  have hI : I * (-I * (canonical x - 1 / 2)) = canonical x - 1 / 2 := by
    rw [← mul_assoc, mul_neg, I_mul_I, neg_neg, one_mul]
  rw [hI]; ring

/-- The operator: multiplication by the zero heights on `ℓ²(Index)`. -/
noncomputable def operator : H Index →ₗ.[ℂ] H Index := T height

/-- The spectrum satisfies the explicit formula. -/
theorem trace_formula : RealSpectrumRealizes height := realizes_of_RH rh

theorem eigenvalue_iff_zero (μ : ℂ) :
    (∃ x : Index, ((height x : ℝ) : ℂ) = μ) ↔ IsNontrivialZero (1 / 2 + I * μ) := by
  constructor
  · rintro ⟨x, rfl⟩
    rw [← canonical_eq]
    exact multEnum_canonical.nontrivial x
  · intro hρ
    have hpos : 0 < zetaOrder (1 / 2 + I * μ) := zetaOrder_pos hρ.2.2 hρ.1
    refine ⟨⟨⟨1 / 2 + I * μ, hρ⟩, ⟨0, hpos⟩⟩, ?_⟩
    rw [height_cast]
    show ordinate (1 / 2 + I * μ) = μ
    unfold ordinate
    have : -I * (1 / 2 + I * μ - 1 / 2) = -(I * I) * μ := by ring
    rw [this, I_mul_I]; ring

/-- **Hilbert–Pólya.** The operator is self-adjoint, `μ` is an eigenvalue exactly when
`1/2 + iμ` is a nontrivial zero of `ζ`, and the spectrum satisfies the explicit formula. -/
theorem hilbertPolya :
    IsSelfAdjoint operator ∧
    (∀ μ : ℂ,
        (∃ f : operator.domain, (f : H Index) ≠ 0 ∧ (operator f : H Index) = μ • (f : H Index)) ↔
          IsNontrivialZero (1 / 2 + I * μ)) ∧
    RealSpectrumRealizes height := by
  classical
  refine ⟨isSelfAdjoint height, ?_, trace_formula⟩
  intro μ
  exact (eigenvalue_iff height μ).trans (eigenvalue_iff_zero μ)

/-- The same statement with every project definition unfolded: only Mathlib terms appear.
There is a self-adjoint operator on a complex Hilbert space whose eigenvalues are exactly the
`μ` with `ζ(1/2 + iμ) = 0`, `1/2 + iμ` not a trivial zero and not `1`. -/
theorem exists_selfAdjoint_operator :
    ∃ A : lp (fun _ : Index => ℂ) 2 →ₗ.[ℂ] lp (fun _ : Index => ℂ) 2,
      IsSelfAdjoint A ∧
      ∀ μ : ℂ,
        (∃ f : A.domain, (f : lp (fun _ : Index => ℂ) 2) ≠ 0 ∧
            (A f : lp (fun _ : Index => ℂ) 2) = μ • (f : lp (fun _ : Index => ℂ) 2)) ↔
          (riemannZeta (1 / 2 + I * μ) = 0 ∧
            (¬∃ n : ℕ, 1 / 2 + I * μ = -2 * (n + 1)) ∧ 1 / 2 + I * μ ≠ 1) :=
  ⟨operator, hilbertPolya.1, hilbertPolya.2.1⟩

/-- Every eigenvalue is real. -/
theorem eigenvalue_real (μ : ℂ)
    (h : ∃ f : operator.domain, (f : H Index) ≠ 0 ∧ (operator f : H Index) = μ • (f : H Index)) :
    μ.im = 0 := by
  classical
  obtain ⟨x, rfl⟩ := (eigenvalue_iff height μ).mp h
  exact Complex.ofReal_im _

end HilbertPolya

#print axioms HilbertPolya.hilbertPolya
#print axioms HilbertPolya.exists_selfAdjoint_operator
