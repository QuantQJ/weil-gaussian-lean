import Gram

/-!
# Density, uniqueness of the self-adjoint operator, and its spectrum

* `dense_span_U` — the vectors of test functions span a dense subspace of `ℓ²(Z)`;
* `unique_selfAdjoint` — a self-adjoint operator that sends `U a` to `i · U a'` for every test
  function `a` is the multiplication operator `T hZ`;
* `eigenvalue_iff_Z`, `eigenvector_single` — its eigenvalues are the zero heights, each simple.
-/

open Complex MeasureTheory
open scoped ContDiff InnerProductSpace ComplexConjugate
open Reduction ZeroSumLimit FleetWeilCriterion PrincipalPartDischarge

namespace HilbertPolya

theorem exists_TF_ne_zero (ρ0 : Z) : ∃ a : TF, specZ a.f ρ0 ≠ 0 := by
  obtain ⟨g, hs, hc, ht, hne⟩ := exists_spec_ne_zero (hZ ρ0)
  refine ⟨⟨g, hs, hc, ht⟩, ?_⟩
  unfold specZ
  refine mul_ne_zero ?_ hne
  have h : 0 < Real.sqrt (mZ ρ0) := Real.sqrt_pos.mpr (by exact_mod_cast mZ_pos ρ0)
  exact_mod_cast h.ne'

/-- A sequence that pairs to zero with every test function vanishes. -/
theorem separation (w : Z → ℂ)
    (hsum : ∀ a : TF, Summable fun ρ => ⟪specZ a.f ρ, w ρ⟫_ℂ)
    (hz : ∀ a : TF, ∑' ρ, ⟪specZ a.f ρ, w ρ⟫_ℂ = 0) : w = 0 := by
  classical
  funext ρ0
  obtain ⟨a, hne⟩ := exists_TF_ne_zero ρ0
  let c : Z → ℂ := fun ρ => ⟪specZ a.f ρ, w ρ⟫_ℂ
  have hc : Summable fun ρ => ‖c ρ‖ := (hsum a).norm
  have hzero : ∀ s : ℝ, ∑' ρ, c ρ * exp (I * ((-hZ ρ : ℝ) : ℂ) * s) = 0 := by
    intro s
    rw [← hz (a.shift s)]
    congr 1
    funext ρ
    show c ρ * _ = ⟪specZ (a.shift s).f ρ, w ρ⟫_ℂ
    have hsh : specZ (a.shift s).f ρ = exp (I * (hZ ρ : ℂ) * s) * specZ a.f ρ := U_shift a s ρ
    have hconj : (starRingEnd ℂ) (exp (I * (hZ ρ : ℂ) * s))
        = exp (I * ((-hZ ρ : ℝ) : ℂ) * s) := by
      rw [← Complex.exp_conj]
      congr 1
      simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
      push_cast
      ring
    rw [hsh, show exp (I * (hZ ρ : ℂ) * s) * specZ a.f ρ
      = exp (I * (hZ ρ : ℂ) * s) • specZ a.f ρ from rfl, inner_smul_left, hconj]
    exact mul_comm _ _
  have hf := tsum_fiber_eq_zero c (fun ρ => -hZ ρ) hc hzero (-hZ ρ0)
  have e : ∀ ρ, (if -hZ ρ = -hZ ρ0 then c ρ else 0) = if ρ = ρ0 then c ρ0 else 0 := by
    intro ρ
    by_cases h : ρ = ρ0
    · subst h; simp
    · have h' : ¬ (-hZ ρ = -hZ ρ0) := fun h' => h (hZ_injective (neg_injective h'))
      simp [h, h']
  simp_rw [e] at hf
  have hs1 : ∑' ρ, (if ρ = ρ0 then c ρ0 else 0) = c ρ0 := by
    rw [tsum_eq_single ρ0 (fun b hb => by simp [hb])]
    simp
  rw [hs1] at hf
  have h0 : ⟪specZ a.f ρ0, w ρ0⟫_ℂ = 0 := hf
  rw [RCLike.inner_apply] at h0
  rcases mul_eq_zero.mp h0 with h | h
  · exact h
  · exact absurd ((map_eq_zero _).mp h) hne

theorem orthogonal_eq_zero (c : H Z) (h : ∀ a : TF, ⟪U a, c⟫_ℂ = 0) : c = 0 := by
  have hw := separation (fun ρ => c ρ) (fun a => lp.summable_inner (U a) c)
    (fun a => (lp.inner_eq_tsum (U a) c).symm.trans (h a))
  ext ρ
  simpa using congrFun hw ρ

/-- **The test functions span a dense subspace.** -/
theorem dense_span_U :
    Dense ((Submodule.span ℂ (Set.range U) : Submodule ℂ (H Z)) : Set (H Z)) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
    Submodule.eq_bot_iff]
  intro c hc
  exact orthogonal_eq_zero c
    (fun a => (Submodule.mem_orthogonal _ _).mp hc _ (Submodule.subset_span ⟨a, rfl⟩))

set_option maxHeartbeats 800000 in
/-- **Uniqueness.** A self-adjoint operator acting as `a ↦ i·a'` on test functions is `T hZ`. -/
theorem unique_selfAdjoint (S : H Z →ₗ.[ℂ] H Z) (hS : IsSelfAdjoint S)
    (hdom : ∀ a : TF, U a ∈ S.domain)
    (hact : ∀ a : TF, (S ⟨U a, hdom a⟩ : H Z) = I • U a.deriv) : S = T hZ := by
  classical
  have hdense : Dense (S.domain : Set (H Z)) :=
    dense_span_U.mono (Submodule.span_le.mpr (by rintro _ ⟨a, rfl⟩; exact hdom a))
  have hadj : LinearPMap.adjoint S = S := LinearPMap.isSelfAdjoint_def.mp hS
  have hsym : S.IsFormalAdjoint S := by
    have h := LinearPMap.adjoint_isFormalAdjoint hdense
    rwa [hadj] at h
  have hact' : ∀ a : TF, (S ⟨U a, hdom a⟩ : H Z) = T hZ ⟨U a, U_mem a⟩ :=
    fun a => (hact a).trans (T_U a).symm
  have key : ∀ (y : S.domain) (ρ : Z), (hZ ρ : ℂ) * (y : H Z) ρ = (S y : H Z) ρ := by
    intro y
    have hpt : ∀ (a : TF) (ρ : Z),
        ⟪specZ a.f ρ, (hZ ρ : ℂ) * (y : H Z) ρ - (S y : H Z) ρ⟫_ℂ
          = ⟪(T hZ ⟨U a, U_mem a⟩ : H Z) ρ, (y : H Z) ρ⟫_ℂ
            - ⟪(U a : H Z) ρ, (S y : H Z) ρ⟫_ℂ := by
      intro a ρ
      have h1 : (T hZ ⟨U a, U_mem a⟩ : H Z) ρ = (hZ ρ : ℂ) * specZ a.f ρ := rfl
      rw [h1, U_apply]
      simp only [RCLike.inner_apply, map_mul, Complex.conj_ofReal]
      ring
    have s1 : ∀ a : TF, Summable fun ρ =>
        ⟪(T hZ ⟨U a, U_mem a⟩ : H Z) ρ, (y : H Z) ρ⟫_ℂ :=
      fun a => lp.summable_inner (T hZ ⟨U a, U_mem a⟩ : H Z) (y : H Z)
    have s2 : ∀ a : TF, Summable fun ρ => ⟪(U a : H Z) ρ, (S y : H Z) ρ⟫_ℂ :=
      fun a => lp.summable_inner (U a) (S y : H Z)
    have hs : ∀ a : TF, Summable fun ρ =>
        ⟪specZ a.f ρ, (hZ ρ : ℂ) * (y : H Z) ρ - (S y : H Z) ρ⟫_ℂ := by
      intro a
      have s3 := (s1 a).sub (s2 a)
      refine s3.congr ?_
      intro ρ
      exact (hpt a ρ).symm
    have ht : ∀ a : TF,
        ∑' ρ, ⟪specZ a.f ρ, (hZ ρ : ℂ) * (y : H Z) ρ - (S y : H Z) ρ⟫_ℂ = 0 := by
      intro a
      have e1 : ∑' ρ, ⟪(T hZ ⟨U a, U_mem a⟩ : H Z) ρ, (y : H Z) ρ⟫_ℂ
          = ⟪(T hZ ⟨U a, U_mem a⟩ : H Z), (y : H Z)⟫_ℂ := (lp.inner_eq_tsum _ _).symm
      have e2 : ∑' ρ, ⟪(U a : H Z) ρ, (S y : H Z) ρ⟫_ℂ = ⟪U a, (S y : H Z)⟫_ℂ :=
        (lp.inner_eq_tsum _ _).symm
      rw [tsum_congr (hpt a), (s1 a).tsum_sub (s2 a), e1, e2, ← hact' a]
      exact sub_eq_zero.mpr (hsym ⟨U a, hdom a⟩ y)
    have hw := separation (fun ρ => (hZ ρ : ℂ) * (y : H Z) ρ - (S y : H Z) ρ) hs ht
    intro ρ
    exact sub_eq_zero.mp (congrFun hw ρ)
  have hle : S ≤ T hZ := by
    refine ⟨fun y hy => ?_, fun x y hxy => ?_⟩
    · show Memℓp (fun ρ => (hZ ρ : ℂ) * (y : H Z) ρ) 2
      have h := lp.memℓp (S ⟨y, hy⟩ : H Z)
      convert h using 1
      funext ρ
      exact key ⟨y, hy⟩ ρ
    · ext ρ
      rw [← key x ρ, hxy]
      rfl
  have hfa : S.IsFormalAdjoint (T hZ) := fun x y => by
    have hx : (x : H Z) ∈ (T hZ).domain := hle.1 x.2
    have e : (S x : H Z) = T hZ ⟨x, hx⟩ := hle.2 rfl
    rw [e]
    exact symmetric hZ ⟨x, hx⟩ y
  have hge : T hZ ≤ S := by
    have h := LinearPMap.IsFormalAdjoint.le_adjoint hdense hfa
    rwa [hadj] at h
  exact le_antisymm hle hge

/-- **The eigenvalues are the zeros.** -/
theorem eigenvalue_iff_Z (μ : ℂ) :
    (∃ f : (T hZ).domain, (f : H Z) ≠ 0 ∧ (T hZ f : H Z) = μ • (f : H Z))
      ↔ IsNontrivialZero (1 / 2 + I * μ) := by
  classical
  rw [eigenvalue_iff]
  constructor
  · rintro ⟨ρ, h⟩
    have h2 : (1 / 2 : ℂ) + I * μ = ρ.1 := by
      rw [← h, hZ_cast]
      unfold ordinate
      linear_combination (-(ρ.1 - 1 / 2)) * I_mul_I
    rw [h2]
    exact ρ.2
  · intro h
    refine ⟨⟨_, h⟩, ?_⟩
    rw [hZ_cast]
    unfold ordinate
    linear_combination (-μ) * I_mul_I

/-- **Each eigenvalue is simple:** an eigenvector for the height of `ρ0` is supported at `ρ0`. -/
theorem eigenvector_single (f : (T hZ).domain) (ρ0 : Z)
    (h : (T hZ f : H Z) = (hZ ρ0 : ℂ) • (f : H Z)) (ρ : Z) (hρ : ρ ≠ ρ0) : (f : H Z) ρ = 0 := by
  have h1 : (hZ ρ : ℂ) * (f : H Z) ρ = (hZ ρ0 : ℂ) * (f : H Z) ρ := congrArg (fun g : H Z => g ρ) h
  have h2 : ((hZ ρ : ℂ) - (hZ ρ0 : ℂ)) * (f : H Z) ρ = 0 := by linear_combination h1
  rcases mul_eq_zero.mp h2 with h3 | h3
  · exact absurd (hZ_injective (by exact_mod_cast sub_eq_zero.mp h3)) hρ
  · exact h3

end HilbertPolya

#print axioms HilbertPolya.dense_span_U
#print axioms HilbertPolya.unique_selfAdjoint
#print axioms HilbertPolya.eigenvalue_iff_Z
#print axioms HilbertPolya.eigenvector_single
