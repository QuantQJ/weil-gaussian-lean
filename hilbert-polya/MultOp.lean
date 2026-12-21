import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.LinearPMap

/-!
# The multiplication operator of a real spectrum

For a real family `γ : ι → ℝ`, the operator "multiply the `x`-th coordinate by `γ x`" on `ℓ²(ι)`,
with its natural domain. It is symmetric, its adjoint has no larger domain (so it is self-adjoint),
and its eigenvalues are exactly the values of `γ`.
-/

open scoped InnerProductSpace ENNReal

namespace HilbertPolya

variable {ι : Type*} (γ : ι → ℝ)

/-- The Hilbert space `ℓ²(ι)`. -/
noncomputable abbrev H (ι : Type*) := lp (fun _ : ι => ℂ) 2

/-- The domain: those `f` with `γ · f` again square-summable. -/
noncomputable def dom : Submodule ℂ (H ι) where
  carrier := {f | Memℓp (fun x => (γ x : ℂ) * f x) 2}
  zero_mem' := by
    show Memℓp (fun x => (γ x : ℂ) * (0 : H ι) x) 2
    have h0 : (fun x => (γ x : ℂ) * (0 : H ι) x) = 0 := by ext x; simp
    rw [h0]; exact zero_memℓp
  add_mem' := by
    intro f g hf hg
    have h := hf.add hg
    show Memℓp (fun x => (γ x : ℂ) * (f + g) x) 2
    convert h using 1
    ext x
    simp [mul_add]
  smul_mem' := by
    intro c f hf
    have h := hf.const_smul c
    show Memℓp (fun x => (γ x : ℂ) * (c • f) x) 2
    convert h using 1
    ext x
    simp [mul_left_comm]

/-- The operator `T f = γ · f` on `dom γ`. -/
noncomputable def T : H ι →ₗ.[ℂ] H ι where
  domain := dom γ
  toFun :=
    { toFun := fun f => ⟨fun x => (γ x : ℂ) * (f : H ι) x, f.2⟩
      map_add' := by
        intro f g
        ext x
        simp [mul_add]
        rfl
      map_smul' := by
        intro c f
        ext x
        simp [mul_left_comm]
        try rfl }

@[simp] theorem T_apply (f : (T γ).domain) (x : ι) :
    (T γ f : H ι) x = (γ x : ℂ) * (f : H ι) x := rfl

theorem single_mem [DecidableEq ι] (x : ι) : (lp.single 2 x (1 : ℂ) : H ι) ∈ (T γ).domain := by
  show Memℓp (fun y => (γ y : ℂ) * (lp.single 2 x (1 : ℂ) : H ι) y) 2
  have h := lp.memℓp (lp.single 2 x ((γ x : ℂ)) : H ι)
  convert h using 1
  ext y
  by_cases hy : y = x
  · subst hy; simp
  · simp [lp.single_apply, hy]

/-- Each basis vector is an eigenvector, with eigenvalue `γ x`. -/
theorem T_single [DecidableEq ι] (x : ι) :
    (T γ ⟨lp.single 2 x 1, single_mem γ x⟩ : H ι) = (lp.single 2 x (γ x : ℂ) : H ι) := by
  ext y
  by_cases hy : y = x
  · subst hy; simp
  · simp [lp.single_apply, hy]

/-- `T` is symmetric. -/
theorem symmetric (f g : (T γ).domain) :
    ⟪(T γ f : H ι), (g : H ι)⟫_ℂ = ⟪(f : H ι), (T γ g : H ι)⟫_ℂ := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  congr 1
  ext x
  simp [T_apply]
  ring

/-- The adjoint has no larger domain: if `f ↦ ⟪T f, g⟫` is represented by `h`, then `g` is in the
domain and `T g = h`. Together with `symmetric` this is self-adjointness. -/
theorem adjoint_mem [DecidableEq ι] (g h : H ι)
    (hgh : ∀ f : (T γ).domain, ⟪(T γ f : H ι), g⟫_ℂ = ⟪(f : H ι), h⟫_ℂ) :
    ∃ hg : g ∈ (T γ).domain, (T γ ⟨g, hg⟩ : H ι) = h := by
  have key : ∀ x, (γ x : ℂ) * g x = h x := by
    intro x
    have := hgh ⟨lp.single 2 x 1, single_mem γ x⟩
    rw [T_single, lp.inner_single_left, lp.inner_single_left] at this
    rw [mul_comm]
    simpa using this
  have hg : g ∈ (T γ).domain := by
    show Memℓp (fun x => (γ x : ℂ) * g x) 2
    have := lp.memℓp h
    convert this using 1
    ext x
    exact key x
  refine ⟨hg, ?_⟩
  ext x
  exact key x

/-- Every multiple of a basis vector lies in the domain. -/
theorem single_mem' [DecidableEq ι] (x : ι) (a : ℂ) : (lp.single 2 x a : H ι) ∈ (T γ).domain := by
  show Memℓp (fun y => (γ y : ℂ) * (lp.single 2 x a : H ι) y) 2
  have h := lp.memℓp (lp.single 2 x ((γ x : ℂ) * a) : H ι)
  convert h using 1
  ext y
  by_cases hy : y = x
  · subst hy; simp
  · simp [lp.single_apply, hy]

/-- The domain is dense: it contains every finitely supported vector. -/
theorem dense_domain : Dense ((T γ).domain : Set (H ι)) := by
  classical
  intro f
  have hs := lp.hasSum_single (E := fun _ : ι => ℂ) (p := 2) (by norm_num) f
  refine mem_closure_of_tendsto hs (Filter.Eventually.of_forall fun s => ?_)
  exact Submodule.sum_mem _ fun i _ => single_mem' γ i _

theorem isFormalAdjoint : (T γ).IsFormalAdjoint (T γ) := fun f g => symmetric γ f g

/-- **`T` is self-adjoint** in Mathlib's sense: `T† = T`. -/
theorem isSelfAdjoint : IsSelfAdjoint (T γ) := by
  classical
  rw [LinearPMap.isSelfAdjoint_def]
  have hd := dense_domain γ
  have hfa := LinearPMap.adjoint_isFormalAdjoint hd
  have key : ∀ (y : (LinearPMap.adjoint (T γ)).domain) (f : (T γ).domain),
      ⟪(T γ f : H ι), (y : H ι)⟫_ℂ = ⟪(f : H ι), (LinearPMap.adjoint (T γ) y : H ι)⟫_ℂ := by
    intro y f
    rw [← inner_conj_symm, ← hfa y f, inner_conj_symm]
  apply le_antisymm
  · refine ⟨fun y hy => ?_, fun y z hyz => ?_⟩
    · obtain ⟨hg, -⟩ := adjoint_mem γ y _ (key ⟨y, hy⟩)
      exact hg
    · obtain ⟨hg, he⟩ := adjoint_mem γ (y : H ι) _ (key y)
      have hz : z = ⟨(y : H ι), hg⟩ := Subtype.ext hyz.symm
      rw [hz, he]
  · exact (isFormalAdjoint γ).le_adjoint hd

/-- The eigenvalues of `T` are exactly the values of `γ`. -/
theorem eigenvalue_iff [DecidableEq ι] (μ : ℂ) :
    (∃ f : (T γ).domain, (f : H ι) ≠ 0 ∧ (T γ f : H ι) = μ • (f : H ι)) ↔ ∃ x, (γ x : ℂ) = μ := by
  constructor
  · rintro ⟨f, hf, he⟩
    by_contra hne
    push Not at hne
    apply hf
    ext x
    have hx := congrArg (fun k : H ι => k x) he
    simp only [T_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul] at hx
    have : ((γ x : ℂ) - μ) * (f : H ι) x = 0 := by rw [sub_mul, hx, sub_self]
    rcases mul_eq_zero.mp this with h0 | h0
    · exact absurd (sub_eq_zero.mp h0) (hne x)
    · simpa using h0
  · rintro ⟨x, rfl⟩
    refine ⟨⟨lp.single 2 x 1, single_mem γ x⟩, ?_, ?_⟩
    rotate_left
    · rw [T_single]
      have := lp.single_smul (E := fun _ : ι => ℂ) 2 x (γ x : ℂ) (1 : ℂ)
      rw [smul_eq_mul, mul_one] at this
      exact this
    intro h0
    have := congrArg (fun k : H ι => k x) h0
    simp at this

end HilbertPolya

#print axioms HilbertPolya.isSelfAdjoint
#print axioms HilbertPolya.eigenvalue_iff
