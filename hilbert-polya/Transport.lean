import Mathlib.Analysis.InnerProductSpace.LinearPMap

/-!
# Transport of an unbounded self-adjoint operator along a unitary map
-/

open scoped InnerProductSpace ComplexConjugate

namespace HilbertPolya

set_option linter.unusedSectionVars false

variable {K L : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]

/-- The operator `e⁻¹ ∘ A ∘ e` on `K`, for a unitary `e : K ≃ L` and an operator `A` on `L`. -/
noncomputable def transport (e : K ≃ₗᵢ[ℂ] L) (A : L →ₗ.[ℂ] L) : K →ₗ.[ℂ] K where
  domain := A.domain.comap e.toLinearEquiv.toLinearMap
  toFun := e.symm.toLinearEquiv.toLinearMap ∘ₗ A.toFun ∘ₗ
    ((e.toLinearEquiv.toLinearMap ∘ₗ (A.domain.comap e.toLinearEquiv.toLinearMap).subtype).codRestrict
      A.domain (fun x => x.2))

theorem transport_apply (e : K ≃ₗᵢ[ℂ] L) (A : L →ₗ.[ℂ] L) (x : (transport e A).domain) :
    (transport e A x : K) = e.symm (A ⟨e x, x.2⟩) := rfl

theorem mem_transport (e : K ≃ₗᵢ[ℂ] L) (A : L →ₗ.[ℂ] L) (x : K) :
    x ∈ (transport e A).domain ↔ e x ∈ A.domain := Iff.rfl

theorem symm_inner (e : K ≃ₗᵢ[ℂ] L) (u : L) (v : K) : ⟪e.symm u, v⟫_ℂ = ⟪u, e v⟫_ℂ := by
  rw [← e.inner_map_map, e.apply_symm_apply]

theorem inner_symm' (e : K ≃ₗᵢ[ℂ] L) (v : K) (u : L) : ⟪v, e.symm u⟫_ℂ = ⟪e v, u⟫_ℂ := by
  rw [← e.inner_map_map, e.apply_symm_apply]

/-- A self-adjoint operator with dense domain is maximal among its formal adjoints. -/
theorem max_of_selfAdjoint (A : L →ₗ.[ℂ] L) (hA : IsSelfAdjoint A)
    (hd : Dense (A.domain : Set L)) (g h : L)
    (hgh : ∀ f : A.domain, ⟪(A f : L), g⟫_ℂ = ⟪(f : L), h⟫_ℂ) :
    ∃ hg : g ∈ A.domain, (A ⟨g, hg⟩ : L) = h := by
  have hadj : LinearPMap.adjoint A = A := LinearPMap.isSelfAdjoint_def.mp hA
  have hx : ∀ x : A.domain, ⟪h, (x : L)⟫_ℂ = ⟪g, (A x : L)⟫_ℂ := fun x => by
    rw [← inner_conj_symm, ← hgh x, inner_conj_symm]
  have hmem : g ∈ (LinearPMap.adjoint A).domain :=
    LinearPMap.mem_adjoint_domain_of_exists g ⟨h, hx⟩
  have hval : (LinearPMap.adjoint A ⟨g, hmem⟩ : L) = h :=
    LinearPMap.adjoint_apply_eq hd ⟨g, hmem⟩ hx
  have hle : LinearPMap.adjoint A ≤ A := le_of_eq hadj
  refine ⟨hle.1 hmem, ?_⟩
  rw [← hval]
  exact (hle.2 rfl).symm

/-- A symmetric, densely defined operator that is maximal is self-adjoint. -/
theorem selfAdjoint_of_max (A : K →ₗ.[ℂ] K) (hd : Dense (A.domain : Set K))
    (hsym : A.IsFormalAdjoint A)
    (hmax : ∀ g h : K, (∀ f : A.domain, ⟪(A f : K), g⟫_ℂ = ⟪(f : K), h⟫_ℂ) →
      ∃ hg : g ∈ A.domain, (A ⟨g, hg⟩ : K) = h) : IsSelfAdjoint A := by
  rw [LinearPMap.isSelfAdjoint_def]
  have hfa := LinearPMap.adjoint_isFormalAdjoint hd
  have key : ∀ (y : (LinearPMap.adjoint A).domain) (f : A.domain),
      ⟪(A f : K), (y : K)⟫_ℂ = ⟪(f : K), (LinearPMap.adjoint A y : K)⟫_ℂ := by
    intro y f
    rw [← inner_conj_symm, ← hfa y f, inner_conj_symm]
  apply le_antisymm
  · refine ⟨fun y hy => ?_, fun y z hyz => ?_⟩
    · obtain ⟨hg, -⟩ := hmax y _ (key ⟨y, hy⟩)
      exact hg
    · obtain ⟨hg, he⟩ := hmax (y : K) _ (key y)
      have hz : z = ⟨(y : K), hg⟩ := Subtype.ext hyz.symm
      rw [hz, he]
  · exact hsym.le_adjoint hd

theorem transport_dense (e : K ≃ₗᵢ[ℂ] L) (A : L →ₗ.[ℂ] L) (hd : Dense (A.domain : Set L)) :
    Dense ((transport e A).domain : Set K) := by
  intro x
  have hx : e x ∈ closure (A.domain : Set L) := hd (e x)
  have h2 : e.symm (e x) ∈ closure (e.symm '' (A.domain : Set L)) :=
    image_closure_subset_closure_image e.symm.continuous ⟨e x, hx, rfl⟩
  rw [e.symm_apply_apply] at h2
  refine closure_mono ?_ h2
  rintro _ ⟨y, hy, rfl⟩
  show e (e.symm y) ∈ A.domain
  rw [e.apply_symm_apply]
  exact hy

/-- **Self-adjointness is preserved by a unitary map.** -/
theorem transport_isSelfAdjoint (e : K ≃ₗᵢ[ℂ] L) (A : L →ₗ.[ℂ] L) (hA : IsSelfAdjoint A)
    (hd : Dense (A.domain : Set L)) : IsSelfAdjoint (transport e A) := by
  have hadj : LinearPMap.adjoint A = A := LinearPMap.isSelfAdjoint_def.mp hA
  have hsymA : A.IsFormalAdjoint A := by
    have h := LinearPMap.adjoint_isFormalAdjoint hd
    rwa [hadj] at h
  refine selfAdjoint_of_max _ (transport_dense e A hd) ?_ ?_
  · intro f g
    rw [transport_apply, transport_apply, symm_inner, inner_symm']
    exact hsymA ⟨e f, f.2⟩ ⟨e g, g.2⟩
  · intro g h hgh
    obtain ⟨hg, hv⟩ := max_of_selfAdjoint A hA hd (e g) (e h) (fun f' => by
      have hm : e.symm (f' : L) ∈ (transport e A).domain := by
        show e (e.symm (f' : L)) ∈ A.domain
        rw [e.apply_symm_apply]
        exact f'.2
      have h1 := hgh ⟨e.symm (f' : L), hm⟩
      rw [transport_apply, symm_inner] at h1
      have h2 : (⟨e (e.symm (f' : L)), hm⟩ : A.domain) = f' :=
        Subtype.ext (e.apply_symm_apply _)
      have h4 : (A ⟨e (e.symm (f' : L)), hm⟩ : L) = A f' := congrArg (fun z => (A z : L)) h2
      have h3 : ⟪(A f' : L), e g⟫_ℂ = ⟪e.symm (f' : L), h⟫_ℂ := by
        rw [← h4]
        exact h1
      rw [h3, ← e.inner_map_map, e.apply_symm_apply])
    refine ⟨hg, ?_⟩
    rw [transport_apply]
    show e.symm (A ⟨e g, hg⟩) = h
    rw [hv, e.symm_apply_apply]

end HilbertPolya

#print axioms HilbertPolya.transport_isSelfAdjoint
