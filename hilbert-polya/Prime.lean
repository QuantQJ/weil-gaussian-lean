import Full

/-!
# The space of complex test functions and its map to `ℓ²(Z)`
-/

open Complex MeasureTheory
open scoped ContDiff InnerProductSpace ComplexConjugate
open Reduction FleetWeilCriterion

namespace HilbertPolya

theorem ft_smul (r : ℝ) (g : ℝ → ℝ) (z : ℂ) : ft (fun u => r * g u) z = r * ft g z := by
  unfold ft
  rw [← integral_const_mul]
  congr 1
  funext u
  push_cast
  ring

namespace TF

theorem ext' {a b : TF} (h : a.f = b.f) : a = b := by
  cases a; cases b; cases h; rfl

/-- Real multiple of a test function. -/
def smul (r : ℝ) (a : TF) : TF where
  f := fun u => r * a.f u
  smooth := contDiff_const.mul a.smooth
  cpt := a.cpt.mul_left
  test := by
    constructor
    · have h := ft_smul r a.f (-(I / 2))
      rw [ft_neg_half_I, ft_neg_half_I, a.test.1] at h
      simpa using h
    · have h := ft_smul r a.f (I / 2)
      rw [ft_half_I, ft_half_I, a.test.2] at h
      simpa using h

/-- The zero test function. -/
def zero : TF where
  f := fun _ => 0
  smooth := contDiff_const
  cpt := HasCompactSupport.zero
  test := by constructor <;> simp

end TF

theorem U_smul (r : ℝ) (a : TF) : U (a.smul r) = (r : ℂ) • U a := by
  ext ρ
  show specZ (fun u => r * a.f u) ρ = (r : ℂ) * specZ a.f ρ
  unfold specZ
  rw [ft_smul]
  ring

theorem U_zero : U TF.zero = 0 := by
  have h := U_smul 0 TF.zero
  have e : TF.zero.smul 0 = TF.zero := TF.ext' (by funext u; simp [TF.smul, TF.zero])
  rw [e] at h
  simpa using h

/-- Complex test functions `a + i·b` with `a`, `b` real test functions. -/
def E : Submodule ℂ (ℝ → ℂ) where
  carrier := {F | ∃ a b : TF, ∀ u, F u = a.f u + I * b.f u}
  zero_mem' := ⟨TF.zero, TF.zero, fun u => by simp [TF.zero]⟩
  add_mem' := by
    rintro F G ⟨a, b, h⟩ ⟨a', b', h'⟩
    refine ⟨a.add a', b.add b', fun u => ?_⟩
    show F u + G u = ((a.f u + a'.f u : ℝ) : ℂ) + I * ((b.f u + b'.f u : ℝ) : ℂ)
    rw [h u, h' u]
    push_cast
    ring
  smul_mem' := by
    rintro c F ⟨a, b, h⟩
    refine ⟨(a.smul c.re).add (b.smul (-c.im)), (a.smul c.im).add (b.smul c.re), fun u => ?_⟩
    show c * F u = ((c.re * a.f u + -c.im * b.f u : ℝ) : ℂ)
      + I * ((c.im * a.f u + c.re * b.f u : ℝ) : ℂ)
    rw [h u]
    conv_lhs => rw [← Complex.re_add_im c]
    push_cast
    linear_combination ((c.im : ℂ) * (b.f u : ℂ)) * I_mul_I

theorem exists_pair (F : E) : ∃ p : TF × TF, ∀ u, (F : ℝ → ℂ) u = p.1.f u + I * p.2.f u := by
  obtain ⟨a, b, h⟩ := F.2
  exact ⟨(a, b), h⟩

/-- The real and imaginary parts of a complex test function. -/
noncomputable def parts (F : E) : TF × TF := Classical.choose (exists_pair F)

theorem parts_eq (F : E) (a b : TF) (h : ∀ u, (F : ℝ → ℂ) u = a.f u + I * b.f u) :
    parts F = (a, b) := by
  have hs : ∀ u, (F : ℝ → ℂ) u = (parts F).1.f u + I * (parts F).2.f u :=
    Classical.choose_spec (exists_pair F)
  refine Prod.ext (TF.ext' ?_) (TF.ext' ?_)
  · funext u
    have := congrArg Complex.re ((hs u).symm.trans (h u))
    simpa using this
  · funext u
    have := congrArg Complex.im ((hs u).symm.trans (h u))
    simpa using this

/-- The vector in `ℓ²(Z)` of a complex test function. -/
noncomputable def Uc (F : E) : H Z := U (parts F).1 + I • U (parts F).2

theorem Uc_eq (F : E) (a b : TF) (h : ∀ u, (F : ℝ → ℂ) u = a.f u + I * b.f u) :
    Uc F = U a + I • U b := by
  unfold Uc
  rw [parts_eq F a b h]

theorem Uc_add (F G : E) : Uc (F + G) = Uc F + Uc G := by
  obtain ⟨a, b, h⟩ := F.2
  obtain ⟨a', b', h'⟩ := G.2
  rw [Uc_eq F a b h, Uc_eq G a' b' h', Uc_eq (F + G) (a.add a') (b.add b') (fun u => by
    show (F : ℝ → ℂ) u + (G : ℝ → ℂ) u = ((a.f u + a'.f u : ℝ) : ℂ) + I * ((b.f u + b'.f u : ℝ) : ℂ)
    rw [h u, h' u]; push_cast; ring), U_add, U_add, smul_add]
  abel

theorem Uc_smul (c : ℂ) (F : E) : Uc (c • F) = c • Uc F := by
  obtain ⟨a, b, h⟩ := F.2
  rw [Uc_eq F a b h, Uc_eq (c • F) ((a.smul c.re).add (b.smul (-c.im)))
    ((a.smul c.im).add (b.smul c.re)) (fun u => by
      show c * (F : ℝ → ℂ) u = ((c.re * a.f u + -c.im * b.f u : ℝ) : ℂ)
        + I * ((c.im * a.f u + c.re * b.f u : ℝ) : ℂ)
      rw [h u]
      conv_lhs => rw [← Complex.re_add_im c]
      push_cast
      linear_combination ((c.im : ℂ) * (b.f u : ℂ)) * I_mul_I),
    U_add, U_add, U_smul, U_smul, U_smul, U_smul]
  ext ρ
  simp only [lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  conv_rhs => rw [← Complex.re_add_im c]
  push_cast
  linear_combination (-((c.im : ℂ) * (U b : H Z) ρ)) * I_mul_I

/-- `Uc` as a linear map. -/
noncomputable def UcL : E →ₗ[ℂ] H Z where
  toFun := Uc
  map_add' := Uc_add
  map_smul' := Uc_smul

end HilbertPolya

#print axioms HilbertPolya.UcL
