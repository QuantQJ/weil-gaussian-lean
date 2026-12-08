import Mathlib

/-!
# The Dirichlet series side of `ζ_{ℚ(√5)} = ζ · L(χ₅)`

`chi5` is the quadratic character modulo 5 (the definition of `FleetGoldenHeckeBridge.chi5`).
If `a n = ∑_{d ∣ n} χ₅(d)` for all `n ≠ 0`, then `LSeries a s = ζ(s) · L(s, χ₅)` for `Re s > 1`.
-/

open scoped LSeries.notation

namespace GoldenSeries

instance : Fact (Nat.Prime 5) := ⟨by norm_num⟩

/-- The quadratic character modulo 5, with complex values. -/
noncomputable def chi5 : DirichletCharacter ℂ 5 :=
  (quadraticChar (ZMod 5)).ringHomComp (Int.castRingHom ℂ)

/-- The divisor sum `∑_{d ∣ n} χ₅(d)`. -/
noncomputable def divSum (n : ℕ) : ℂ := ∑ d ∈ n.divisors, chi5 (d : ZMod 5)

theorem convolution_one_chi5 (n : ℕ) :
    ((1 : ℕ → ℂ) ⍟ (fun m : ℕ => chi5 (m : ZMod 5))) n = divSum n := by
  rw [LSeries.convolution_def, divSum]
  show ∑ p ∈ n.divisorsAntidiagonal, (1 : ℕ → ℂ) p.1 * chi5 (p.2 : ZMod 5) = _
  rw [Nat.sum_divisorsAntidiagonal' (f := fun x y => (1 : ℕ → ℂ) x * chi5 (y : ZMod 5))]
  simp

/-- A sequence with `a n = ∑_{d ∣ n} χ₅(d)` has Dirichlet series `ζ(s) · L(s, χ₅)` on `Re s > 1`. -/
theorem LSeries_eq_zeta_mul_L (a : ℕ → ℂ) (h : ∀ n, n ≠ 0 → a n = divSum n) {s : ℂ}
    (hs : 1 < s.re) :
    LSeries a s = riemannZeta s * DirichletCharacter.LFunction chi5 s := by
  have h1 : LSeries a s = LSeries ((1 : ℕ → ℂ) ⍟ (fun m : ℕ => chi5 (m : ZMod 5))) s :=
    LSeries_congr (fun {n} hn => by rw [h n hn, convolution_one_chi5]) s
  rw [h1, LSeries_convolution' ((LSeriesSummable_one_iff).mpr hs)
    (DirichletCharacter.LSeriesSummable_of_one_lt_re chi5 hs),
    LSeries_one_eq_riemannZeta hs, DirichletCharacter.LFunction_eq_LSeries chi5 hs]

end GoldenSeries

#print axioms GoldenSeries.LSeries_eq_zeta_mul_L
