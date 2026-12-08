import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.LSeries.Linearity
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.Tactic

/-!
Arithmetic bridge for the golden benchmark. `goldenL` is the actual analytic
product zeta * L(chi5), not a formal Euler product. Identification with a
number-field Dedekind zeta and a general Hecke explicit formula are separate
targets, not assumptions hidden in these statements.
-/
noncomputable section
open Complex
open scoped LSeries.notation
namespace FleetGoldenHeckeBridge

instance : Fact (Nat.Prime 5) := ⟨by norm_num⟩

def chi5 : DirichletCharacter ℂ 5 :=
  (quadraticChar (ZMod 5)).ringHomComp (Int.castRingHom ℂ)

lemma chi5_ne_one : chi5 ≠ 1 := by
  intro h
  obtain ⟨a, ha⟩ := quadraticChar_exists_neg_one (F := ZMod 5)
    (by rw [ZMod.ringChar_zmod_n]; norm_num)
  have ha0 : a ≠ 0 := by
    intro hz
    rw [hz, quadraticChar_zero] at ha
    norm_num at ha
  have hone : chi5 a = 1 := by rw [h, MulChar.one_apply (Ne.isUnit ha0)]
  simp only [chi5, MulChar.ringHomComp_apply, Int.coe_castRingHom, ha] at hone
  norm_num at hone

lemma chi5_primitive : chi5.IsPrimitive := by
  rcases (Nat.dvd_prime (by norm_num : Nat.Prime 5)).mp chi5.conductor_dvd_level with h | h
  · exact False.elim (chi5_ne_one (DirichletCharacter.eq_one_iff_conductor_eq_one.mpr h))
  · exact h

lemma chi5_values : chi5 0 = 0 ∧ chi5 1 = 1 ∧ chi5 2 = -1 ∧
    chi5 3 = -1 ∧ chi5 4 = 1 := by
  have h2 : ¬IsSquare (2 : ZMod 5) := by decide
  have h3 : ¬IsSquare (3 : ZMod 5) := by decide
  have h4 : IsSquare (4 : ZMod 5) := ⟨2, by decide⟩
  norm_num [chi5, MulChar.ringHomComp_apply, quadraticChar_apply,
    quadraticCharFun, h2, h3, h4]
  decide

def goldenL (s : ℂ) : ℂ := riemannZeta s * DirichletCharacter.LFunction chi5 s

def primeCoefficient {N : ℕ} (χ : DirichletCharacter ℂ N) (n : ℕ) : ℂ :=
  (1 + χ n) * (ArithmeticFunction.vonMangoldt n : ℂ)

theorem coefficient_prime_power (p m : ℕ) :
    primeCoefficient chi5 (p ^ m) =
      (1 + chi5 p ^ m) * (ArithmeticFunction.vonMangoldt (p ^ m) : ℂ) := by
  simp [primeCoefficient, map_pow]

theorem golden_zero_iff (s : ℂ) : goldenL s = 0 ↔
    riemannZeta s = 0 ∨ DirichletCharacter.LFunction chi5 s = 0 := by
  exact mul_eq_zero

theorem golden_strip_iff (d : ℝ) :
    (∀ s : ℂ, 0 < s.re → s.re < 1 → goldenL s = 0 → |s.re - 1/2| ≤ d) ↔
    (∀ s : ℂ, 0 < s.re → s.re < 1 → riemannZeta s = 0 → |s.re - 1/2| ≤ d) ∧
    (∀ s : ℂ, 0 < s.re → s.re < 1 →
      DirichletCharacter.LFunction chi5 s = 0 → |s.re - 1/2| ≤ d) := by
  simp only [golden_zero_iff, or_imp, forall_and]

theorem product_logDeriv {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    (hχ : χ ≠ 1) {s : ℂ} (hs : 1 < s.re) :
    -deriv (fun z => riemannZeta z * DirichletCharacter.LFunction χ z) s /
      (riemannZeta s * DirichletCharacter.LFunction χ s) =
      LSeries (primeCoefficient χ) s := by
  have hs1 : s ≠ 1 := by intro h; subst s; norm_num at hs
  have hz := riemannZeta_ne_zero_of_one_le_re hs.le
  have hl := DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) hs.le
  have hadd : primeCoefficient χ =
      (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) +
      ((fun n : ℕ => χ n) * (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ))) := by
    funext n
    simp [primeCoefficient, add_mul]
  rw [hadd, LSeries_add (ArithmeticFunction.LSeriesSummable_vonMangoldt hs)
    (DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ hs)]
  rw [ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs,
    DirichletCharacter.LSeries_twist_vonMangoldt_eq χ hs,
    ← DirichletCharacter.deriv_LFunction_eq_deriv_LSeries χ hs,
    ← DirichletCharacter.LFunction_eq_LSeries χ hs]
  rw [deriv_fun_mul (differentiableAt_riemannZeta hs1)
    (DirichletCharacter.differentiable_LFunction hχ s)]
  field_simp [hz, hl]
  ring

theorem golden_logDeriv {s : ℂ} (hs : 1 < s.re) :
    -deriv goldenL s / goldenL s = LSeries (primeCoefficient chi5) s :=
  product_logDeriv chi5 chi5_ne_one hs

end FleetGoldenHeckeBridge
