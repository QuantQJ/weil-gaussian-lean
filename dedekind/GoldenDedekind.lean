import Mathlib
import GoldenSeries
import IdealCount
import GoldenIntegers
import GoldenSplitting
import Model
import DedekindRat

/-!
# `ζ_K(s) = ζ(s) · L(s, χ₅)` for `K = ℚ(√5)`
-/

open NumberField Ideal Polynomial

namespace GoldenDedekind

open GoldenSeries

variable {K : Type*} [Field K] [NumberField K]

theorem chi5_natCast (n : ℕ) :
    chi5 (n : ZMod 5) = ((quadraticChar (ZMod 5) (n : ZMod 5) : ℤ) : ℂ) := rfl

/-- `n ↦ χ₅(n)` as an arithmetic function. -/
noncomputable def chiArith : ArithmeticFunction ℂ :=
  ⟨fun n => chi5 (n : ZMod 5), by rw [Nat.cast_zero]; exact MulChar.map_zero chi5⟩

theorem chiArith_apply (n : ℕ) : chiArith n = chi5 (n : ZMod 5) := rfl

theorem chiArith_isMultiplicative : chiArith.IsMultiplicative :=
  ⟨by simp [chiArith_apply], fun {m n} _ => by simp [chiArith_apply]⟩

theorem divSum_eq (n : ℕ) :
    divSum n = ((ArithmeticFunction.zeta : ArithmeticFunction ℂ) * chiArith) n := by
  rw [ArithmeticFunction.coe_zeta_mul_apply]
  rfl

theorem divSum_mul {m n : ℕ} (h : m.Coprime n) : divSum (m * n) = divSum m * divSum n := by
  simp only [divSum_eq]
  exact (ArithmeticFunction.isMultiplicative_zeta.natCast.mul
    chiArith_isMultiplicative).map_mul_of_coprime h

theorem divSum_prime_pow {p : ℕ} (hp : p.Prime) (k : ℕ) :
    divSum (p ^ k) = ∑ j ∈ Finset.range (k + 1), (chi5 (p : ZMod 5)) ^ j := by
  rw [divSum, Nat.divisors_prime_pow hp, Finset.sum_map]
  simp

theorem sum_neg_one_pow (k : ℕ) :
    ∑ j ∈ Finset.range (k + 1), (-1 : ℂ) ^ j = if 2 ∣ k then 1 else 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    by_cases h : 2 ∣ k
    · have h' : ¬ 2 ∣ k + 1 := by omega
      have ho : Odd (k + 1) := by rw [Nat.odd_iff]; omega
      simp [h, h', ho.neg_one_pow]
    · have h' : 2 ∣ k + 1 := by omega
      have he : Even (k + 1) := by rw [Nat.even_iff]; omega
      simp [h, h', he.neg_one_pow]

theorem idealCount_prime_pow (h2 : Module.finrank ℚ K = 2) (θ : 𝓞 K) (hθ : θ ^ 2 = θ + 1)
    {p : ℕ} (hp : p.Prime) (k : ℕ) : (idealCount K (p ^ k) : ℂ) = divSum (p ^ k) := by
  have : Fact p.Prime := ⟨hp⟩
  have hadj := golden_adjoin_eq_top h2 θ hθ
  have hmin := golden_minpoly θ hθ
  rw [divSum_prime_pow hp, chi5_natCast]
  by_cases h5 : (p : ZMod 5) = 0
  · have hp5 : p = 5 :=
      ((Nat.prime_dvd_prime_iff_eq (by norm_num) hp).mp ((ZMod.natCast_eq_zero_iff p 5).mp h5)).symm
    subst hp5
    obtain ⟨P, hS, hN⟩ := ramified_five θ hadj hmin
    rw [idealCount_prime_pow_of_unique K hp (d := 1) one_pos hS (by simpa using hN) k,
      quadraticChar_eq_zero_iff.mpr h5]
    simp [Finset.sum_range_succ']
  · rcases quadraticChar_dichotomy h5 with h | h
    · obtain ⟨P₁, P₂, hne, hS, h₁, h₂⟩ := split_of_chi_one θ hadj hmin p h
      rw [idealCount_prime_pow_of_two K hp hne hS h₁ h₂ k, h]
      simp
    · obtain ⟨P, hS, hN⟩ := inert_of_chi_neg_one θ hadj hmin p h
      rw [idealCount_prime_pow_of_unique K hp (d := 2) two_pos hS hN k, h]
      push_cast
      exact (sum_neg_one_pow k).symm

theorem idealCount_eq_divSum (h2 : Module.finrank ℚ K = 2) (θ : 𝓞 K) (hθ : θ ^ 2 = θ + 1) :
    ∀ n : ℕ, n ≠ 0 → (idealCount K n : ℂ) = divSum n := by
  intro n
  induction n using Nat.recOnPosPrimePosCoprime with
  | prime_pow p k hp hk => intro _; exact idealCount_prime_pow h2 θ hθ hp k
  | zero => intro h; exact absurd rfl h
  | one =>
    intro _
    simpa using idealCount_prime_pow h2 θ hθ Nat.prime_two 0
  | coprime a b ha hb hab iha ihb =>
    intro _
    rw [idealCount_mul K hab, divSum_mul hab, Nat.cast_mul, iha (by omega), ihb (by omega)]

/-- **The Dedekind zeta function of `ℚ(√5)`.** Let `K` be a number field of degree 2 over `ℚ`
containing a square root of 5. Then for `Re s > 1`,
`ζ_K(s) = ζ(s) · L(s, χ₅)`, where `χ₅` is the quadratic character modulo 5. -/
theorem dedekindZeta_eq_zeta_mul_L (h2 : Module.finrank ℚ K = 2) (x : K) (hx : x ^ 2 = 5)
    {s : ℂ} (hs : 1 < s.re) :
    dedekindZeta K s = riemannZeta s * DirichletCharacter.LFunction chi5 s := by
  have hrel : ((1 + x) / 2) ^ 2 = (1 + x) / 2 + 1 := by
    field_simp
    linear_combination hx
  have hint : IsIntegral ℤ ((1 + x) / 2) := by
    refine ⟨X ^ 2 - X - 1, by monicity!, ?_⟩
    simp [hrel]
  let θ : 𝓞 K := ⟨(1 + x) / 2, hint⟩
  have hθ : θ ^ 2 = θ + 1 := RingOfIntegers.ext hrel
  exact LSeries_eq_zeta_mul_L _ (fun n hn => idealCount_eq_divSum h2 θ hθ n hn) hs

/-- The statement for the concrete model `ℚ[X]/(X² − 5)`. -/
theorem dedekindZeta_QSqrtFive {s : ℂ} (hs : 1 < s.re) :
    dedekindZeta QSqrtFive s = riemannZeta s * DirichletCharacter.LFunction chi5 s :=
  dedekindZeta_eq_zeta_mul_L finrank_QSqrtFive _ root_sq hs

theorem chi5_ne_one : chi5 ≠ 1 := by
  intro h
  have h2 : chi5 ((2 : ℕ) : ZMod 5) = 1 := by
    rw [h]
    exact MulChar.one_apply (by decide)
  rw [chi5_natCast] at h2
  have h3 : quadraticChar (ZMod 5) ((2 : ℕ) : ZMod 5) = -1 := by decide
  rw [h3] at h2
  norm_num at h2

/-- The quotient `ζ_K / ζ_ℚ` is entire for `K = ℚ(√5)`: it is `L(s, χ₅)`.
This is the case `k = ℚ`, `K = ℚ(√5)` of the quotient form of Dedekind's conjecture. -/
theorem dedekind_quotient (h2 : Module.finrank ℚ K = 2) (x : K) (hx : x ^ 2 = 5) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧
      ∀ s : ℂ, 1 < s.re → g s * dedekindZeta ℚ s = dedekindZeta K s :=
  ⟨DirichletCharacter.LFunction chi5, DirichletCharacter.differentiable_LFunction chi5_ne_one,
    fun s hs => by rw [dedekindZeta_rat hs, dedekindZeta_eq_zeta_mul_L h2 x hx hs, mul_comm]⟩

end GoldenDedekind

#print axioms GoldenDedekind.dedekindZeta_eq_zeta_mul_L
#print axioms GoldenDedekind.dedekindZeta_QSqrtFive
#print axioms GoldenDedekind.dedekind_quotient
