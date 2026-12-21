import HilbertPolya

/-!
# Conjugate zeros have the same order
-/

open Complex Filter Topology
open scoped ComplexConjugate
open Reduction PrincipalPartDischarge ZetaConj

namespace HilbertPolya

theorem zetaOrder_conj {ρ : ℂ} (hρ : IsNontrivialZero ρ) : zetaOrder (conj ρ) = zetaOrder ρ := by
  have hρ1 : ρ ≠ 1 := hρ.2.2
  have hc := isNontrivialZero_conj hρ
  have hc1 : conj ρ ≠ 1 := hc.2.2
  obtain ⟨g, hg, hg0, hfg⟩ := exists_factorization hρ1
  -- the reflected factor
  let g' : ℂ → ℂ := fun z => conj (g (conj z))
  have hcont : Tendsto (fun z : ℂ => conj z) (𝓝 (conj ρ)) (𝓝 ρ) := by
    have := (Complex.continuous_conj.tendsto (conj ρ))
    simpa using this
  have hdiff : ∀ᶠ z in 𝓝 (conj ρ), DifferentiableAt ℂ g (conj z) :=
    hcont.eventually (hg.eventually_analyticAt.mono fun z hz => hz.differentiableAt)
  have hg' : AnalyticAt ℂ g' (conj ρ) := by
    have hS : {z : ℂ | DifferentiableAt ℂ g (conj z)} ∈ 𝓝 (conj ρ) := hdiff
    refine DifferentiableOn.analyticAt (s := {z : ℂ | DifferentiableAt ℂ g (conj z)}) ?_ hS
    intro z hz
    exact (hasDerivAt_conj_comp_conj (f := g) hz.hasDerivAt).differentiableAt.differentiableWithinAt
  have hg'0 : g' (conj ρ) ≠ 0 := by
    show conj (g (conj (conj ρ))) ≠ 0
    rw [Complex.conj_conj]
    exact (map_ne_zero _).mpr hg0
  have hev : ∀ᶠ z in 𝓝 (conj ρ), riemannZeta z = (z - conj ρ) ^ zetaOrder ρ • g' z := by
    filter_upwards [hcont.eventually hfg] with z hz
    have h1 : riemannZeta z = conj (riemannZeta (conj z)) := by
      have := _root_.riemannZeta_conj (conj z)
      rw [Complex.conj_conj] at this
      exact this
    rw [h1, hz, smul_eq_mul]
    simp only [g', map_mul, map_pow, map_sub, Complex.conj_conj]
  have han : AnalyticAt ℂ riemannZeta (conj ρ) := analyticAt_riemannZeta_of_ne_one hc1
  have hord : analyticOrderAt riemannZeta (conj ρ) = (zetaOrder ρ : ℕ) :=
    (han.analyticOrderAt_eq_natCast).mpr ⟨g', hg', hg'0, hev⟩
  have h1 : zetaOrder (conj ρ) = (analyticOrderAt riemannZeta (conj ρ)).toNat := by
    unfold zetaOrder
    rw [dif_neg hc1]
  rw [h1, hord]
  simp

end HilbertPolya

#print axioms HilbertPolya.zetaOrder_conj
