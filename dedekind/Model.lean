import Mathlib
open Polynomial
namespace GoldenDedekind

theorem irreducible_X_sq_sub_five : Irreducible (X ^ 2 - C 5 : ℚ[X]) := by
  have hdeg : (X ^ 2 - C 5 : ℚ[X]).natDegree = 2 := natDegree_X_pow_sub_C
  refine (Polynomial.irreducible_iff_roots_eq_zero_of_degree_le_three (by rw [hdeg]) (by rw [hdeg]; norm_num)).mpr ?_
  refine Multiset.eq_zero_of_forall_notMem fun r hr => ?_
  have h : r ^ 2 = 5 := by
    have := (mem_roots'.mp hr).2
    simpa [sub_eq_zero] using this
  have h5 : IsSquare ((5 : ℕ) : ℚ) := ⟨r, by rw [← sq, h]; norm_num⟩
  rw [Rat.isSquare_natCast_iff] at h5
  obtain ⟨m, hm⟩ := h5
  have hm2 : m ≤ 2 := by nlinarith
  interval_cases m <;> omega

instance : Fact (Irreducible (X ^ 2 - C 5 : ℚ[X])) := ⟨irreducible_X_sq_sub_five⟩

/-- A concrete model of `ℚ(√5)`. -/
abbrev QSqrtFive : Type := AdjoinRoot (X ^ 2 - C 5 : ℚ[X])

noncomputable instance : NumberField QSqrtFive := inferInstance

theorem finrank_QSqrtFive : Module.finrank ℚ QSqrtFive = 2 := by
  have h := (AdjoinRoot.powerBasis (f := (X ^ 2 - C 5 : ℚ[X])) irreducible_X_sq_sub_five.ne_zero).finrank
  rw [h, AdjoinRoot.powerBasis_dim]
  exact natDegree_X_pow_sub_C

theorem root_sq : (AdjoinRoot.root (X ^ 2 - C 5 : ℚ[X])) ^ 2 = (5 : QSqrtFive) := by
  have h := AdjoinRoot.eval₂_root (X ^ 2 - C 5 : ℚ[X])
  simpa [sub_eq_zero] using h
end GoldenDedekind
