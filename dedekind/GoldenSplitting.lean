import Mathlib
import GoldenSeries

/-!
# Splitting of rational primes in `ℤ[θ]`, `θ² = θ + 1`

Via Kummer–Dedekind, the primes of `𝓞 K` over `p` correspond to the monic irreducible factors of
`X² - X - 1` modulo `p`; these are read off from the quadratic character modulo 5.
-/

open NumberField Ideal Polynomial

namespace GoldenDedekind

open RingOfIntegers NumberField.Ideal UniqueFactorizationMonoid

/-! ### Polynomial facts over a field -/

section Poly

variable {F : Type*} [Field F]

private lemma gold_monic : (X ^ 2 - X - 1 : F[X]).Monic := by
  rw [sub_sub]
  apply monic_X_pow_sub
  rw [← C_1, degree_X_add_C]
  exact_mod_cast one_lt_two

private lemma gold_natDegree : (X ^ 2 - X - 1 : F[X]).natDegree = 2 := by
  compute_degree!

private lemma gold_factor {r : F} (hr : r ^ 2 - r - 1 = 0) :
    (X ^ 2 - X - 1 : F[X]) = (X - C r) * (X - C (1 - r)) := by
  have hc : (C r) ^ 2 = C r + 1 := by
    rw [← C_pow, ← C_1, ← C_add]
    congr 1
    linear_combination hr
  rw [C_sub, C_1]
  linear_combination hc

private lemma gold_irreducible (h : ∀ r : F, r ^ 2 - r - 1 ≠ 0) :
    Irreducible (X ^ 2 - X - 1 : F[X]) := by
  rw [gold_monic.irreducible_iff_roots_eq_zero_of_degree_le_three
    (by rw [gold_natDegree]) (by rw [gold_natDegree]; norm_num)]
  rw [Multiset.eq_zero_iff_forall_notMem]
  intro r hr
  rw [mem_roots gold_monic.ne_zero] at hr
  apply h r
  simpa [IsRoot] using hr

end Poly

/-! ### Arithmetic in `ZMod p` -/

section Arith

variable {p : ℕ} [Fact p.Prime]

private lemma two_ne_zero_of_ne (hp2 : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  intro h
  have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at h'
  exact hp2 ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp h')

private lemma five_ne_zero_of_ne (hp5 : p ≠ 5) : (5 : ZMod p) ≠ 0 := by
  intro h
  have h' : ((5 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at h'
  exact hp5 ((Nat.prime_dvd_prime_iff_eq Fact.out (by norm_num)).mp h')

private lemma cast_ne_zero_of_ne (hp5 : p ≠ 5) : (p : ZMod 5) ≠ 0 := by
  intro h
  rw [ZMod.natCast_eq_zero_iff] at h
  exact hp5 ((Nat.prime_dvd_prime_iff_eq (by norm_num) Fact.out).mp h).symm

private lemma not_isSquare_two : ¬ IsSquare (2 : ZMod 5) := by
  rintro ⟨r, hr⟩
  revert r
  decide

private lemma five_cast : ((5 : ℕ) : ZMod 5) = 0 := by decide

private lemma no_root_two : ∀ r : ZMod 2, r ^ 2 - r - 1 ≠ 0 := by decide

private lemma isSquare_five_iff (hp2 : p ≠ 2) :
    IsSquare (p : ZMod 5) ↔ IsSquare (5 : ZMod p) := by
  have := ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (p := 5) (q := p) (by norm_num) hp2
  simpa using this

private lemma root_of_isSquare (hp2 : p ≠ 2) (h : IsSquare (5 : ZMod p)) :
    ∃ r : ZMod p, r ^ 2 - r - 1 = 0 := by
  obtain ⟨s, hs⟩ := h
  have h2 := two_ne_zero_of_ne hp2
  refine ⟨(s + 1) / 2, ?_⟩
  field_simp
  linear_combination -hs

private lemma isSquare_of_root {r : ZMod p} (hr : r ^ 2 - r - 1 = 0) :
    IsSquare (5 : ZMod p) :=
  ⟨2 * r - 1, by linear_combination -4 * hr⟩

private lemma root_ne (hp5 : p ≠ 5) {r : ZMod p} (hr : r ^ 2 - r - 1 = 0) : r ≠ 1 - r := by
  intro h
  apply five_ne_zero_of_ne hp5
  have h0 : 2 * r - 1 = 0 := by linear_combination h
  have : (5 : ZMod p) = (2 * r - 1) ^ 2 := by linear_combination -4 * hr
  rw [this, h0]
  ring

end Arith

variable {K : Type*} [Field K] [NumberField K]

/-! ### From factors modulo `p` to primes over `p` -/

section Factors

variable {θ : 𝓞 K} {p : ℕ} [Fact p.Prime]

private lemma absNorm_of_factor (hp : ¬ p ∣ exponent θ) {Q : (ZMod p)[X]}
    (hQ : Q ∈ monicFactorsMod θ p) :
    absNorm ((primesOverSpanEquivMonicFactorsMod hp).symm ⟨Q, hQ⟩ : Ideal (𝓞 K)) =
      p ^ Q.natDegree := by
  rw [← inertiaDeg_primesOverSpanEquivMonicFactorsMod_symm_apply' hp hQ]
  have := natAbs_pow_inertiaDeg (p : ℤ)
    ((primesOverSpanEquivMonicFactorsMod hp).symm ⟨Q, hQ⟩ : Ideal (𝓞 K))
  simpa using this.symm

private lemma one_prime (hp : ¬ p ∣ exponent θ) {Q : (ZMod p)[X]}
    (h : monicFactorsMod θ p = {Q}) :
    ∃ P : Ideal (𝓞 K), primesOver (span {(p : ℤ)}) (𝓞 K) = {P} ∧
      absNorm P = p ^ Q.natDegree := by
  have hQ : Q ∈ monicFactorsMod θ p := by rw [h]; exact Finset.mem_singleton_self _
  refine ⟨((primesOverSpanEquivMonicFactorsMod hp).symm ⟨Q, hQ⟩ : Ideal (𝓞 K)), ?_,
    absNorm_of_factor hp hQ⟩
  ext P
  rw [Set.mem_singleton_iff]
  constructor
  · intro hP
    have hm := ((primesOverSpanEquivMonicFactorsMod hp) ⟨P, hP⟩).2
    replace hm := Finset.mem_singleton.mp ((Finset.ext_iff.mp h _).mp hm)
    have he : (primesOverSpanEquivMonicFactorsMod hp) ⟨P, hP⟩ = ⟨Q, hQ⟩ := Subtype.ext hm
    rw [← he, Equiv.symm_apply_apply]
  · rintro rfl
    exact ((primesOverSpanEquivMonicFactorsMod hp).symm ⟨Q, hQ⟩).2

private lemma two_primes (hp : ¬ p ∣ exponent θ) {Q₁ Q₂ : (ZMod p)[X]} (hne : Q₁ ≠ Q₂)
    (h : monicFactorsMod θ p = {Q₁, Q₂}) :
    ∃ P₁ P₂ : Ideal (𝓞 K), P₁ ≠ P₂ ∧ primesOver (span {(p : ℤ)}) (𝓞 K) = {P₁, P₂} ∧
      absNorm P₁ = p ^ Q₁.natDegree ∧ absNorm P₂ = p ^ Q₂.natDegree := by
  have hQ₁ : Q₁ ∈ monicFactorsMod θ p := by rw [h]; simp
  have hQ₂ : Q₂ ∈ monicFactorsMod θ p := by rw [h]; simp
  refine ⟨((primesOverSpanEquivMonicFactorsMod hp).symm ⟨Q₁, hQ₁⟩ : Ideal (𝓞 K)),
    ((primesOverSpanEquivMonicFactorsMod hp).symm ⟨Q₂, hQ₂⟩ : Ideal (𝓞 K)), ?_, ?_,
    absNorm_of_factor hp hQ₁, absNorm_of_factor hp hQ₂⟩
  · intro heq
    have := (primesOverSpanEquivMonicFactorsMod hp).symm.injective (Subtype.ext heq)
    exact hne (congrArg Subtype.val this)
  · ext P
    rw [Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro hP
      have hm := ((primesOverSpanEquivMonicFactorsMod hp) ⟨P, hP⟩).2
      replace hm := (Finset.ext_iff.mp h _).mp hm
      rw [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with hm | hm
      · left
        have he : (primesOverSpanEquivMonicFactorsMod hp) ⟨P, hP⟩ = ⟨Q₁, hQ₁⟩ := Subtype.ext hm
        rw [← he, Equiv.symm_apply_apply]
      · right
        have he : (primesOverSpanEquivMonicFactorsMod hp) ⟨P, hP⟩ = ⟨Q₂, hQ₂⟩ := Subtype.ext hm
        rw [← he, Equiv.symm_apply_apply]
    · rintro (rfl | rfl)
      · exact ((primesOverSpanEquivMonicFactorsMod hp).symm ⟨Q₁, hQ₁⟩).2
      · exact ((primesOverSpanEquivMonicFactorsMod hp).symm ⟨Q₂, hQ₂⟩).2

end Factors

section

variable (θ : 𝓞 K) (hadj : Algebra.adjoin ℤ {θ} = ⊤) (hmin : minpoly ℤ θ = X ^ 2 - X - 1)

omit [NumberField K] in
include hadj in
private lemma not_dvd_exp (p : ℕ) [Fact p.Prime] : ¬ p ∣ exponent θ := by
  rw [exponent_eq_one_iff.mpr hadj]
  exact (Fact.out : p.Prime).not_dvd_one

omit [NumberField K] in
include hmin in
private lemma map_minpoly (p : ℕ) [Fact p.Prime] :
    map (Int.castRingHom (ZMod p)) (minpoly ℤ θ) = X ^ 2 - X - 1 := by
  rw [hmin]
  simp

omit [NumberField K] in
include hmin in
private lemma factors_of_irreducible (p : ℕ) [Fact p.Prime]
    (hi : Irreducible (X ^ 2 - X - 1 : (ZMod p)[X])) :
    monicFactorsMod θ p = {X ^ 2 - X - 1} := by
  rw [monicFactorsMod, map_minpoly θ hmin p, normalizedFactors_irreducible hi,
    gold_monic.normalize_eq_self, Multiset.toFinset_singleton]

omit [NumberField K] in
include hmin in
private lemma factors_of_root (p : ℕ) [Fact p.Prime] {r : ZMod p} (hr : r ^ 2 - r - 1 = 0) :
    monicFactorsMod θ p = {X - C r, X - C (1 - r)} := by
  rw [monicFactorsMod, map_minpoly θ hmin p, gold_factor hr,
    normalizedFactors_mul (X_sub_C_ne_zero _) (X_sub_C_ne_zero _),
    normalizedFactors_irreducible (irreducible_X_sub_C _),
    normalizedFactors_irreducible (irreducible_X_sub_C _),
    (monic_X_sub_C _).normalize_eq_self, (monic_X_sub_C _).normalize_eq_self]
  ext Q
  simp

include hadj hmin

theorem split_of_chi_one (p : ℕ) [Fact p.Prime] (h : quadraticChar (ZMod 5) (p : ZMod 5) = 1) :
    ∃ P₁ P₂ : Ideal (𝓞 K), P₁ ≠ P₂ ∧ primesOver (span {(p : ℤ)}) (𝓞 K) = {P₁, P₂} ∧
      absNorm P₁ = p ∧ absNorm P₂ = p := by
  have hp5 : p ≠ 5 := by
    rintro rfl
    rw [five_cast, MulChar.map_zero] at h
    exact zero_ne_one h
  have hsq : IsSquare (p : ZMod 5) :=
    (quadraticChar_one_iff_isSquare (cast_ne_zero_of_ne hp5)).mp h
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact not_isSquare_two (by simpa using hsq)
  obtain ⟨r, hr⟩ := root_of_isSquare hp2 ((isSquare_five_iff hp2).mp hsq)
  have hne : (X - C r : (ZMod p)[X]) ≠ X - C (1 - r) := by
    intro heq
    exact root_ne hp5 hr (C_injective (sub_right_injective heq))
  obtain ⟨P₁, P₂, h12, hS, h1, h2⟩ :=
    two_primes (not_dvd_exp θ hadj p) hne (factors_of_root θ hmin p hr)
  refine ⟨P₁, P₂, h12, hS, ?_, ?_⟩
  · rw [h1, natDegree_X_sub_C, pow_one]
  · rw [h2, natDegree_X_sub_C, pow_one]

theorem inert_of_chi_neg_one (p : ℕ) [Fact p.Prime]
    (h : quadraticChar (ZMod 5) (p : ZMod 5) = -1) :
    ∃ P : Ideal (𝓞 K), primesOver (span {(p : ℤ)}) (𝓞 K) = {P} ∧ absNorm P = p ^ 2 := by
  have hnsq : ¬ IsSquare (p : ZMod 5) := quadraticChar_neg_one_iff_not_isSquare.mp h
  have hroot : ∀ r : ZMod p, r ^ 2 - r - 1 ≠ 0 := by
    by_cases hp2 : p = 2
    · subst hp2
      exact no_root_two
    · intro r hr
      exact hnsq ((isSquare_five_iff hp2).mpr (isSquare_of_root hr))
  obtain ⟨P, hS, hN⟩ := one_prime (not_dvd_exp θ hadj p)
    (factors_of_irreducible θ hmin p (gold_irreducible hroot))
  exact ⟨P, hS, by rw [hN, gold_natDegree]⟩

theorem ramified_five :
    ∃ P : Ideal (𝓞 K), primesOver (span {((5 : ℕ) : ℤ)}) (𝓞 K) = {P} ∧ absNorm P = 5 := by
  have hr : (3 : ZMod 5) ^ 2 - 3 - 1 = 0 := by decide
  have h13 : (1 : ZMod 5) - 3 = 3 := by decide
  have hF : monicFactorsMod θ 5 = {X - C (3 : ZMod 5)} := by
    rw [factors_of_root θ hmin 5 hr, h13]
    simp
  obtain ⟨P, hS, hN⟩ := one_prime (not_dvd_exp θ hadj 5) hF
  exact ⟨P, hS, by simpa using hN⟩

end

end GoldenDedekind

#print axioms GoldenDedekind.split_of_chi_one
#print axioms GoldenDedekind.inert_of_chi_neg_one
#print axioms GoldenDedekind.ramified_five
