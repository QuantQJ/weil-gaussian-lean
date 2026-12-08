import Mathlib
open NumberField Ideal Polynomial
namespace GoldenDedekind
variable {K : Type*} [Field K] [NumberField K]

/-- No integer satisfies `n ^ 2 = n + 1`. -/
private lemma int_sq_ne_succ (n : ℤ) : n ^ 2 ≠ n + 1 := by
  intro h
  have h1 : n ≤ 1 := by nlinarith
  have h0 : 0 ≤ n := by nlinarith
  interval_cases n <;> omega

/-- A rational number that is integral over `ℤ` is an integer. -/
private lemma rat_int_of_isIntegral {q : ℚ} (h : IsIntegral ℤ q) : ∃ n : ℤ, (n : ℚ) = q := by
  obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.mp h
  exact ⟨n, by rw [← hn, eq_intCast]⟩

/-- In a quadratic number field, every integral element is in `ℤ + ℤ t` when `t ^ 2 = t + 1`. -/
private lemma isIntegral_of_ratCast {q : ℚ} (h : IsIntegral ℤ (q : K)) : IsIntegral ℤ q := by
  rw [← eq_ratCast (algebraMap ℚ K) q] at h
  obtain ⟨p, hm, hp⟩ := h
  refine ⟨p, hm, (algebraMap ℚ K).injective ?_⟩
  rw [map_zero, Polynomial.hom_eval₂, ← IsScalarTower.algebraMap_eq]
  exact hp

private lemma golden_key (h2 : Module.finrank ℚ K = 2) (t : K) (ht : t ^ 2 = t + 1)
    (hint : IsIntegral ℤ t) (z : K) (hz : IsIntegral ℤ z) :
    ∃ e d : ℤ, z = (e : K) + (d : K) * t := by
  -- `t` is not rational
  have htnot : ∀ q : ℚ, (q : K) ≠ t := by
    intro q hq
    have hq' : IsIntegral ℤ q := isIntegral_of_ratCast (hq ▸ hint)
    obtain ⟨n, rfl⟩ := rat_int_of_isIntegral hq'
    have h1 : (((n ^ 2 : ℤ) : ℚ) : K) = (((n + 1 : ℤ) : ℚ) : K) := by
      push_cast
      push_cast at hq
      rw [hq]
      exact ht
    exact int_sq_ne_succ n (Int.cast_injective (Rat.cast_injective h1))
  -- `{1, t}` spans `K` over `ℚ`
  have hLI : LinearIndependent ℚ ![(1 : K), t] :=
    (LinearIndependent.pair_iff' one_ne_zero).2 fun a ha => htnot a (by
      rw [← ha, Algebra.smul_def, mul_one, eq_ratCast])
  have hspan := hLI.span_eq_top_of_card_eq_finrank' (by simp [h2])
  have hzmem : z ∈ Submodule.span ℚ (Set.range ![(1 : K), t]) := hspan ▸ Submodule.mem_top
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp hzmem
  obtain ⟨a, b, hzab⟩ : ∃ a b : ℚ, z = (a : K) + (b : K) * t := by
    refine ⟨c 0, c 1, ?_⟩
    rw [← hc, Fin.sum_univ_two]
    simp [Algebra.smul_def]
  -- the coefficient `b` is an integer
  obtain ⟨d, hd⟩ : ∃ d : ℤ, (d : ℚ) = b := by
    by_cases hb : b = 0
    · exact ⟨0, by simp [hb]⟩
    have hbK : (b : K) ≠ 0 := Rat.cast_ne_zero.mpr hb
    set g : ℚ[X] := X ^ 2 - C (2 * a + b) * X + C (a ^ 2 + a * b - b ^ 2) with hg
    have hgmonic : g.Monic := by rw [hg]; monicity!
    have hgdeg : g.natDegree = 2 := by rw [hg]; compute_degree!
    have hg0 : aeval z g = 0 := by
      simp only [hg, map_sub, map_add, map_mul, map_pow, aeval_X, aeval_C, eq_ratCast]
      push_cast
      rw [hzab]
      linear_combination ((b : K) ^ 2) * ht
    have hznot : z ∉ (algebraMap ℚ K).range := by
      rintro ⟨q, hq⟩
      rw [eq_ratCast] at hq
      refine htnot ((q - a) / b) ?_
      push_cast
      field_simp
      linear_combination hq + hzab
    have hzQ : IsIntegral ℚ z := hz.tower_top
    have hdeg : 2 ≤ (minpoly ℚ z).natDegree := (minpoly.two_le_natDegree_iff hzQ).2 hznot
    have heq : g = minpoly ℚ z :=
      eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hzQ) hgmonic (minpoly.dvd ℚ z hg0)
        (hgdeg.le.trans hdeg)
    have hmap : minpoly ℚ z = (minpoly ℤ z).map (algebraMap ℤ ℚ) :=
      minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hz
    have hgp := heq.trans hmap
    have h1 : -(2 * a + b) = (((minpoly ℤ z).coeff 1 : ℤ) : ℚ) := by
      have := congrArg (fun p : ℚ[X] => p.coeff 1) hgp
      simp only [hg, coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C, coeff_map,
        eq_intCast] at this
      norm_num at this
      linarith
    have h0 : a ^ 2 + a * b - b ^ 2 = (((minpoly ℤ z).coeff 0 : ℤ) : ℚ) := by
      have := congrArg (fun p : ℚ[X] => p.coeff 0) hgp
      simp only [hg, coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C, coeff_map,
        eq_intCast] at this
      norm_num at this
      linarith
    set m1 : ℤ := (minpoly ℤ z).coeff 1
    set m0 : ℤ := (minpoly ℤ z).coeff 0
    have hsq : (5 * b) ^ 2 = ((5 * (m1 ^ 2 - 4 * m0) : ℤ) : ℚ) := by
      push_cast
      rw [← h1, ← h0]
      ring
    have hI : IsIntegral ℤ (5 * b) := by
      refine IsIntegral.of_pow two_pos ?_
      rw [hsq, ← eq_intCast (algebraMap ℤ ℚ)]
      exact isIntegral_algebraMap
    obtain ⟨c', hc'⟩ := rat_int_of_isIntegral hI
    have hc2 : c' ^ 2 = 5 * (m1 ^ 2 - 4 * m0) := by
      have : ((c' ^ 2 : ℤ) : ℚ) = ((5 * (m1 ^ 2 - 4 * m0) : ℤ) : ℚ) := by
        rw [← hsq, ← hc']
        push_cast
        ring
      exact Int.cast_injective this
    have h5 : (5 : ℤ) ∣ c' :=
      (Int.prime_iff_natAbs_prime.mpr (by norm_num)).dvd_of_dvd_pow (Dvd.intro _ hc2.symm)
    obtain ⟨d, rfl⟩ := h5
    refine ⟨d, ?_⟩
    push_cast at hc'
    linarith
  -- hence `a` is integral, so an integer
  have haK : (a : K) = z - (d : K) * t := by
    rw [hzab, ← hd]
    push_cast
    ring
  have hdI : IsIntegral ℤ (d : K) := by
    rw [← eq_intCast (algebraMap ℤ K)]
    exact isIntegral_algebraMap
  have haI : IsIntegral ℤ (a : K) := by
    rw [haK]
    exact hz.sub (hdI.mul hint)
  obtain ⟨e, he⟩ := rat_int_of_isIntegral (isIntegral_of_ratCast haI)
  refine ⟨e, d, ?_⟩
  rw [hzab, ← he, ← hd]
  push_cast
  ring

theorem golden_adjoin_eq_top (h2 : Module.finrank ℚ K = 2) (θ : 𝓞 K) (hθ : θ ^ 2 = θ + 1) :
    Algebra.adjoin ℤ {θ} = ⊤ := by
  refine eq_top_iff.2 fun x _ => ?_
  have ht : (algebraMap (𝓞 K) K θ) ^ 2 = algebraMap (𝓞 K) K θ + 1 := by
    rw [← map_pow, hθ, map_add, map_one]
  obtain ⟨e, d, h⟩ := golden_key h2 _ ht (RingOfIntegers.isIntegral_coe θ) _
    (RingOfIntegers.isIntegral_coe x)
  have hx : x = (e : 𝓞 K) + (d : 𝓞 K) * θ := by
    apply RingOfIntegers.coe_injective
    rw [h, map_add, map_mul, map_intCast, map_intCast]
  rw [hx]
  exact add_mem (intCast_mem _ e) (mul_mem (intCast_mem _ d) (Algebra.subset_adjoin rfl))

theorem golden_minpoly (θ : 𝓞 K) (hθ : θ ^ 2 = θ + 1) : minpoly ℤ θ = X ^ 2 - X - 1 := by
  have hint : IsIntegral ℤ θ := RingOfIntegers.isIntegral θ
  have hnot : θ ∉ (algebraMap ℤ (𝓞 K)).range := by
    rintro ⟨n, hn⟩
    rw [eq_intCast] at hn
    have h1 : ((n ^ 2 : ℤ) : 𝓞 K) = ((n + 1 : ℤ) : 𝓞 K) := by
      push_cast
      rw [hn]
      exact hθ
    exact int_sq_ne_succ n (Int.cast_injective h1)
  have hdeg : 2 ≤ (minpoly ℤ θ).natDegree := (minpoly.two_le_natDegree_iff hint).2 hnot
  have hdvd : minpoly ℤ θ ∣ (X ^ 2 - X - 1 : ℤ[X]) :=
    minpoly.isIntegrallyClosed_dvd hint (by simp [hθ])
  have hmonic : (X ^ 2 - X - 1 : ℤ[X]).Monic := by monicity!
  have hnat : (X ^ 2 - X - 1 : ℤ[X]).natDegree = 2 := by compute_degree!
  exact (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) hmonic hdvd (hnat.le.trans hdeg)).symm

end GoldenDedekind

#print axioms GoldenDedekind.golden_adjoin_eq_top
#print axioms GoldenDedekind.golden_minpoly
