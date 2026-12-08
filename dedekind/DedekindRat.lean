import Mathlib

/-! # The Dedekind zeta function of `ℚ` is the Riemann zeta function (for `Re s > 1`) -/

open NumberField Ideal

namespace GoldenDedekind

theorem absNorm_span_natCast_rat (n : ℕ) : absNorm (span {(n : 𝓞 ℚ)}) = n := by
  have h : (n : 𝓞 ℚ) = algebraMap ℤ (𝓞 ℚ) (n : ℤ) := by simp
  rw [absNorm_span_singleton, h, Algebra.norm_algebraMap, RingOfIntegers.rank]
  simp

theorem eq_span_of_absNorm_rat {n : ℕ} (hn : n ≠ 0) (I : Ideal (𝓞 ℚ)) (hI : absNorm I = n) :
    I = span {(n : 𝓞 ℚ)} := by
  have hle : span {(n : 𝓞 ℚ)} ≤ I := by
    rw [span_singleton_le_iff_mem, ← hI]
    exact absNorm_mem I
  obtain ⟨J, hJ⟩ := Ideal.dvd_iff_le.mpr hle
  have hnorm := congrArg absNorm hJ
  rw [absNorm_span_natCast_rat, map_mul, hI] at hnorm
  have hJ1 : absNorm J = 1 := by
    have : n * 1 = n * absNorm J := by rw [mul_one]; exact hnorm
    exact (Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hn) this).symm
  rw [absNorm_eq_one_iff.mp hJ1, Ideal.mul_top] at hJ
  exact hJ.symm

theorem card_absNorm_rat {n : ℕ} (hn : n ≠ 0) :
    Nat.card {I : Ideal (𝓞 ℚ) // absNorm I = n} = 1 := by
  rw [Nat.card_eq_one_iff_unique]
  refine ⟨⟨fun I J => Subtype.ext ?_⟩, ⟨⟨span {(n : 𝓞 ℚ)}, absNorm_span_natCast_rat n⟩⟩⟩
  rw [eq_span_of_absNorm_rat hn I.1 I.2, eq_span_of_absNorm_rat hn J.1 J.2]

theorem dedekindZeta_rat {s : ℂ} (hs : 1 < s.re) : dedekindZeta ℚ s = riemannZeta s := by
  rw [← LSeries_one_eq_riemannZeta hs]
  refine LSeries_congr (fun {n} hn => ?_) s
  rw [card_absNorm_rat hn]
  simp

end GoldenDedekind

#print axioms GoldenDedekind.dedekindZeta_rat
