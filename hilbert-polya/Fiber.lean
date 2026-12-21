import Mathlib

/-!
# Separating frequencies in an absolutely convergent exponential sum

If `∑ₓ aₓ e^{i θₓ s} = 0` for every real `s`, with `∑ₓ ‖aₓ‖ < ∞`, then for every frequency `θ₀`
the coefficients with `θₓ = θ₀` sum to zero.
-/

open Complex Filter Topology

namespace HilbertPolya

lemma norm_natCast_add_one (N : ℕ) : ‖(N : ℂ) + 1‖ = (N : ℝ) + 1 := by
  rw [show ((N : ℂ) + 1) = ((N + 1 : ℕ) : ℂ) by push_cast; ring, Complex.norm_natCast]
  push_cast; ring

lemma cesaro_unit (w : ℂ) (hw : ‖w‖ = 1) :
    Tendsto (fun N : ℕ => ((N : ℂ) + 1)⁻¹ * ∑ k ∈ Finset.range (N + 1), w ^ k) atTop
      (𝓝 (if w = 1 then 1 else 0)) := by
  by_cases h : w = 1
  · subst h
    simp only [one_pow, Finset.sum_const, Finset.card_range, ite_true]
    refine tendsto_const_nhds.congr' (Eventually.of_forall fun N => ?_)
    have : ((N : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero N
    simp only [nsmul_eq_mul, mul_one]
    push_cast
    rw [inv_mul_cancel₀ this]
  · simp only [h, ite_false]
    have h2 : 0 < ‖w - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h)
    apply squeeze_zero_norm (a := fun N : ℕ => 2 / ‖w - 1‖ * ((N : ℝ) + 1)⁻¹)
    · intro N
      rw [geom_sum_eq h, norm_mul, norm_inv, norm_div, norm_natCast_add_one, mul_comm]
      have h1 : ‖w ^ (N + 1) - 1‖ ≤ 2 := by
        calc ‖w ^ (N + 1) - 1‖ ≤ ‖w ^ (N + 1)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
          _ = 2 := by rw [norm_pow, hw]; norm_num
      gcongr
    · have : Tendsto (fun N : ℕ => ((N : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa using this.const_mul (2 / ‖w - 1‖)

lemma exp_I_mul_ne_one {t : ℝ} (h0 : t ≠ 0) (h1 : |t| < 2 * Real.pi) : exp (I * (t : ℂ)) ≠ 1 := by
  intro h
  rw [Complex.exp_eq_one_iff] at h
  obtain ⟨k, hk⟩ := h
  have hre : t = k * (2 * Real.pi) := by
    have := congrArg Complex.im hk
    simpa using this
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hk1 : |(k : ℝ)| < 1 := by
    rw [hre, abs_mul, abs_of_pos hpi] at h1
    by_contra hc
    push Not at hc
    nlinarith [abs_nonneg (k : ℝ)]
  have hk0 : k = 0 := by
    have : |k| < 1 := by exact_mod_cast hk1
    exact Int.abs_lt_one_iff.mp this
  subst hk0
  simp at hre
  exact h0 hre

theorem tsum_fiber_eq_zero {ι : Type*} (a : ι → ℂ) (θ : ι → ℝ) (ha : Summable fun x => ‖a x‖)
    (h : ∀ s : ℝ, ∑' x, a x * exp (I * θ x * s) = 0) (θ0 : ℝ) :
    ∑' x, (if θ x = θ0 then a x else 0) = 0 := by
  classical
  have step1 : ∀ δ : ℝ,
      ∑' x, (if exp (I * (((θ x - θ0) * δ : ℝ) : ℂ)) = 1 then a x else 0) = 0 := by
    intro δ
    set w : ι → ℂ := fun x => exp (I * (((θ x - θ0) * δ : ℝ) : ℂ)) with hwdef
    have hw : ∀ x, ‖w x‖ = 1 := fun x => by
      simp only [hwdef]; rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I _
    have hzero : ∀ N : ℕ,
        ∑' x, a x * (((N : ℂ) + 1)⁻¹ * ∑ k ∈ Finset.range (N + 1), w x ^ k) = 0 := by
      intro N
      have hsum : ∀ k : ℕ, Summable fun x => a x * w x ^ k := fun k =>
        Summable.of_norm (by simpa [norm_mul, norm_pow, hw] using ha)
      have e : ∀ x, a x * (((N : ℂ) + 1)⁻¹ * ∑ k ∈ Finset.range (N + 1), w x ^ k)
          = ((N : ℂ) + 1)⁻¹ * ∑ k ∈ Finset.range (N + 1), a x * w x ^ k := by
        intro x
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by ring
      simp_rw [e]
      rw [tsum_mul_left, Summable.tsum_finsetSum (fun k _ => hsum k)]
      have hk0 : ∀ k ∈ Finset.range (N + 1), ∑' x, a x * w x ^ k = 0 := by
        intro k _
        have hk := h (δ * k)
        have e2 : ∀ x, a x * w x ^ k
            = exp (-(I * θ0 * ((δ * k : ℝ) : ℂ))) * (a x * exp (I * θ x * ((δ * k : ℝ) : ℂ))) := by
          intro x
          simp only [hwdef]
          rw [← Complex.exp_nat_mul]
          rw [show exp (-(I * θ0 * ((δ * k : ℝ) : ℂ))) * (a x * exp (I * θ x * ((δ * k : ℝ) : ℂ)))
              = a x * (exp (-(I * θ0 * ((δ * k : ℝ) : ℂ))) * exp (I * θ x * ((δ * k : ℝ) : ℂ))) by
            ring, ← Complex.exp_add]
          congr 2
          push_cast
          ring
        simp_rw [e2]
        rw [tsum_mul_left, hk, mul_zero]
      rw [Finset.sum_eq_zero hk0, mul_zero]
    have hlim := tendsto_tsum_of_dominated_convergence (𝓕 := atTop)
      (f := fun (N : ℕ) x => a x * (((N : ℂ) + 1)⁻¹ * ∑ k ∈ Finset.range (N + 1), w x ^ k))
      (g := fun x => if w x = 1 then a x else 0) (bound := fun x => ‖a x‖) ha ?_ ?_
    · simp_rw [hzero] at hlim
      exact tendsto_nhds_unique hlim tendsto_const_nhds
    · intro x
      have := (cesaro_unit (w x) (hw x)).const_mul (a x)
      convert this using 2
      split_ifs <;> simp
    · refine Eventually.of_forall fun N x => ?_
      rw [norm_mul]
      have hle : ‖((N : ℂ) + 1)⁻¹ * ∑ k ∈ Finset.range (N + 1), w x ^ k‖ ≤ 1 := by
        rw [norm_mul, norm_inv, norm_natCast_add_one]
        have hs : ‖∑ k ∈ Finset.range (N + 1), w x ^ k‖ ≤ (N : ℝ) + 1 := by
          calc ‖∑ k ∈ Finset.range (N + 1), w x ^ k‖
              ≤ ∑ k ∈ Finset.range (N + 1), ‖w x ^ k‖ := norm_sum_le _ _
            _ = (N : ℝ) + 1 := by simp [norm_pow, hw]
        have hpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
        rw [inv_mul_le_iff₀ hpos]
        simpa using hs
      calc ‖a x‖ * ‖((N : ℂ) + 1)⁻¹ * ∑ k ∈ Finset.range (N + 1), w x ^ k‖ ≤ ‖a x‖ * 1 := by
            gcongr
        _ = ‖a x‖ := mul_one _
  have hlim := tendsto_tsum_of_dominated_convergence (𝓕 := atTop)
    (f := fun (n : ℕ) x =>
      if exp (I * (((θ x - θ0) * ((n : ℝ) + 1)⁻¹ : ℝ) : ℂ)) = 1 then a x else 0)
    (g := fun x => if θ x = θ0 then a x else 0) (bound := fun x => ‖a x‖) ha ?_ ?_
  · simp_rw [step1] at hlim
    exact tendsto_nhds_unique hlim tendsto_const_nhds
  · intro x
    by_cases hx : θ x = θ0
    · simp [hx]
    · apply tendsto_const_nhds.congr'
      have hφ : θ x - θ0 ≠ 0 := sub_ne_zero.mpr hx
      have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
      have hev : ∀ᶠ n : ℕ in atTop, |θ x - θ0| < 2 * Real.pi * ((n : ℝ) + 1) := by
        obtain ⟨m, hm⟩ := exists_nat_gt (|θ x - θ0| / (2 * Real.pi))
        filter_upwards [eventually_ge_atTop m] with n hn
        have hmn : (m : ℝ) ≤ n := by exact_mod_cast hn
        have : |θ x - θ0| / (2 * Real.pi) < (n : ℝ) + 1 := by linarith
        rwa [div_lt_iff₀' hpi] at this
      filter_upwards [hev] with n hn
      have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      rw [if_neg hx, if_neg]
      refine exp_I_mul_ne_one (mul_ne_zero hφ (inv_ne_zero hpos.ne')) ?_
      rw [abs_mul, abs_inv, abs_of_pos hpos, ← div_eq_mul_inv, div_lt_iff₀ hpos]
      exact hn
  · refine Eventually.of_forall fun n x => ?_
    split_ifs
    · exact le_rfl
    · simp

end HilbertPolya

#print axioms HilbertPolya.tsum_fiber_eq_zero
