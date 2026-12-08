import FleetWeilPositivity
import FleetDaneshShortSupport

noncomputable section
open MeasureTheory Set
open scoped Real ContDiff ArithmeticFunction
namespace FleetDaneshArithmeticKernel
open FleetWeilCriterion

/-- The physical archimedean weight on the positive half-line. -/
def archWeight (u : ℝ) : ℝ := Real.exp (-u/2) / (1-Real.exp (-2*u))

/-- The finite moving-interval arithmetic expression, independent of zeros. -/
def arithmeticRHS (lo hi : ℝ) (k : ℝ → ℝ) : ℝ :=
  (∫ u in lo..hi, k u * (Real.exp (u/2) + Real.exp (-u/2) - archWeight u)) -
    ∑ n ∈ Finset.Icc ⌈Real.exp lo⌉₊ ⌊Real.exp hi⌋₊,
      (Λ n / Real.sqrt n) * k (Real.log n)

lemma vanish_of_notMem {k : ℝ → ℝ} {lo hi x : ℝ}
    (hs : ∀ u, k u ≠ 0 → u ∈ Icc lo hi) (hx : x ∉ Icc lo hi) : k x = 0 := by
  by_contra hn
  exact hx (hs x hn)

lemma vanish_nonpos {k : ℝ → ℝ} {lo hi x : ℝ} (hlo : 0 < lo)
    (hs : ∀ u, k u ≠ 0 → u ∈ Icc lo hi) (hx : x ≤ 0) : k x = 0 := by
  apply vanish_of_notMem hs
  intro hm
  linarith [hm.1]

lemma vanish_radius {k : ℝ → ℝ} {lo hi : ℝ} (hlo : 0 < lo)
    (hs : ∀ u, k u ≠ 0 → u ∈ Icc lo hi) : ∀ u, hi < |u| → k u = 0 := by
  intro u hu
  apply vanish_of_notMem hs
  intro hm
  rw [abs_of_pos (lt_of_lt_of_le hlo hm.1)] at hu
  linarith [hm.2]

lemma integral_supported {k : ℝ → ℝ} {lo hi : ℝ} (hle : lo ≤ hi)
    (hs : ∀ u, k u ≠ 0 → u ∈ Icc lo hi) (w : ℝ → ℝ) :
    (∫ u, k u*w u) = ∫ u in lo..hi, k u*w u := by
  rw [intervalIntegral.integral_of_le hle, ← integral_Icc_eq_integral_Ioc]
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro u hu
  rw [vanish_of_notMem hs hu, zero_mul]

lemma archWeight_eq (u : ℝ) :
    Real.exp (u/2)/(Real.exp u - Real.exp (-u)) = archWeight u := by
  have he : Real.exp (u/2) = Real.exp (-u/2)*Real.exp u := by
    rw [← Real.exp_add]; congr 1; ring
  have he' : Real.exp (-u) = Real.exp u * Real.exp (-2*u) := by
    rw [← Real.exp_add]; congr 1; ring
  unfold archWeight
  rw [he, he']
  rw [show Real.exp u - Real.exp u * Real.exp (-2*u) =
    (1-Real.exp (-2*u))*Real.exp u by ring]
  rw [mul_div_mul_right _ _ (Real.exp_ne_zero u)]

lemma weilIntegrand_eq {k : ℝ → ℝ} {lo hi u : ℝ} (hlo : 0 < lo)
    (hs : ∀ x, k x ≠ 0 → x ∈ Icc lo hi) (hu : 0 < u) :
    weilIntegrand k u = k u * archWeight u := by
  unfold weilIntegrand
  rw [vanish_nonpos hlo hs (by linarith : -u ≤ 0), vanish_nonpos hlo hs le_rfl]
  simp only [mul_zero, add_zero, sub_zero, mul_div_assoc, archWeight_eq]

lemma weilArchimedean_eq_integral {k : ℝ → ℝ} {lo hi : ℝ}
    (hlo : 0 < lo) (hle : lo ≤ hi)
    (hs : ∀ u, k u ≠ 0 → u ∈ Icc lo hi) :
    weilArchimedean k = ∫ u in lo..hi, k u * archWeight u := by
  rw [weilArchimedean_eq, vanish_nonpos hlo hs le_rfl, mul_zero, zero_add]
  rw [setIntegral_congr_fun measurableSet_Ioi (fun u hu => weilIntegrand_eq hlo hs hu)]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
  · exact integral_supported hle hs _
  · intro u hu
    rw [vanish_nonpos hlo hs (by simpa using hu), zero_mul]

lemma vonMangoldtSum_eq_finite {k : ℝ → ℝ} {lo hi : ℝ}
    (hlo : 0 < lo) (hs : ∀ u, k u ≠ 0 → u ∈ Icc lo hi) :
    FleetWeilNonArch.vonMangoldtSum k =
      ∑ n ∈ Finset.Icc ⌈Real.exp lo⌉₊ ⌊Real.exp hi⌋₊,
        (Λ n / Real.sqrt n) * k (Real.log n) := by
  have hnneg (n : ℕ) : k (-Real.log n) = 0 := by
    apply vanish_nonpos hlo hs
    by_cases hn : n = 0
    · simp [hn]
    · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
      exact neg_nonpos.mpr (Real.log_nonneg hn1)
  unfold FleetWeilNonArch.vonMangoldtSum
  simp_rw [hnneg, add_zero, Real.rpow_neg (Nat.cast_nonneg _), ← Real.sqrt_eq_rpow,
    ← div_eq_mul_inv]
  apply tsum_eq_sum
  intro n hn
  by_cases hk : k (Real.log n) = 0
  · rw [hk, mul_zero]
  exfalso
  apply hn
  have hm := hs (Real.log n) hk
  have hn0 : n ≠ 0 := by
    intro he
    simp [he] at hm
    linarith [hm.1]
  have hnpos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn0
  rw [Finset.mem_Icc, Nat.ceil_le, Nat.le_floor_iff (Real.exp_pos hi).le]
  exact ⟨(Real.le_log_iff_exp_le hnpos).mp hm.1, (Real.log_le_iff_le_exp hnpos).mp hm.2⟩

lemma continuousOn_archWeight {lo hi : ℝ} (hlo : 0 < lo) :
    ContinuousOn archWeight (Icc lo hi) := by
  unfold archWeight
  apply ContinuousOn.div (by fun_prop) (by fun_prop)
  intro u hu
  have hu0 : 0 < u := lt_of_lt_of_le hlo hu.1
  have he : Real.exp (-2*u) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  linarith

/-- The Weil explicit-formula right side for a test supported in a positive interval
is exactly the finite arithmetic expression on that interval. -/
theorem weil_rhs_eq_arithmetic {k : ℝ → ℝ} {lo hi : ℝ}
    (hsm : ContDiff ℝ ∞ k) (hlo : 0 < lo) (hle : lo ≤ hi)
    (hs : ∀ u, k u ≠ 0 → u ∈ Icc lo hi) :
    (∫ u, k u*Real.exp (-u/2)) + (∫ u, k u*Real.exp (u/2)) - weilSum k =
      arithmeticRHS lo hi k := by
  have hprime : (∑' p : Nat.Primes, weilNonArchimedean p k) =
      FleetWeilNonArch.vonMangoldtSum k :=
    FleetWeilNonArch.sum_weilNonArchimedean_eq (vanish_radius hlo hs)
  have hplus : IntervalIntegrable (fun u => k u*Real.exp (u/2)) volume lo hi :=
    (hsm.continuous.mul (by fun_prop)).intervalIntegrable _ _
  have hminus : IntervalIntegrable (fun u => k u*Real.exp (-u/2)) volume lo hi :=
    (hsm.continuous.mul (by fun_prop)).intervalIntegrable _ _
  have harch : IntervalIntegrable (fun u => k u*archWeight u) volume lo hi :=
    (hsm.continuous.continuousOn.mul (continuousOn_archWeight hlo)).intervalIntegrable_of_Icc hle
  unfold weilSum arithmeticRHS
  rw [hprime, vonMangoldtSum_eq_finite hlo hs, weilArchimedean_eq_integral hlo hle hs,
    integral_supported hle hs (fun u => Real.exp (-u/2)),
    integral_supported hle hs (fun u => Real.exp (u/2))]
  have he : (fun u => k u * (Real.exp (u/2) + Real.exp (-u/2) - archWeight u)) =
      fun u => (k u*Real.exp (u/2) + k u*Real.exp (-u/2)) - k u*archWeight u := by
    funext u; ring
  rw [he, intervalIntegral.integral_sub (hplus.add hminus) harch,
    intervalIntegral.integral_add hplus hminus]
  ring

end FleetDaneshArithmeticKernel
