import TwoPoint.FresnelKernel
/-! One constant for the Gaussian main term and an explicit power of
the regularizing scale for the additive error. -/
noncomputable section
open Real MeasureTheory Filter
namespace TwoPoint.Uniform.Fresnel
variable {z : ℂ} {a : ℝ} {p k : ℕ}
variable {D : ℝ}

def major (a t : ℝ) := 17^16 * (1+|t|)^17 * exp (-a*t^2)
theorem major_pos (a t : ℝ) : 0 < major a t := by unfold major; positivity

theorem major_integrable (ha : 0 < a) : Integrable (major a) := by
  have h := (integrable_rpow_mul_exp_neg_mul_sq ha
    (show (-1:ℝ) < (↑(17:ℕ):ℝ) by norm_num)).norm
  have h' := (integrable_exp_neg_mul_sq ha).add h
  apply (h'.const_mul ((17:ℝ)^16*2^17)).mono' (by unfold major; fun_prop)
  filter_upwards with t
  rw [Real.norm_of_nonneg (major_pos _ _).le,Pi.add_apply,Real.norm_eq_abs,Real.rpow_natCast,
    abs_mul,abs_pow,abs_of_pos (exp_pos _)]
  have he : (1+|t|)^17 ≤ 2^17*(1+|t|^17) := by
    rcases le_total |t| 1 with ht|ht
    · exact (pow_le_pow_left₀ (by positivity) (show 1+|t| ≤ 2 by linarith) 17).trans
        (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (by positivity)))
    apply (pow_le_pow_left₀ (by positivity) (show 1+|t| ≤ 2*|t| by linarith) 17).trans
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity)
  unfold major
  linarith [mul_le_mul_of_nonneg_right he (exp_pos (-a*t^2)).le]

def factor (a : ℝ) := 1+∫ t, major a t
theorem factor_one (a : ℝ) : 1 ≤ factor a :=
  le_add_of_nonneg_right (integral_nonneg fun t => (major_pos _ t).le)

theorem major_bound (hd : 1 ≤ D) (ha : 1 ≤ a*D^2) :
    (∫ t, major a t) ≤ D^18 * factor 1 := by
  have hp := zero_lt_one.trans_le hd
  have hp' : 0 < a := pos_of_mul_pos_left (zero_lt_one.trans_le ha) (sq_nonneg _)
  have hi := (integrable_comp_mul_left_iff (major 1) (inv_ne_zero hp.ne')).mpr
    (major_integrable zero_lt_one)
  apply le_trans (b := ∫ t : ℝ, D^17*major 1 (D⁻¹*t))
  · apply integral_mono (major_integrable hp') (hi.const_mul _)
    intro t
    unfold major
    have ht : 1+|t| ≤ D*(1+|D⁻¹*t|) := by
      rw [abs_mul,abs_inv,abs_of_pos hp,mul_add,mul_one,mul_inv_cancel_left₀ hp.ne']
      linarith
    have ht' : -(1:ℝ)*(D⁻¹*t)^2 ≥ -a*t^2 := by
      rw [mul_pow,inv_pow]
      have hy := (inv_le_iff_one_le_mul₀ (by positivity : 0 < D^2)).mpr ha
      linarith [mul_le_mul_of_nonneg_right hy (sq_nonneg t)]
    apply (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ht 17)
      (by positivity)) (exp_le_exp.mpr ht') (exp_pos _).le (by positivity)).trans
    rw [mul_pow]
    exact le_of_eq (by ring)
  rw [integral_const_mul,Measure.integral_comp_mul_left,inv_inv,abs_of_pos hp,smul_eq_mul,← mul_assoc,
    ← pow_succ]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity)
end TwoPoint.Uniform.Fresnel
