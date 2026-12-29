import TwoPoint.DualBudget

/-! Projected characteristic functions, including arbitrary phases. -/
noncomputable section
open MeasureTheory ProbabilityTheory Real Finset Filter
open scoped RealInnerProductSpace
namespace TwoPoint
variable {B : ℝ} {n p k : ℕ}

namespace EntryLaw
variable (ν : EntryLaw B)
abbrev lazyRows (n : ℕ) := productLaw (ν.lazyLaw (1/4)) (Fin n)
instance lazyRows_probability : IsProbabilityMeasure (ν.lazyRows n) := by
  let := ν.lazy_probability (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num)
  unfold lazyRows productLaw
  infer_instance

theorem cosine_center (u : Col n) (d : ℝ) :
    (∫ X, cos (2*π*rowForm u X + d) ∂ν.lazyRows n) ≤ ∏ i, ν.lazyChar (1/4) (u i) := by
  rw [cos_average (by unfold rowForm; fun_prop)]
  apply (Complex.re_le_norm _).trans
  simp_rw [wave_add]
  rw [integral_mul_const,norm_mul,wave_norm,mul_one]
  let f := fun i (x : ℝ) => wave (2*π*u i*x)
  have he : ∀ X, wave (2*π*rowForm u X) = ∏ i, f i (X i) := by
    intro X
    simp only [rowForm,mul_sum,← mul_assoc,f,wave,Complex.ofReal_sum,sum_mul,Complex.exp_sum]
  simp_rw [he]
  let h : (0:ℝ) ≤ 1/4 := by norm_num
  let h' : (1:ℝ)/4 ≤ 1 := by norm_num
  let := ν.lazy_probability h h'
  unfold lazyRows productLaw
  rw [integral_fintype_prod_eq_prod f,norm_prod]
  apply prod_le_prod₀ (fun _ _ => norm_nonneg _)
  intro i _
  unfold f
  rw [ν.lazy_char h h',Complex.norm_real,Real.norm_of_nonneg (ν.lazy_bound h h' _).1]

end EntryLaw

theorem fourier_cos (u : Vec k) (d : ℝ) :
    (∫ g, cos (d + 2*π*fourierUnit*⟪g,u⟫) ∂stdGaussian (Vec k)) =
      exp (-‖u‖^2)*cos d := by
  have hw : 2*π*fourierUnit = √2 := by
    unfold fourierUnit
    rw [mul_div_cancel₀ _ (by positivity)]
  have h := gaussian_cos ((√2:ℝ) • u) d
  simp_rw [real_inner_smul_right,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,
    Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)] at h
  rw [hw,h,show -(2*‖u‖^2)/2 = -‖u‖^2 by ring]

set_option maxHeartbeats 700000 in
theorem EntryLaw.damped_cosine (ν : EntryLaw B) (U : Fin n → Vec k) (y : Col n) (d : ℝ) :
    (∫ X, exp (-‖synthesis U X‖^2)*cos (2*π*rowForm y X+d) ∂ν.lazyRows n) ≤
      ν.phaseAverage U y := by
  let f := fun z : Vec k × Col n => 2*π*rowForm (shiftRow y U fourierUnit z.1) z.2+d
  have hi := cos_integrable (f := f) (by unfold f rowForm shiftRow; fun_prop)
    ((stdGaussian (Vec k)).prod (ν.lazyRows n))
  have he (X : Col n) : (∫ g, cos (f (g,X)) ∂stdGaussian (Vec k)) =
      exp (-‖synthesis U X‖^2)*cos (2*π*rowForm y X+d) := by
    rw [← fourier_cos]
    apply integral_congr_ae
    filter_upwards with g
    unfold f
    rw [shiftRow_form]
    congr 1
    ring
  simp_rw [← he]
  rw [← integral_prod_symm _ hi,integral_prod _ hi]
  have hp := ν.lazyProd_integrable (μ := stdGaussian (Vec k))
    (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num)
    (u := shiftRow y U fourierUnit) (by unfold shiftRow; fun_prop)
  apply integral_mono hi.integral_prod_left hp
  intro g
  exact ν.cosine_center (shiftRow y U fourierUnit g) d
end TwoPoint
