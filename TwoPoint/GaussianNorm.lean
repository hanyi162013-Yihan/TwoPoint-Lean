import TwoPoint.Projection
import TwoPoint.Gaussian

/-! A norm-square moment for a standard Gaussian, including dimension zero. -/
noncomputable section
open MeasureTheory ProbabilityTheory Real Finset
namespace TwoPoint

theorem gaussian_square_moment :
    (∫ x : ℝ, exp (x^2/4) ∂gaussianReal 0 1) = √2 := by
  have he (x : ℝ) : gaussianPDFReal 0 1 x * exp (x^2/4) = √2 * gaussianPDFReal 0 2 x := by
    simp only [gaussianPDFReal,NNReal.coe_one,NNReal.coe_ofNat,sub_zero,mul_one,
      mul_assoc,← exp_add]
    rw [show -(x^2)/2+x^2/4 = -(x^2)/(2*2) by ring,← mul_assoc 2 π 2,Real.sqrt_mul (by positivity : 0 ≤ 2*π)]
    have hp := Real.pi_pos
    field_simp
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp_rw [smul_eq_mul,he]
  rw [integral_const_mul,integral_gaussianPDFReal_eq_one 0 (by norm_num),mul_one]

theorem gaussian_norm_moment (k : ℕ) :
    (∫ g, exp (‖g‖^2/4) ∂stdGaussian (Vec k)) = √2^k := by
  rw [← map_pi_eq_stdGaussian,integral_map (by fun_prop) (by fun_prop)]
  let f := fun (_ : Fin k) (x : ℝ) => exp (x^2/4)
  have he (g : Col k) : exp (‖column g‖^2/4) = ∏ i, f i (g i) := by
    rw [← coord_energy,sum_div,exp_sum]
    rfl
  change (∫ g, exp (‖column g‖^2/4) ∂productLaw (gaussianReal 0 1) (Fin k)) = _
  simp_rw [he]
  unfold productLaw
  rw [integral_fintype_prod_eq_prod f]
  simp only [f,gaussian_square_moment,prod_const,card_univ,Fintype.card_fin]

theorem gaussian_norm_integrable (k : ℕ) :
    Integrable (fun g => exp (‖g‖^2/4)) (stdGaussian (Vec k)) := by
  by_contra h
  have hh := gaussian_norm_moment k
  rw [integral_undef h] at hh
  exact (by positivity : 0 < (√2:ℝ)^k).ne hh
end TwoPoint
