import TwoPoint.RightSingular

/-! Gaussian integration of a rectangle in its right singular basis,
and switching to the transpose by the Gaussian characteristic function. -/
noncomputable section
open Real MeasureTheory ProbabilityTheory LinearMap Finset
open scoped RealInnerProductSpace
namespace TwoPoint
variable {n l : ℕ} {d : ℝ}

theorem gaussian_quadratic_scalar (d : ℝ) :
    (∫ x : ℝ, exp (-d*x^2) ∂gaussianReal 0 1) = √(1/(1+2*d)) := by
  have h (x : ℝ) : gaussianPDFReal 0 1 x * exp (-d*x^2) =
      (√(2*π))⁻¹*exp (-(1/2+d)*x^2) := by
    simp only [gaussianPDFReal,NNReal.coe_one,mul_one,sub_zero,mul_assoc,← exp_add]
    congr 2
    ring
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp_rw [smul_eq_mul,h]
  rw [integral_const_mul,integral_gaussian,← Real.sqrt_inv,
    ← Real.sqrt_mul (by positivity)]
  congr 1
  have hp := Real.pi_pos
  rw [show 1+2*d = 2*(1/2+d) by ring,div_mul_eq_div_div]
  rw [← mul_div_assoc,show (2*π)⁻¹*π = 1/2 by field_simp]

theorem gaussian_gram (P : Fin l → Col n) (d : ℝ) :
    (∫ g, exp (-d*‖rectMap P g‖^2) ∂stdGaussian (Vec n)) =
      ∏ j : Fin n, √(1/(1+2*(d*((rectMap P).singularValues j)^2))) := by
  let e := rightBasis P
  let f := fun j : Fin n => fun x : ℝ => exp (-(d*((rectMap P).singularValues j)^2)*x^2)
  have he (x : Col n) : exp (-d*‖rectMap P (∑ j, x j • e j)‖^2) = ∏ j, f j (x j) := by
    rw [gram_norm,mul_sum,exp_sum]
    apply prod_congr rfl
    intro i _
    change exp (-d * (_ * ⟪e i,∑ j, x j • e j⟫^2)) = _
    rw [e.orthonormal.inner_right_sum x (mem_univ i)]
    unfold f
    congr 1
    ring
  rw [stdGaussian_eq_map_pi_orthonormalBasis e,integral_map (Measurable.aemeasurable (by fun_prop))
    (by have := (rectMap P).continuous_of_finiteDimensional; fun_prop)]
  simp_rw [he]
  rw [integral_fintype_prod_eq_prod f]
  simp only [f,gaussian_quadratic_scalar]

theorem gaussian_frequency (hd : 0 ≤ d) (v : Vec n) :
    (∫ g, cos (√(2*d)*⟪g,v⟫) ∂stdGaussian (Vec n)) = exp (-d*‖v‖^2) := by
  have h := gaussian_cos ((√(2*d)) • v) 0
  simp only [zero_add,real_inner_smul_right,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,
    Real.sq_sqrt (by positivity : 0 ≤ 2*d),cos_zero,mul_one] at h
  exact h.trans (by congr 1; ring)

theorem gaussian_transpose (T : Vec n →ₗ[ℝ] Vec l) (hd : 0 ≤ d) :
    (∫ g, exp (-d*‖adjoint T g‖^2) ∂stdGaussian (Vec l)) =
      ∫ x, exp (-d*‖T x‖^2) ∂stdGaussian (Vec n) := by
  let f := fun z : Vec l × Vec n => √(2*d)*⟪z.1,T z.2⟫
  have hi := cos_integrable (f := f) (by
    have := T.continuous_of_finiteDimensional
    unfold f
    fun_prop) ((stdGaussian (Vec l)).prod (stdGaussian (Vec n)))
  have he (g : Vec l) : exp (-d*‖adjoint T g‖^2) =
      ∫ x, cos (f (g,x)) ∂stdGaussian (Vec n) := by
    rw [← gaussian_frequency hd]
    simp only [f,adjoint_inner_right,real_inner_comm g]
  simp_rw [he]
  rw [← integral_prod _ hi,integral_prod_symm _ hi]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x => gaussian_frequency hd (T x))
end TwoPoint
