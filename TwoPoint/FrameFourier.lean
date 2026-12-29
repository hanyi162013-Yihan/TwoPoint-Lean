import TwoPoint.FramePenalty

/-! Fourier inversion for a matrix of standard Gaussian columns. -/
noncomputable section
open Real MeasureTheory ProbabilityTheory Finset Filter
open scoped RealInnerProductSpace
namespace TwoPoint
variable {n r : ℕ}

def matrixPhase (t : ℝ) (Z V : Fin r → Vec n) :=
  2*π*(fourierUnit/t * ∑ j, ⟪Z j,V j⟫)

theorem gaussian_wave (v : Vec n) (t : ℝ) :
    (∫ z, wave (2*π*(fourierUnit/t*⟪z,v⟫)) ∂stdGaussian (Vec n)) =
      (exp (-(‖v‖^2/t^2)) : ℂ) := by
  let w := (√2/t) • v
  have he (z : Vec n) : 2*π*(fourierUnit/t*⟪z,v⟫) = ⟪z,w⟫ := by
    unfold w fourierUnit
    rw [real_inner_smul_right,← mul_assoc,← mul_div_assoc,mul_div_cancel₀ _ (by positivity)]
  simp_rw [he]
  change (∫ z, Complex.exp ((⟪z,w⟫:ℂ)*Complex.I) ∂stdGaussian (Vec n)) = _
  rw [← charFun_apply,charFun_stdGaussian,Complex.ofReal_exp]
  congr 1
  unfold w
  rw [norm_smul,Real.norm_eq_abs]
  have h : -((|(√2:ℝ)/t| * ‖v‖)^2)/2 = -(‖v‖^2/t^2) := by
    rw [mul_pow,sq_abs,div_pow,sq_sqrt (by norm_num)]
    ring
  exact_mod_cast h

theorem frame_fourier (V : Fin r → Vec n) (t : ℝ) :
    (∫ Z, cos (matrixPhase t Z V) ∂gaussianColumns r n) = exp (-(energy V/t^2)) := by
  rw [cos_average (by unfold matrixPhase; fun_prop)]
  let f := fun j (z : Vec n) => wave (2*π*(fourierUnit/t*⟪z,V j⟫))
  have he (Z : Fin r → Vec n) : wave (matrixPhase t Z V) = ∏ j, f j (Z j) := by
    simp only [matrixPhase,mul_sum,wave,Complex.ofReal_sum,sum_mul,Complex.exp_sum,f]
  simp_rw [he]
  unfold gaussianColumns
  rw [integral_fintype_prod_eq_prod f]
  simp only [f,gaussian_wave,← Complex.ofReal_prod,Complex.ofReal_re,← exp_sum,
    sum_neg_distrib,← sum_div,energy]

theorem frame_fourier_integral {X : Type*} [MeasurableSpace X] [TopologicalSpace X] [BorelSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {V : X → Fin r → Vec n} (hv : Continuous V) (t : ℝ) :
    (∫ x, exp (-(energy (V x)/t^2)) ∂μ) =
      ∫ Z, ∫ x, cos (matrixPhase t Z (V x)) ∂μ ∂gaussianColumns r n := by
  simp_rw [← frame_fourier]
  have hi : Integrable (fun z : X × (Fin r → Vec n) => cos (matrixPhase t z.2 (V z.1)))
      (μ.prod (gaussianColumns r n)) := by
    apply cos_integrable
    unfold matrixPhase
    have := hv.measurable
    fun_prop
  exact integral_integral_swap hi
end TwoPoint
