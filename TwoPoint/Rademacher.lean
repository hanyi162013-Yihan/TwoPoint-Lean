import TwoPoint.Projection

/-! An auxiliary sign law. A sufficiently lazy difference of two signs
has characteristic function above a Gaussian in the torus distance. -/
noncomputable section
open Real MeasureTheory Finset
namespace TwoPoint

def signMeasure := ENNReal.ofReal (1/2) • Measure.dirac (1:ℝ) +
  ENNReal.ofReal (1/2) • Measure.dirac (-1:ℝ)

theorem sign_integrable {E : Type*} [NormedAddCommGroup E] (f : ℝ → E) :
    Integrable f signMeasure :=
  ((integrable_dirac (by finiteness)).smul_measure ENNReal.ofReal_ne_top).add_measure
    ((integrable_dirac (by finiteness)).smul_measure ENNReal.ofReal_ne_top)

theorem sign_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (f : ℝ → E) :
    ∫ x, f x ∂signMeasure = (1/2:ℝ) • f 1 + (1/2:ℝ) • f (-1) := by
  unfold signMeasure
  rw [integral_add_measure ((integrable_dirac (by finiteness)).smul_measure ENNReal.ofReal_ne_top)
    ((integrable_dirac (by finiteness)).smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure,integral_smul_measure,integral_dirac,integral_dirac,
    ENNReal.toReal_ofReal (by norm_num : (0:ℝ) ≤ 1/2)]

def signLaw : EntryLaw 1 where
  μ := signMeasure
  probability := by
    constructor
    simp only [signMeasure,Measure.add_apply,Measure.smul_apply,smul_eq_mul,measure_univ,mul_one,
      ← ENNReal.ofReal_add (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2)]
    norm_num
  integrable := sign_integrable _
  centered := by rw [sign_integral]; norm_num
  variance := by rw [sign_integral]; norm_num
  moments p hp := by
    refine ⟨sign_integrable _,?_⟩
    rw [sign_integral]
    norm_num
    exact hp

theorem sign_char_re (t : ℝ) : (signLaw.ψ t).re = cos (2*π*t) := by
  change (∫ x, wave (2*π*t*x) ∂signMeasure).re = _
  rw [sign_integral]
  simp only [Complex.add_re,Complex.real_smul,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero,wave,Complex.exp_ofReal_mul_I_re]
  rw [mul_one,mul_neg_one,cos_neg]
  ring

def signWeight (a : ℝ) := a/(4*π^2*(1+a))
variable {a : ℝ}

theorem signWeight_range (ha : 0 < a) : 0 < signWeight a ∧ signWeight a ≤ 1 := by
  have hp : 1 ≤ 4*π^2 := by nlinarith [Real.pi_gt_three]
  unfold signWeight
  refine ⟨by positivity,(div_le_iff₀ (by positivity)).mpr ?_⟩
  nlinarith

theorem sign_majorant (ha : 0 < a) (t : ℝ) :
    exp (-a*tor t^2) ≤ signLaw.lazyChar (signWeight a) t := by
  have ht : tor t^2 ≤ 1 := by nlinarith [tor_nonneg t,tor_le_half t]
  have h : 1-‖signLaw.ψ t‖^2 ≤ 4*π^2*tor t^2 := by
    have h₁ := Complex.re_le_norm (signLaw.ψ t)
    rw [sign_char_re] at h₁
    nlinarith [sq_nonneg (‖signLaw.ψ t‖-1),(tor_cos t).2]
  have hq := (signWeight_range ha).1
  have he : signWeight a * (4*π^2*tor t^2) = a*tor t^2/(1+a) := by
    unfold signWeight
    field_simp
  have h₁ := mul_le_mul_of_nonneg_left h hq.le
  rw [he] at h₁
  have h₂ : a*tor t^2/(1+a) ≤ a*tor t^2/(1+a*tor t^2) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
  have h₃ : exp (-a*tor t^2) ≤ 1/(1+a*tor t^2) := by
    rw [neg_mul,exp_neg,← one_div]
    exact one_div_le_one_div_of_le (by positivity) (by linarith [add_one_le_exp (a*tor t^2)])
  have h₄ : 1/(1+a*tor t^2) + a*tor t^2/(1+a*tor t^2) = 1 := by
    rw [← add_div,div_self (by positivity)]
  unfold EntryLaw.lazyChar
  linarith
end TwoPoint
