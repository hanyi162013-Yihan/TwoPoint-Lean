import TwoPoint.Theorem21
/-! Fourier inversion of a damped quadratic phase. We keep the
oscillatory parameter complex and use a positive real regularization. -/
noncomputable section
open Real MeasureTheory Filter
namespace TwoPoint.Uniform.Fresnel
variable {z : ℂ} {a : ℝ} {p k : ℕ}

def G (z : ℂ) (t : ℝ) := Complex.exp (-z*(t:ℂ)^2)
def line (x t : ℝ) := wave (t*x)
def dual (z : ℂ) : ℂ := 1/(4*z)
def mass (z : ℂ) : ℂ := ((π:ℂ)/dual z)^((1:ℂ)/2)

theorem G_norm (z : ℂ) (t : ℝ) : ‖G z t‖ = exp (-z.re*t^2) := by
  rw [G,Complex.norm_exp,← Complex.ofReal_pow,Complex.mul_re]
  rw [Complex.ofReal_re,Complex.ofReal_im,Complex.neg_re,mul_zero,sub_zero]

theorem line_norm (x t : ℝ) : ‖line x t‖ = 1 := wave_norm _

theorem dual_re (z : ℂ) : (dual z).re = z.re/(4*‖z‖^2) := by
  rw [dual,one_div,Complex.inv_re,Complex.normSq_eq_norm_sq,norm_mul]
  simp
  ring

theorem dual_pos (hz : 0 < z.re) : 0 < (dual z).re := by
  have h : z ≠ 0 := fun h => by rw [h] at hz; simp at hz
  rw [dual_re]
  positivity

theorem dual_norm (z : ℂ) : ‖dual z‖ = 1/(4*‖z‖) := by
  simp [dual]

theorem mass_norm (z : ℂ) : ‖mass z‖ = √(4*π*‖z‖) := by
  rw [mass,show (1:ℂ)/2 = ↑((1:ℝ)/2) by push_cast; rfl,Complex.norm_cpow_real,
    norm_div,Complex.norm_real,norm_of_nonneg pi_pos.le,dual_norm,← sqrt_eq_rpow]
  congr 1
  rw [div_div_eq_mul_div,div_one]
  ring

theorem G_int (hz : 0 < z.re) (k : ℕ) :
    Integrable (fun t : ℝ => (t:ℂ)^k*G z t) := by
  have hi := integrable_rpow_mul_exp_neg_mul_sq hz
    (show (-1:ℝ) < k by linarith [Nat.cast_nonneg (α := ℝ) k])
  apply hi.norm.mono' (by unfold G; fun_prop)
  filter_upwards with t
  rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,G_norm,Real.rpow_natCast,Real.norm_eq_abs,
    abs_mul,abs_pow,abs_of_pos (exp_pos _)]

theorem transform (hz : 0 < z.re) (x : ℝ) :
    (∫ t, G (dual z) t * line x t) = mass z * G z x := by
  have hn : z ≠ 0 := fun h => by rw [h] at hz; simp at hz
  have hd : (-dual z).re < 0 := by rw [Complex.neg_re]; exact neg_neg_of_pos (dual_pos hz)
  have he (t : ℝ) : G (dual z) t * line x t =
      Complex.exp (-dual z*(t:ℂ)^2+((x:ℂ)*Complex.I)*t+0) := by
    rw [line,wave,G,← Complex.exp_add]
    push_cast
    ring_nf
  simp_rw [he]
  rw [integral_cexp_quadratic hd,neg_neg,mass,G]
  congr 2
  rw [mul_pow,Complex.I_sq,dual]
  field_simp
  ring

end TwoPoint.Uniform.Fresnel
