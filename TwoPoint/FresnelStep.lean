import TwoPoint.FresnelBase
/-! Integration by parts on the real line yields the Hermite recurrence
for the Fourier integrals. All boundary terms follow from integrability. -/
noncomputable section
open Real MeasureTheory Filter
namespace TwoPoint.Uniform.Fresnel
variable {z : ℂ} {a : ℝ} {p k : ℕ}

def ft (f : ℝ → ℂ) (x : ℝ) := ∫ t, f t * line x t
def basis (z : ℂ) (k : ℕ) (t : ℝ) := (t:ℂ)^k * G (dual z) t

theorem deriv_real (t : ℝ) : HasDerivAt (fun u : ℝ => (u:ℂ)) 1 t :=
  Complex.ofRealCLM.hasDerivAt

theorem deriv_line (x t : ℝ) :
    HasDerivAt (line x) ((x:ℂ)*Complex.I * line x t) t := by
  have h := (((deriv_real t).mul_const (x:ℂ)).mul_const Complex.I).cexp
  unfold line wave
  simpa only [Complex.ofReal_mul,one_mul,mul_comm ((x:ℂ)*Complex.I)] using h

theorem deriv_basis (z : ℂ) (k : ℕ) (t : ℝ) :
    HasDerivAt (basis z k)
      ((k:ℂ)*basis z (k-1) t-2*dual z*basis z (k+1) t) t := by
  have h := ((deriv_real t).pow k).mul
    ((((deriv_real t).pow 2).const_mul (-dual z)).cexp)
  convert h using 1
  · rfl
  simp only [basis,G,Pi.pow_apply,pow_succ,Nat.cast_ofNat,Nat.reduceSub]
  ring

theorem int_line {f : ℝ → ℂ} (hf : Integrable f) (x : ℝ) :
    Integrable (fun t => f t*line x t) := by
  have hl : Continuous (line x) := by unfold line wave; fun_prop
  apply hf.norm.mono' (hf.aestronglyMeasurable.mul hl.aestronglyMeasurable)
  exact Eventually.of_forall fun t => by rw [Pi.mul_apply,norm_mul,line_norm,mul_one]

theorem recurrence (hz : 0 < z.re) (k : ℕ) (x : ℝ) :
    (x:ℂ)*ft (basis z k) x = Complex.I*((k:ℂ)*ft (basis z (k-1)) x-
      2*dual z*ft (basis z (k+1)) x) := by
  have h (j : ℕ) : Integrable (fun t => basis z j t*line x t) :=
    int_line (G_int (dual_pos hz) j) x
  have h₁ := (h (k-1)).const_mul (k:ℂ)
  have h₂ := (h (k+1)).const_mul (2*dual z)
  have e₁ (t : ℝ) : basis z k t*((x:ℂ)*Complex.I*line x t) =
      (x:ℂ)*Complex.I*(basis z k t*line x t) := by ring
  have e₂ (t : ℝ) : ((k:ℂ)*basis z (k-1) t-2*dual z*basis z (k+1) t)*line x t =
      (k:ℂ)*(basis z (k-1) t*line x t)-2*dual z*(basis z (k+1) t*line x t) := by ring
  have ht := integral_mul_deriv_eq_deriv_mul_of_integrable
    (fun t _ => deriv_basis z k t) (fun t _ => deriv_line x t)
    (by simp only [Pi.mul_def,e₁]; exact (h k).const_mul _)
    (by simp only [Pi.mul_def,e₂]; exact h₁.sub h₂) (h k)
  simp only [e₁,e₂,integral_sub h₁ h₂,integral_const_mul] at ht
  unfold ft
  apply mul_left_cancel₀ (show Complex.I ≠ 0 from Complex.I_ne_zero)
  rw [← mul_assoc Complex.I Complex.I,← sq,Complex.I_sq,neg_one_mul,← ht]
  ring
end TwoPoint.Uniform.Fresnel
