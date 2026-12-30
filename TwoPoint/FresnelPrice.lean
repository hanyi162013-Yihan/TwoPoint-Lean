import TwoPoint.FresnelEnvelope
/-! The Gaussian main term and the error terms use different norms
of the same scalar Fourier transform. -/
noncomputable section
open Real MeasureTheory Filter
namespace TwoPoint.Uniform.Fresnel
variable {z : ℂ} {a : ℝ} {p k : ℕ}
variable {D h U c : ℝ}

def price (h U : ℝ) (p : ℕ) := 1/(h*U^(p+1))

theorem priced_kernel (hr : 0 < z.re) (hh : 1 ≤ h) (hu : 1 ≤ U)
    (hz : h*U ≤ √‖z‖) (hp : p ≤ 16) (hc : 0 < c) (hd : 1 ≤ D)
    (ha : 1 ≤ (dual z).re*D^2) :
    ∃ f : ℝ → ℂ, Continuous f ∧ Integrable f ∧
      (∀ x : ℝ, ft f x = ((h:ℂ)*x)^p*G z x) ∧
      Integrable (fun t => ‖f t‖*exp (-c*t^2)) ∧
      (∫ t, ‖f t‖*exp (-c*t^2)) ≤ price h U p*factor c ∧
      Integrable (fun t => ‖f t‖*(1+|t|)) ∧
      (∫ t, ‖f t‖*(1+|t|)) ≤ price h U p*(D^18*factor 1) := by
  have hh' := zero_lt_one.trans_le hh
  have hu' := zero_lt_one.trans_le hu
  have hq : 0 < price h U p := by unfold price; positivity
  obtain ⟨f,hf,hi,hg,he⟩ := scalar_kernel hr hh hu hz hp
  have hd' := dual_pos hr
  have h₁ (t : ℝ) : ‖f t‖*exp (-c*t^2) ≤ price h U p*major c t := by
    apply (mul_le_mul_of_nonneg_right (hg t) (exp_pos _).le).trans
    have ht : exp (-(dual z).re*t^2) ≤ 1 :=
      exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _))
    rw [envelope,major,price]
    have ht' := (mul_le_of_le_one_right (by positivity : 0 ≤ (1+|t|)^16) ht).trans
      (pow_le_pow_right₀ (le_add_of_nonneg_right (abs_nonneg t)) (by decide : 16 ≤ (17:ℕ)))
    apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left ht' (by positivity : 0 ≤ (17:ℝ)^16))
        (by positivity : 0 ≤ 1/(h*U^(p+1)))) (exp_pos _).le).trans
    exact le_of_eq (by ring)
  have h₂ (t : ℝ) : ‖f t‖*(1+|t|) ≤ price h U p*major (dual z).re t := by
    apply (mul_le_mul_of_nonneg_right (hg t) (by positivity)).trans
    rw [envelope,major,price,pow_succ (1+|t|) 16]
    exact le_of_eq (by ring)
  have hi₁ := (major_integrable hc).const_mul (price h U p)
  have hi₂ := (major_integrable hd').const_mul (price h U p)
  have hfi : Integrable (fun t => ‖f t‖*exp (-c*t^2)) :=
    hi₁.mono' (by fun_prop) (Eventually.of_forall fun t => by
      rw [Real.norm_of_nonneg (by positivity)]; exact h₁ t)
  have hfj : Integrable (fun t => ‖f t‖*(1+|t|)) :=
    hi₂.mono' (by fun_prop) (Eventually.of_forall fun t => by
      rw [Real.norm_of_nonneg (by positivity)]; exact h₂ t)
  refine ⟨f,hf,hi,he,hfi,(integral_mono hfi hi₁ h₁).trans ?_,hfj,
    (integral_mono hfj hi₂ h₂).trans ?_⟩
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hq.le
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (major_bound hd ha) hq.le
end TwoPoint.Uniform.Fresnel
