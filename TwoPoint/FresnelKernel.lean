import TwoPoint.FresnelBounds
/-! A scalar Fourier representation for polynomial weights with a
uniform gain at large frequency and a separately controlled tail. -/
noncomputable section
open Real MeasureTheory Filter
namespace TwoPoint.Uniform.Fresnel
variable {z : ℂ} {a : ℝ} {p k : ℕ}
variable {h U : ℝ}

theorem mass_lower (z : ℂ) : √‖z‖ ≤ ‖mass z‖ := by
  rw [mass_norm]
  exact sqrt_le_sqrt (le_mul_of_one_le_left (norm_nonneg _)
    (by linarith [Real.pi_gt_three]))

theorem scalar_kernel (hr : 0 < z.re) (hh : 1 ≤ h) (hu : 1 ≤ U)
    (hz : h*U ≤ √‖z‖) (hp : p ≤ 16) :
    ∃ f : ℝ → ℂ, Continuous f ∧ Integrable f ∧
      (∀ t, ‖f t‖ ≤ 1/(h*U^(p+1))*(17^16*envelope (dual z).re t)) ∧
      ∀ x : ℝ, ft f x = ((h:ℂ)*x)^p*G z x := by
  let D := √‖z‖
  have hd : 1 ≤ D := (one_le_mul_of_one_le_of_one_le hh hu).trans hz
  have hd' := zero_lt_one.trans_le hd
  have hn : 0 < ‖mass z‖ := hd'.trans_le (mass_lower _)
  have hm := norm_pos_iff.mp hn
  have hh' := zero_lt_one.trans_le hh
  have hu' := zero_lt_one.trans_le hu
  obtain ⟨f,hf,hi,hg,he⟩ := expand hr (one_le_sqrt.mp hd) (D := D) rfl p 0 hp
  let A := (h:ℂ)^p/mass z
  refine ⟨fun t => A*f t,by fun_prop,hi.const_mul _,?_,?_⟩
  · intro t
    rw [norm_mul,show ‖A‖ = h^p/‖mass z‖ by
      unfold A
      rw [norm_div,norm_pow,Complex.norm_real,Real.norm_of_nonneg hh'.le]]
    have ht := hg t
    rw [pow_zero,one_mul] at ht
    have hh₁ : h*U^(p+1)*h^p ≤ ‖mass z‖*D^p := by
      rw [show h*U^(p+1)*h^p = h*U*(h*U)^p by rw [pow_succ,mul_pow]; ring]
      exact mul_le_mul (hz.trans (mass_lower _)) (pow_le_pow_left₀ (by positivity) hz _)
        (by positivity) hn.le
    have ht' := ht.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀
      (by norm_num : (1:ℝ) ≤ 17) hp) (env_pos _ _).le)
    rw [one_div,inv_mul_eq_div,div_mul_eq_mul_div,div_le_div_iff₀ hn (by positivity)]
    linarith [mul_le_mul_of_nonneg_right hh₁ (norm_nonneg (f t)),
      mul_le_mul_of_nonneg_left ht' hn.le]
  intro x
  have ht : ft (basis z 0) x = mass z*G z x := by
    simpa only [ft,basis,pow_zero,one_mul] using transform hr x
  unfold ft
  simp_rw [mul_assoc A]
  rw [integral_const_mul]
  change A*ft f x = _
  rw [he,ht]
  unfold A
  field_simp
  ring

end TwoPoint.Uniform.Fresnel
