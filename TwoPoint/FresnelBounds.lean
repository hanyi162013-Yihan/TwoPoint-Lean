import TwoPoint.FresnelStep
/-! The coefficient norm in the Hermite recurrence is controlled on
the natural scale D = √‖z‖. Each application earns one factor D⁻¹. -/
noncomputable section
open Real MeasureTheory Filter
namespace TwoPoint.Uniform.Fresnel
variable {z : ℂ} {a : ℝ} {p k : ℕ}
variable {D C : ℝ}

def envelope (a t : ℝ) := (1+|t|)^16*exp (-a*t^2)
theorem env_pos (a t : ℝ) : 0 < envelope a t := by unfold envelope; positivity

theorem step_bound (hz : 1 ≤ ‖z‖) (hD : D = √‖z‖) (hk : k ≤ 16) (hc : 0 ≤ C)
    {X Y : ℂ} (hx : D^p*‖X‖ ≤ D^(k-1)*C) (hy : D^p*‖Y‖ ≤ D^(k+1)*C) :
    D^(p+1)*‖Complex.I*((k:ℂ)*X-2*dual z*Y)‖ ≤ D^k*(17*C) := by
  have hd : 0 < D := by rw [hD]; positivity
  have hd' : D^2 = ‖z‖ := by rw [hD,sq_sqrt (norm_nonneg _)]
  have hn : 0 < ‖z‖ := by linarith
  have h₁ : D^(p+1)*‖(k:ℂ)*X‖ ≤ D^k*(16*C) := by
    rw [norm_mul,Complex.norm_natCast,pow_succ]
    cases k with
    | zero => simp; positivity
    | succ k =>
      rw [Nat.succ_sub_one] at hx
      rw [pow_succ]
      have hk' : (↑(k+1:ℕ):ℝ) ≤ 16 := by exact_mod_cast hk
      linarith [mul_le_mul hx (mul_le_mul_of_nonneg_left hk' hd.le) (by positivity) (by positivity)]
  have h₂ : D^(p+1)*‖2*dual z*Y‖ ≤ D^k*C := by
    rw [norm_mul,norm_mul,Complex.norm_ofNat,dual_norm,pow_succ]
    have hh : 2*(1/(4*‖z‖))*D^2 ≤ 1 := by rw [hd']; field_simp; norm_num
    rw [pow_succ] at hy
    have he := mul_le_mul_of_nonneg_left hy (show 0 ≤ D*(2*(1/(4*‖z‖))) by positivity)
    linarith [mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ D^k*C)]
  rw [norm_mul,Complex.norm_I,one_mul]
  linarith [mul_le_mul_of_nonneg_left (norm_sub_le ((k:ℂ)*X) (2*dual z*Y))
    (by positivity : 0 ≤ D^(p+1))]

theorem expand (hr : 0 < z.re) (hz : 1 ≤ ‖z‖) (hD : D = √‖z‖)
    (p k : ℕ) (hk : p+k ≤ 16) :
    ∃ f : ℝ → ℂ, Continuous f ∧ Integrable f ∧
      (∀ t, D^p*‖f t‖ ≤ D^k*(17^p*envelope (dual z).re t)) ∧
      ∀ x, ft f x = (x:ℂ)^p*ft (basis z k) x := by
  have hd : 1 ≤ D := by rw [hD]; exact one_le_sqrt.mpr hz
  induction p generalizing k with
  | zero =>
    refine ⟨basis z k,by unfold basis G; fun_prop,G_int (dual_pos hr) k,?_,by simp⟩
    intro t
    rw [basis,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,G_norm,pow_zero,
      one_mul,pow_zero,one_mul]
    apply le_trans _ (le_mul_of_one_le_left (env_pos _ _).le (one_le_pow₀ hd))
    exact mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (abs_nonneg t)
      (le_add_of_nonneg_left zero_le_one) k).trans
      (pow_le_pow_right₀ (le_add_of_nonneg_right (abs_nonneg _)) (by omega))) (exp_pos _).le
  | succ p ih =>
    obtain ⟨f,hf,hfi,h₁,hfx⟩ := ih (k-1) (by omega)
    obtain ⟨g,hg,hgi,h₂,hgx⟩ := ih (k+1) (by omega)
    refine ⟨fun t => Complex.I*((k:ℂ)*f t-2*dual z*g t),by fun_prop,
      ((hfi.const_mul _).sub (hgi.const_mul _)).const_mul _,?_,?_⟩
    · intro t
      rw [pow_succ (17:ℝ),mul_assoc ((17:ℝ)^p),mul_left_comm ((17:ℝ)^p) 17]
      exact step_bound hz hD (by omega)
        (mul_nonneg (by positivity) (env_pos _ _).le) (h₁ t) (h₂ t)
    intro x
    have e (t : ℝ) : Complex.I*((k:ℂ)*f t-2*dual z*g t)*line x t =
        Complex.I*((k:ℂ)*(f t*line x t)-2*dual z*(g t*line x t)) := by ring
    unfold ft
    simp_rw [e]
    rw [integral_const_mul,integral_sub ((int_line hfi x).const_mul _)
      ((int_line hgi x).const_mul _),integral_const_mul,integral_const_mul]
    change Complex.I*((k:ℂ)*ft f x-2*dual z*ft g x) = _*ft _ _
    rw [hfx,hgx,pow_succ (x:ℂ),mul_assoc ((x:ℂ)^p),recurrence hr]
    ring
end TwoPoint.Uniform.Fresnel
