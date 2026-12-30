import TwoPoint.ColumnTransform
/-! Integrating one additional eigenvector in the joint Fourier bound. -/
noncomputable section
open Real MeasureTheory Filter Finset
open scoped RealInnerProductSpace
namespace TwoPoint.Uniform.Fresnel
variable {n p : ℕ} {B D c a b h U : ℝ} {z : ℂ} {μ : Measure (Col n)}
  {v w : Vec n} {F : Col n → ℂ}

def gain (D c : ℝ) (a b : ℝ) (v : Vec n) :=
  a*factor c*exp (-c*‖v‖^2)+b*(D^18*factor 1)*(1+‖v‖)

def profile (c a b : ℝ) (v : Vec n) := a*exp (-c*‖v‖^2)+b*(1+‖v‖)

theorem split_profile (a : ℝ) (hb : 0 ≤ b) (hw : ‖w‖ = 1)
    (hv : ⟪w,v⟫ = 0) (t : ℝ) :
    profile c a b (v+t • w) ≤ a*exp (-c*‖v‖^2)*exp (-c*t^2)+
      b*(1+‖v‖)*(1+|t|) := by
  have he : ‖v+t • w‖^2 = ‖v‖^2+t^2 := by
    rw [norm_add_sq_real,real_inner_smul_right,← real_inner_comm v w,hv,
      norm_smul,Real.norm_eq_abs,hw,mul_one,sq_abs]
    ring
  have hh := norm_add_le v (t • w)
  rw [norm_smul,Real.norm_eq_abs,hw,mul_one] at hh
  rw [profile,he,mul_add,exp_add,← mul_assoc]
  have hj := mul_le_mul_of_nonneg_left
    (show 1+‖v+t • w‖ ≤ (1+‖v‖)*(1+|t|) by nlinarith [mul_nonneg (norm_nonneg v) (abs_nonneg t)]) hb
  linarith

set_option maxHeartbeats 600000 in
theorem insert_decay (y : ℝ) [IsFiniteMeasure μ] (hF : Integrable F μ)
    (hr : 0 < z.re) (hh : 1 ≤ h) (hu : 1 ≤ U)
    (hz : h*U ≤ √‖z‖) (hp : p ≤ 16) (hc : 0 < c) (hd : 1 ≤ D)
    (hD : 1 ≤ (dual z).re*D^2) (ha : 0 ≤ a) (hb : 0 ≤ b) (hw : ‖w‖ = 1)
    (hv : ⟪w,v⟫ = 0) (hbound : ∀ t : ℝ, ‖corr μ F (v+t • w)‖ ≤ profile c a b (v+t • w)) :
    Integrable (fun X => F X*insertPhase w z h p y X) μ ∧
    ‖corr μ (fun X => F X*insertPhase w z h p y X) v‖ ≤
      price h U p*gain D c a b v := by
  obtain ⟨f,_,hi,he,hi₁,h₁,hi₂,h₂⟩ := priced_kernel hr hh hu hz hp hc hd hD
  obtain ⟨hG,hg,h⟩ := corr_fubini hF (int_line hi (-y)) w v
  simp_rw [ft_shift,he] at hG h
  refine ⟨hG,?_⟩
  unfold insertPhase
  rw [h]
  let A := a*exp (-c*‖v‖^2)
  let B := b*(1+‖v‖)
  have hA : 0 ≤ A := by unfold A; positivity
  have hB : 0 ≤ B := by unfold B; positivity
  apply (norm_integral_le_integral_norm _).trans
  apply le_trans (integral_mono hg.norm ((hi₁.const_mul A).add (hi₂.const_mul B)) ?_)
  · rw [integral_add' (hi₁.const_mul A) (hi₂.const_mul B),integral_const_mul,integral_const_mul]
    apply (add_le_add (mul_le_mul_of_nonneg_left h₁ hA) (mul_le_mul_of_nonneg_left h₂ hB)).trans
    unfold gain A B
    exact le_of_eq (by ring)
  intro t
  dsimp only [Pi.add_apply]
  rw [norm_mul,norm_mul,line_norm,mul_one]
  apply (mul_le_mul_of_nonneg_left
    ((hbound t).trans (split_profile a hb hw hv t)) (norm_nonneg _)).trans
  dsimp [A,B]
  exact le_of_eq (by ring)
end TwoPoint.Uniform.Fresnel
