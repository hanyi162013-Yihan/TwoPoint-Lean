import TwoPoint.BesselStep

/-! A one-coordinate Gaussian damping inequality. Completing the square
in the linear term is paid for by the decrease in the remaining norm. -/
noncomputable section
open MeasureTheory Real Filter
open scoped RealInnerProductSpace
namespace TwoPoint
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {μ : Measure ℝ} {d c : ℝ}

structure DampingLaw (μ : Measure ℝ) (d c : ℝ) : Prop where
  positive : 0 < d
  decay : 0 < c
  linear : ∀ t : ℝ, Integrable (fun x => exp (-4*d*t*x)) μ ∧
    (∫ x, exp (-4*d*t*x) ∂μ) ≤ exp (2*d*t^2)
  diagonal : ∀ a : ℝ, 0 ≤ a → a ≤ 1 → Integrable (fun x => exp (-2*d*a*x^2)) μ ∧
    (∫ x, exp (-2*d*a*x^2) ∂μ) ≤ exp (-2*c*a)

theorem exp_pair {f g : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g)
    {a b : ℝ} (h₁ : Integrable (fun x => exp (2*f x)) μ)
    (h₂ : Integrable (fun x => exp (2*g x)) μ)
    (ha : (∫ x, exp (2*f x) ∂μ) ≤ exp (2*a))
    (hb : (∫ x, exp (2*g x) ∂μ) ≤ exp (2*b)) :
    (∫ x, exp (f x+g x) ∂μ) ≤ exp (a+b) := by
  simp_rw [two_mul,exp_add,← sq] at h₁ h₂ ha hb
  have hF := (memLp_two_iff_integrable_sq hf.exp.aestronglyMeasurable).mpr h₁
  have hG := (memLp_two_iff_integrable_sq hg.exp.aestronglyMeasurable).mpr h₂
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (f := fun x => exp (f x)) (g := fun x => exp (g x))
    (Eventually.of_forall fun _ => (exp_pos _).le) (Eventually.of_forall fun _ => (exp_pos _).le)
    (by simpa using hF) (by simpa using hG)
  simp only [Real.rpow_two,← Real.sqrt_eq_rpow] at h
  simp_rw [exp_add]
  apply h.trans
  exact mul_le_mul ((sqrt_le_sqrt ha).trans_eq (sqrt_sq (exp_pos _).le))
    ((sqrt_le_sqrt hb).trans_eq (sqrt_sq (exp_pos _).le)) (sqrt_nonneg _) (exp_pos _).le

theorem DampingLaw.step (h : DampingLaw μ d c) {u : E} (hu : ‖u‖ ≤ 1) (y : E) :
    (∫ x : ℝ, exp (-d*‖x • u + y‖^2) ∂μ) ≤
      exp (-c*‖u‖^2)*exp (-d*‖removeDir u y‖^2) := by
  let a := ‖u‖^2
  let t := ⟪u,y⟫
  let f := fun x : ℝ => -d*a*x^2
  let g := fun x : ℝ => -2*d*t*x
  obtain ⟨hf,hf'⟩ := h.diagonal a (sq_nonneg _) (by unfold a; nlinarith [norm_nonneg u])
  obtain ⟨hg,hg'⟩ := h.linear t
  have h₁ : ∀ x, 2*f x = -2*d*a*x^2 := fun x => by unfold f; ring
  have h₂ : ∀ x, 2*g x = -4*d*t*x := fun x => by unfold g; ring
  have hfg : (∫ x, exp (f x+g x) ∂μ) ≤ exp (-c*a+d*t^2) := by
    apply exp_pair (by unfold f; fun_prop) (by unfold g; fun_prop)
    · simpa only [h₁] using hf
    · simpa only [h₂] using hg
    · simp_rw [h₁]
      rwa [show 2*(-c*a) = -2*c*a by ring]
    · simp_rw [h₂]
      rwa [← mul_assoc]
  have he : ∀ x : ℝ, exp (-d*‖x • u + y‖^2) = exp (f x+g x)*exp (-d*‖y‖^2) := by
    intro x
    rw [norm_add_sq_real,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,real_inner_smul_left,← exp_add]
    unfold f g a t
    congr 1
    ring
  simp_rw [he]
  rw [integral_mul_const]
  apply (mul_le_mul_of_nonneg_right hfg (exp_pos _).le).trans
  rw [← exp_add,← exp_add,exp_le_exp]
  unfold a t
  linarith [mul_le_mul_of_nonneg_left (remove_le hu y) h.positive.le]
end TwoPoint
