import TwoPoint.RoundImage

/-! Hilbert–Schmidt and operator estimates for perturbations of an
isometric frame. -/
noncomputable section
open Real Finset
open scoped RealInnerProductSpace
namespace TwoPoint
variable {n k l : ℕ} {V : Fin n → Vec k} {h : ℝ}

def IsFrame (V : Fin n → Vec k) := ∀ x, ∑ i, ⟪V i,x⟫^2 = ‖x‖^2

theorem IsFrame.energy_eq (hV : IsFrame V) : energy V = k := by
  unfold energy
  simp_rw [← coord_energy]
  rw [sum_comm]
  have he (j : Fin k) : ∑ i, V i j ^ 2 = 1 := by
    simpa only [inner_axis,show ‖axis j‖ = 1 by simp [axis,PiLp.norm_single],one_pow]
      using hV (axis j)
  simp [he]

theorem analysis_sq (V : Fin n → Vec k) (x : Vec k) :
    ‖analysisMap V x‖^2 = ∑ i, ⟪V i,x⟫^2 := by
  rw [← coord_energy]
  simp only [analysis_apply]

theorem perturb_sq (x y : Vec k) (h : ℝ) :
    ‖x+h • y‖^2 ≤ 2*‖x‖^2+2*h^2*‖y‖^2 := by
  have ht := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le x (h • y)) 2
  rw [norm_smul,Real.norm_eq_abs] at ht
  nlinarith [sq_nonneg (‖x‖-|h| *‖y‖),congrArg (fun t : ℝ => t*‖y‖^2) (sq_abs h)]

theorem test_perturb (V F : Fin n → Vec k) (h : ℝ) (P : Fin l → Col n) :
    testLoss (V+h • F) P ≤ 2*testLoss V P + 2*h^2*testLoss F P := by
  unfold testLoss
  rw [mul_sum,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  have he : synthesis (V+h • F) (P i) = synthesis V (P i) + h • synthesis F (P i) := by
    unfold synthesis
    simp only [Pi.add_apply,Pi.smul_apply,smul_add,sum_add_distrib,smul_sum]
    congr 1
    exact sum_congr rfl fun _ _ => smul_comm _ _ _
  rw [he]
  exact perturb_sq _ _ _

theorem energy_perturb (V F : Fin n → Vec k) (h : ℝ) :
    energy (V+h • F) ≤ 2*energy V + 2*h^2*energy F := by
  unfold energy
  rw [mul_sum,mul_sum,← sum_add_distrib]
  exact sum_le_sum fun _ _ => perturb_sq _ _ _

theorem frame_test (hV : IsFrame V) {F : Fin n → Vec k}
    (he : h^2*energy F ≤ (k:ℝ)/4) (ho : 0 ≤ h) (hn : h*‖analysisMap F‖ ≤ 1) :
    TestRows (V+h • F) ∧ energy (V+h • F) ≤ 4*k := by
  have hv := hV.energy_eq
  have h₁ := energy_perturb (V+h • F) F (-h)
  rw [neg_smul,add_neg_cancel_right] at h₁
  refine ⟨⟨?_,by linarith⟩,by linarith [energy_perturb V F h]⟩
  intro g
  have hd : analysisMap (V+h • F) g = analysisMap V g + h • analysisMap F g := by
    ext i
    simp only [analysis_apply,Pi.add_apply,Pi.smul_apply,inner_add_left,real_inner_smul_left]
    rfl
  have hg : ‖analysisMap V g‖ = ‖g‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ((analysis_sq V g).trans (hV g))
  have ht : h*‖analysisMap F g‖ ≤ ‖g‖ := by
    apply (mul_le_mul_of_nonneg_left ((analysisMap F).le_opNorm g) ho).trans
    rw [← mul_assoc]
    exact mul_le_of_le_one_left (norm_nonneg _) hn
  rw [← analysis_sq,hd,show (4:ℝ)*‖g‖^2 = (2*‖g‖)^2 by ring]
  apply pow_le_pow_left₀ (norm_nonneg _)
  apply (norm_add_le _ _).trans
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ho,hg]
  linarith
end TwoPoint
