import TwoPoint.MixPhase

/-! Integrate the linear frequencies after the projection frequencies.
The Gaussian form of the torus integral already includes the width
and the Fourier normalization constant. -/
noncomputable section
open MeasureTheory ProbabilityTheory Real Filter Finset
open scoped RealInnerProductSpace
namespace TwoPoint
variable {B : ℝ} {n k p : ℕ}

def dualRow (Y : Fin n → Vec p) (t : ℝ) (h : Vec p) : Col n :=
  fun i => fourierUnit/t*⟪h,Y i⟫

def TorusBudget (B : ℝ) (Y : Fin n → Vec p) (t M : ℝ) :=
  ∀ z ∈ dilationSet B,
    (∫ h, err (jointRate B) (torSq (dilate z (dualRow Y t h))) ∂stdGaussian (Vec p)) ≤ M

theorem EntryLaw.phaseAverage_integrable (ν : EntryLaw B)
    (U : Fin n → Vec k) (Y : Fin n → Vec p) (t : ℝ) :
    Integrable (fun h => ν.phaseAverage U (dualRow Y t h)) (stdGaussian (Vec p)) := by
  have hi := ν.lazyProd_integrable (μ := (stdGaussian (Vec p)).prod (stdGaussian (Vec k)))
    (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num)
    (u := fun z : Vec p × Vec k => shiftRow (dualRow Y t z.1) U fourierUnit z.2)
    (by unfold shiftRow dualRow; fun_prop)
  exact hi.integral_prod_left

set_option maxHeartbeats 600000 in
theorem EntryLaw.projection_budget (ν : EntryLaw B) (U : Fin n → Vec k)
    (hU : TestRows U) (Y : Fin n → Vec p) {t M : ℝ} (hM : TorusBudget B Y t M) :
    (∫ h, ν.phaseAverage U (dualRow Y t h) ∂stdGaussian (Vec p)) ≤
      err (jointRate B) k * M := by
  let μ := ν.copies.restrict (dilationSet B)
  let P := ν.copies.real (dilationSet B)
  let f := fun z : Vec p × (ℝ × ℝ) => err (jointRate B) k *
    err (jointRate B) (torSq (dilate z.2 (dualRow Y t z.1)))
  have hi : Integrable f ((stdGaussian (Vec p)).prod μ) :=
    (torWeight_integrable (f := fun z : Vec p × (ℝ × ℝ) => dilate z.2 (dualRow Y t z.1))
      (by unfold dilate dualRow; fun_prop) (jointRate_pos B)).const_mul _
  have hp : 0 < P := (half_pos (smallConst_bounds B).1).trans_le ν.dilation_mass
  apply le_of_mul_le_mul_left _ hp
  rw [← integral_const_mul]
  apply (integral_mono ((ν.phaseAverage_integrable U Y t).const_mul P)
    hi.integral_prod_left (fun h => ν.mix_phase U hU (dualRow Y t h))).trans
  rw [← integral_prod _ hi,integral_prod_symm _ hi]
  have he : P * (err (jointRate B) k * M) = ∫ _z, err (jointRate B) k * M ∂μ := by
    unfold P μ
    rw [setIntegral_const,smul_eq_mul]
  rw [he]
  apply integral_mono_ae hi.integral_prod_right (integrable_const _)
  filter_upwards [ae_restrict_mem (μ := ν.copies) (dilation_measurable B)] with z hz
  unfold f
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (hM z hz) (err_pos _ _).le
end TwoPoint
