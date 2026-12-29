import TwoPoint.DiagonalDeletion
import TwoPoint.SpectralForm

/-! Orthogonality relations after decomposing the full space along
one coordinate. -/
noncomputable section
open Real Finset
open scoped RealInnerProductSpace
namespace TwoPoint
variable {n : ℕ} (e : OrthonormalBasis (Fin n) ℝ (Vec n)) (j : Fin n)

theorem keep_axis : cut (keep j) (axis j) = 0 := by
  ext k
  simp [cut_apply,axis,keep_ne]

theorem cut_adjoint (I : Finset (Fin n)) (x : Vec I.card) :
    cut I ((cut I).adjoint x) = x := by
  ext i
  have h : cut I (axis (idx I i)) = axis i := by
    ext k
    simp [cut_apply,axis,PiLp.single_apply,(idx I).injective.eq_iff]
  rw [cut_apply,← inner_axis,LinearMap.adjoint_inner_left,h,inner_axis]

theorem basis_unit : ∑ i, (e i j)^2 = 1 := by
  have h := e.sum_sq_inner_right (axis j)
  simpa [inner_axis,show ‖axis j‖ = 1 by simp [axis, PiLp.norm_single]] using h

theorem basis_perp (x : Vec (keep j).card) :
    ∑ i, ⟪x,cut (keep j) (e i)⟫ * e i j = 0 := by
  have h := e.sum_inner_mul_inner ((cut (keep j)).adjoint x) (axis j)
  simpa only [LinearMap.adjoint_inner_left,inner_axis,keep_axis,inner_zero_right] using h

theorem basis_cut_unit (I : Finset (Fin n)) (x : Vec I.card) :
    ∑ i, ⟪x,cut I (e i)⟫^2 = ‖x‖^2 := by
  have h := e.sum_inner_mul_inner ((cut I).adjoint x) ((cut I).adjoint x)
  simp only [LinearMap.adjoint_inner_left,cut_adjoint,LinearMap.adjoint_inner_right,
    real_inner_self_eq_norm_sq] at h
  simpa only [fun i => real_inner_comm (cut I (e i)) x,← sq] using h

end TwoPoint
