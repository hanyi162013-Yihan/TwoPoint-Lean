import TwoPoint.DampedCosine
import TwoPoint.Translation

/-! Theorem 11.2 in Gaussian frequency coordinates. The budget includes
the normalizing factor π^(p/2)t^p of (11.3). -/
noncomputable section
open MeasureTheory ProbabilityTheory Real Finset Filter
open scoped RealInnerProductSpace
namespace TwoPoint
variable {B t M : ℝ} {n p k : ℕ}

def centerPhase (t : ℝ) (x h : Vec p) := -(2*π*fourierUnit/t*⟪h,x⟫)

theorem dual_cosine (Y : Fin n → Vec p) (x : Vec p) (t : ℝ) (X : Col n) :
    (∫ h, cos (2*π*rowForm (dualRow Y t h) X + centerPhase t x h) ∂stdGaussian (Vec p)) =
      exp (-(‖synthesis Y X-x‖/t)^2) := by
  have he (h : Vec p) : 2*π*rowForm (dualRow Y t h) X + centerPhase t x h =
      0 + 2*π*fourierUnit*⟪h,t⁻¹ • (synthesis Y X-x)⟫ := by
    have h₁ : rowForm (dualRow Y t h) X = fourierUnit/t * ⟪h,synthesis Y X⟫ := by
      unfold rowForm dualRow synthesis
      rw [inner_sum,mul_sum]
      apply sum_congr rfl
      intro i _
      rw [real_inner_smul_right]
      ring
    rw [h₁,real_inner_smul_right,inner_sub_right,centerPhase]
    ring
  simp_rw [he]
  rw [fourier_cos,cos_zero,mul_one,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  congr 2
  ring

def jointLaplace (Y : Fin n → Vec p) (U : Fin n → Vec k) (x : Vec p) (t : ℝ) (X : Col n) :=
  exp (-(‖synthesis Y X-x‖/t)^2-‖synthesis U X‖^2)

theorem jointLaplace_integrable {μ : Measure (Col n)} [IsFiniteMeasure μ]
    (Y : Fin n → Vec p) (U : Fin n → Vec k) (x : Vec p) (t : ℝ) :
    Integrable (jointLaplace Y U x t) μ := by
  apply bounded_integrable
  · unfold jointLaplace synthesis
    fun_prop
  intro X
  exact ⟨(exp_pos _).le,exp_le_one_iff.mpr (by nlinarith [sq_nonneg (‖synthesis Y X-x‖/t)])⟩

set_option maxHeartbeats 700000 in
theorem theorem112 (ν : EntryLaw B) (U : Fin n → Vec k) (hU : TestRows U)
    (Y : Fin n → Vec p) (x : Vec p) (hM : TorusBudget B Y t M) :
    (∫ X, jointLaplace Y U x t X ∂ν.lazyRows n) ≤ err (jointRate B) k * M := by
  let f := fun z : Vec p × Col n => exp (-‖synthesis U z.2‖^2) *
    cos (2*π*rowForm (dualRow Y t z.1) z.2 + centerPhase t x z.1)
  have hi : Integrable f ((stdGaussian (Vec p)).prod (ν.lazyRows n)) := by
    apply (integrable_const (1:ℝ)).mono'
    · unfold f synthesis rowForm dualRow centerPhase
      fun_prop
    filter_upwards with z
    unfold f
    rw [norm_mul,Real.norm_of_nonneg (exp_pos _).le,Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (exp_pos _).le (abs_cos_le_one _)).trans
      (exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _)))
  have he (X : Col n) : jointLaplace Y U x t X = ∫ h, f (h,X) ∂stdGaussian (Vec p) := by
    dsimp only [f,jointLaplace]
    rw [integral_const_mul,dual_cosine,← exp_add]
    congr 1
    ring
  simp_rw [he]
  rw [← integral_prod_symm _ hi,integral_prod _ hi]
  apply le_trans _ (ν.projection_budget U hU Y hM)
  apply integral_mono hi.integral_prod_left (ν.phaseAverage_integrable U Y t)
  intro h
  exact ν.damped_cosine U (dualRow Y t h) (centerPhase t x h)
end TwoPoint
