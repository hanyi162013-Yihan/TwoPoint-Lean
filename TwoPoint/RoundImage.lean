import TwoPoint.RoundOperator
import TwoPoint.SpectralForm
import TwoPoint.ProjectionSmallBall

/-! Error after multiplication by a given rectangle. -/
noncomputable section
open MeasureTheory Real Finset Filter
open scoped RealInnerProductSpace
namespace TwoPoint
variable {n k l : ℕ}

def hsEnergy (P : Fin l → Col n) := ∑ i, ∑ j, (P i j)^2

theorem synthesis_coord (w : Fin n → Vec k) (x : Col n) (i : Fin k) :
    synthesis w x i = ∑ j, x j * w j i := by
  rw [← axis_inner,synthesis,inner_sum]
  simp_rw [real_inner_smul_right,axis_inner]

namespace Rounding
variable (z : GridIndex n k → ℝ)

theorem image_second (x : Col n) (j : Fin k) :
    (∫ b, (synthesis (noise z b) x j)^2 ∂law z) ≤ 24*∑ i, (x i)^2 := by
  let u := fun p : GridIndex n k => if p.2 = j then x p.1 else 0
  have he (b) : synthesis (noise z b) x j = linear z u b := by
    simp only [synthesis_coord,linear,Fintype.sum_prod_type,u,ite_mul,zero_mul,
      sum_ite_eq',mem_univ,ite_true]
    rfl
  simp_rw [he]
  apply (linear_second z u).trans
  simp [Fintype.sum_prod_type,u,ite_pow]

theorem test_second (P : Fin l → Col n) :
    (∫ b, testLoss (noise z b) P ∂law z) ≤ 24*k*hsEnergy P := by
  unfold testLoss hsEnergy
  rw [integral_finsetSum _ (fun _ _ => Integrable.of_finite),mul_sum]
  apply sum_le_sum
  intro i _
  simp_rw [← coord_energy]
  rw [integral_finsetSum _ (fun _ _ => Integrable.of_finite)]
  apply (sum_le_sum (s := univ) fun j _ => image_second z (P i) j).trans
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact le_of_eq (by ring)

theorem rounding_exists (hn : 0 < n) (hk : k ≤ n) (P : Fin l → Col n)
    {R : ℝ} (hR : 0 < R) (hp : 96*k*hsEnergy P ≤ R) :
    ∃ b, ‖analysisMap (noise z b)‖ ≤ 42*√(n:ℝ) ∧ testLoss (noise z b) P ≤ R := by
  let A := {b | 42*√(n:ℝ) < ‖analysisMap (noise z b)‖}
  let S := {b | R ≤ testLoss (noise z b) P}
  have hA : (law z).real A ≤ 1/4 := by
    apply (op_bound z hk).trans
    have ha : (1:ℝ) ≤ n := by exact_mod_cast hn
    rw [err,neg_mul,exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
    have ht : 8 ≤ exp (4*n) := by
      have hu := exp_le_exp.mpr (show (2:ℝ)+2 ≤ 4*n by linarith)
      rw [exp_add] at hu
      nlinarith [add_one_le_exp 2]
    linarith
  have hS : (law z).real S ≤ 1/4 := by
    have hi : Integrable (fun b => testLoss (noise z b) P) (law z) := Integrable.of_finite
    have h := mul_meas_ge_le_integral_of_nonneg
      (Eventually.of_forall fun b => show 0 ≤ testLoss (noise z b) P from
        sum_nonneg fun _ _ => sq_nonneg _) hi R
    apply le_of_mul_le_mul_left _ hR
    apply h.trans
    linarith [test_second z P]
  obtain ⟨b,h₁,h₂⟩ := successful_rounding (law z) A S hA hS
  exact ⟨b,le_of_not_gt h₁,(lt_of_not_ge h₂).le⟩
end Rounding
end TwoPoint
