import TwoPoint.PoleCost
import TwoPoint.PoleResidual
noncomputable section
open Real MeasureTheory Filter Finset
open scoped RealInnerProductSpace
namespace TwoPoint.Uniform
open Plane
variable {B D c a b h U δ C ε R N x y α : ℝ} {m : Sample B} {W : m.Ω}
  {θ : ℝ × ℝ} {i : Fin m.n}

theorem gram_lower {n : ℕ} {u v : Vec n} (hg : gramTest R u v) :
    1/512^2 ≤ 2*(‖u‖^2*‖v‖^2-⟪u,v⟫^2) := by
  obtain ⟨h₁,_,h₂,_,h₃⟩ := hg
  have ht := mul_le_mul (pow_le_pow_left₀ (by norm_num) h₁ 2)
    (pow_le_pow_left₀ (by norm_num) h₂ 2) (sq_nonneg _) (sq_nonneg _)
  have hv := pow_le_pow_left₀ (abs_nonneg _) h₃ 2
  rw [sq_abs] at hv
  linarith

open Fresnel
def gramFactor (R : ℝ) := (512^2)^4 * exp (8*R^2)
theorem gramFactor_pos (R : ℝ) : 0 < gramFactor R := by unfold gramFactor; positivity

namespace Selection
variable (S : Selection m W N x y)

theorem coord_eq (z : ℝ) (X : Col m.n) (j : Fin m.n) :
    S.reduced z j*(S.stretch j*coord m W X j) =
      ⟪m.basis W j,inverseAt m W N z (column X)⟫ := by
  rw [← mul_assoc,S.back,inverseAt,multiplier_inner]
  rfl

theorem restore_gram (X : Col m.n) :
    let u := inverseAt m W N x (column X)
    let v := inverseAt m W N y (column X)
    gram (S.reduced x) (S.reduced y) (fun j => S.stretch j*coord m W X j) =
      2*(‖u‖^2*‖v‖^2-⟪u,v⟫^2) := by
  intro u v
  rw [Plane.gram_eq,Plane.det]
  simp_rw [S.coord_eq]
  rw [← (m.basis W).sum_sq_inner_right u,← (m.basis W).sum_sq_inner_right v,
      ← (m.basis W).sum_inner_mul_inner u v]
  simp_rw [real_inner_comm (m.basis W _) u]
  rfl

theorem scale_exact (hi : i ∈ S.H) : S.stretch i^2 =
    coeff m W N x i^2+coeff m W N y i^2 := by
  have ht := S.top.2.1 i hi
  unfold scale at ht
  rw [S.stretch_of hi,scale,max_eq_right (lt_of_not_ge fun hh => by
    rw [max_eq_left hh] at ht; exact (lt_irrefl _ ht)).le,Real.sq_sqrt (by positivity)]

theorem bell_lower {X : Col m.n} (hg : X ∈ gramRegion m W N R x y) :
    exp (-(8*R^2)) ≤ bell m W S.H S.stretch 0 X := by
  obtain ⟨_,h₁,_,h₂,_⟩ := hg
  rw [bell,← Real.exp_sum,exp_le_exp,sum_neg_distrib,neg_le_neg_iff]
  simp only [Pi.zero_apply,sub_zero]
  have h₃ := pow_le_pow_left₀ (norm_nonneg _) h₁ 2
  have h₄ := pow_le_pow_left₀ (norm_nonneg _) h₂ 2
  apply le_trans _ (show ‖inverseAt m W N x (column X)‖^2+‖inverseAt m W N y (column X)‖^2
    ≤ 8*R^2 by linarith)
  unfold inverseAt
  rw [multiplier_norm,multiplier_norm,← sum_add_distrib]
  apply le_trans _ (sum_le_univ_sum_of_nonneg (s := S.H) fun _ => by positivity)
  apply sum_le_sum
  intro j hj
  rw [mul_pow,S.scale_exact hj,add_mul]
  exact le_rfl

def major (R : ℝ) (X : Col m.n) := gramFactor R *
  density m W S.H S.stretch (S.reduced x) (S.reduced y) X

theorem major_nonneg (R : ℝ) (X : Col m.n) : 0 ≤ S.major R X :=
  mul_nonneg (gramFactor_pos _).le (density_nonneg _ _ _ _ _ _ _)

theorem major_one {X : Col m.n} (hg : X ∈ gramRegion m W N R x y) :
    1 ≤ S.major R X := by
  rw [major,density,S.restore_gram]
  apply le_trans _ (mul_le_mul_of_nonneg_left (mul_le_mul
    (pow_le_pow_left₀ (by norm_num) (gram_lower hg) 4) (S.bell_lower hg)
      (exp_pos _).le (by positivity)) (gramFactor_pos R).le)
  rw [gramFactor,mul_mul_mul_comm,← exp_add,add_neg_cancel,exp_zero]
  norm_num
end Selection
end TwoPoint.Uniform
