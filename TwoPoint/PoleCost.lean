import TwoPoint.PoleProfile
noncomputable section
open Real MeasureTheory Filter Finset
open scoped RealInnerProductSpace
namespace TwoPoint.Uniform
open Plane
variable {B D c a b h U δ C ε R N x y α : ℝ} {m : Sample B} {W : m.Ω}
  {θ : ℝ × ℝ} {i : Fin m.n}

theorem coeff_cut (z : ℝ) (i : Fin m.n) :
    min 1 ((coeff m W N z i)^2) ≤ truncated (√N*m.ev W i-z) := by
  unfold coeff truncated
  rw [sub_sq_comm (√N*m.ev W i),inv_pow]
  rcases le_total ((z-√N*m.ev W i)^2) 1 with h|h
  · rw [max_eq_left h,div_one]
    exact min_le_left _ _
  rw [max_eq_right h,one_div]
  exact min_le_right _ _

theorem scale_main (m : Sample B) (W : m.Ω) (N x y : ℝ) (i : Fin m.n) :
    (coeff m W N x i)^2+(coeff m W N y i)^2 ≤ (scale m W N x y i)^2 := by
  unfold scale
  exact (Real.sq_sqrt (by positivity)).symm.le.trans
    (pow_le_pow_left₀ (sqrt_nonneg _) (le_max_right _ _) 2)

namespace Selection
variable (S : Selection m W N x y)

theorem reduced_small (z : ℝ) (i : Fin m.n) : S.reduced z i^2 ≤ coeff m W N z i^2 := by
  rw [S.reduced_sq]
  exact div_le_self (sq_nonneg _) (one_le_pow₀ (S.stretch_one i))

theorem reduced_bound (i : Fin m.n) :
    S.reduced x i^2+S.reduced y i^2 ≤ S.L^2*min 1
      (truncated (√N*m.ev W i-x)+truncated (√N*m.ev W i-y)) := by
  have he : S.reduced x i^2+S.reduced y i^2 ≤ S.L^2 := by
    rw [S.reduced_sq,S.reduced_sq,← add_div]
    have h := scale_main m W N x y i
    by_cases hi : i ∈ S.H
    · rw [S.stretch_of hi]
      exact ((div_le_one (pow_pos (zero_lt_one.trans_le (scale_one _ _ _ _ _ _)) 2)).mpr
        h).trans (one_le_pow₀ S.one)
    rw [S.unit_of hi,one_pow,div_one]
    exact h.trans (pow_le_pow_left₀ (zero_le_one.trans (scale_one _ _ _ _ _ _)) (S.other _ hi) 2)
  rw [mul_min_of_nonneg _ _ (sq_nonneg _),mul_one]
  refine le_min he ?_
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (add_le_add (coeff_cut (m := m) (W := W) (N := N) x i) (coeff_cut y i)) (sq_nonneg S.L))
  rw [mul_add]
  have hh (z : ℝ) (hz : S.reduced z i^2 ≤ S.L^2) : S.reduced z i^2 ≤ S.L^2*min 1 ((coeff m W N z i)^2) := by
    rw [mul_min_of_nonneg _ _ (sq_nonneg _),mul_one]
    apply le_min _ ((S.reduced_small z i).trans (le_mul_of_one_le_left
      (sq_nonneg _) (one_le_pow₀ S.one)))
    exact hz
  exact add_le_add (hh x ((le_add_of_nonneg_right (sq_nonneg _)).trans he))
    (hh y ((le_add_of_nonneg_left (sq_nonneg _)).trans he))

theorem size_bound :
    size (S.reduced x) (S.reduced y) ≤ S.L^2*kStar m N x y W := by
  unfold size kStar
  rw [mul_add,mul_sum]
  exact add_le_add (by linarith [one_le_pow₀ S.one (n := 2)]) (sum_le_sum fun i _ => S.reduced_bound i)

theorem load_bound :
    S.load ≤ 4^4*S.L^20*kStar m N x y W^20 := by
  have hk : 1 ≤ kStar m N x y W := le_trans (by norm_num) (kStar_bounds m N x y W).1
  unfold load weightCost
  rw [mul_pow,← pow_mul]
  apply le_trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (zero_le_one.trans (size_one _ _)) S.size_bound _) (by norm_num))
  rw [mul_pow,← pow_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (pow_le_pow_right₀ S.one (by decide))
    (pow_le_pow_right₀ hk (by decide)) (by positivity) (by positivity)) (by norm_num)
end Selection
end TwoPoint.Uniform
