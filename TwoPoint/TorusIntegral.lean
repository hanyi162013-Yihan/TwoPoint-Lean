import TwoPoint.RegularFrame
import TwoPoint.GaussianNorm

/-! Gaussian integral on the set of blocks with no close returns. -/
noncomputable section
open Real MeasureTheory ProbabilityTheory Finset Filter
open scoped RealInnerProductSpace
namespace TwoPoint
variable {d r : ℕ} {B N K m a τ δ t b : ℝ} {G : Fin d → Vec r}

theorem gaussian_radial (r : ℕ) (x : ℝ) :
    (∫ g, exp (-x * ‖g‖^2) ∂stdGaussian (Vec r)) = √(1/(1+2*x))^r := by
  rw [← map_pi_eq_stdGaussian,integral_map (by fun_prop) (by fun_prop)]
  let f := fun (_ : Fin r) (y : ℝ) => exp (-x*y^2)
  have he (g : Col r) : exp (-x * ‖column g‖^2) = ∏ i, f i (g i) := by
    rw [← coord_energy,mul_sum,exp_sum]
    rfl
  change (∫ g, exp (-x * ‖column g‖^2) ∂productLaw (gaussianReal 0 1) (Fin r)) = _
  simp_rw [he]
  unfold productLaw
  rw [integral_fintype_prod_eq_prod f]
  simp only [f,gaussian_quadratic_scalar,prod_const,card_univ,Fintype.card_fin]

theorem regular_torus_majorant (hG : FrameRegular N K m G)
    (hR : AvoidsReturns G N (1/(2*K)) τ) (hK : 0 < K) (hm : 0 < m)
    (hτ : 0 < τ) (hr : r ≤ 2) (hN : 64 ≤ N) (hn : 2*upperScale B*fourierUnit ≤ N/4)
    (hd : δ*N ≤ d) (hb : 0 < b) (hb' : b ≤ 1/2) (hb'' : 2*b ≤ jointRate B*τ*δ)
    (ht : err b N ≤ t) {z : ℝ × ℝ} (hz : z ∈ dilationSet B) (g : Vec r) :
    err (jointRate B) (torSq (dilate z (dualRow (scaleFrame N G) t g))) ≤
      exp (-(baseRate B m/t^2)*‖g‖^2) + t^r*exp (‖g‖^2/4) := by
  have hp := (err_pos _ _).trans_le ht
  have hN' : 0 < N := by linarith
  have hc := jointRate_pos B
  have hr' : (r:ℝ) ≤ 2 := by exact_mod_cast hr
  have hv : exp (-(2*b)*N) ≤ t^r := by
    apply le_trans _ (pow_le_pow_left₀ (err_pos _ _).le ht r)
    rw [err,← exp_nat_mul,exp_le_exp]
    linarith [mul_le_mul_of_nonneg_right hr' (mul_pos hb hN').le]
  rw [torSq_freq]
  let v := (freqScale z/(t*√N)) • g
  rcases le_total ‖v‖ (1/(2*K)) with h|h
  · apply le_add_of_le_of_nonneg _ (by positivity)
    rw [err,exp_le_exp,neg_mul,neg_mul,neg_le_neg_iff]
    exact hG.near hK hm hN' hp hz g h
  apply le_add_of_nonneg_of_le (exp_pos _).le
  rcases le_or_gt ‖v‖ (exp N) with hl|hl
  · apply le_trans _ (le_mul_of_one_le_right (by positivity : 0 ≤ t^r)
      (one_le_exp_iff.mpr (by positivity)))
    apply le_trans _ hv
    rw [err,exp_le_exp,neg_mul,neg_mul,neg_le_neg_iff]
    apply le_trans (mul_le_mul_of_nonneg_right hb'' hN'.le)
    rw [mul_assoc,mul_assoc]
    exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hd hτ.le).trans
      (hR v h hl)) hc.le
  · apply (err_le_one hc.le (show 0 ≤ returnLoss v G by unfold returnLoss torSq; exact sum_nonneg fun _ _ => sq_nonneg _)).trans
    apply le_trans _ (mul_le_mul_of_nonneg_right hv (exp_pos _).le)
    rw [← exp_add,one_le_exp_iff]
    linarith [freqScale_tail hN hb' ht hn hz g hl,mul_le_mul_of_nonneg_right hb' hN'.le]

def torusCost (B m : ℝ) := 2*max (√(1/(2*baseRate B m))) (√2)

theorem radial_bound (ha : 0 < a) (ht : 0 < t) (hr : 0 < r) :
    √(1/(1+2*(a/t^2)))^r + t^r*√2^r ≤
      (2*max (√(1/(2*a))) (√2)*t)^r := by
  let C := max (√(1/(2*a))) (√2)
  have hC : 0 < C := by unfold C; positivity
  have h₁ : √(1/(1+2*(a/t^2))) ≤ C*t := by
    apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_left _ _) ht.le)
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,sq_sqrt (by positivity),sq_sqrt (by positivity)]
    field_simp
    nlinarith
  have h₂ : t*√2 ≤ C*t := by rw [mul_comm]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) ht.le
  rw [← mul_pow,mul_assoc,mul_pow 2]
  have h₃ : (2:ℝ) ≤ 2^r := by simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hr
  apply le_trans _ (mul_le_mul_of_nonneg_right h₃ (by positivity : 0 ≤ (C*t)^r))
  rw [two_mul ((C*t)^r)]
  exact add_le_add (pow_le_pow_left₀ (by positivity) h₁ _) (pow_le_pow_left₀ (by positivity) h₂ _)
end TwoPoint
