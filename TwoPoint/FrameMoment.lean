import TwoPoint.FrameSquare

/-! Fixed-block version of (12.5). The constant in front of t depends
only on the torus integral bound and the singular-value cutoff. -/
noncomputable section
open Real MeasureTheory Finset
namespace TwoPoint
variable {B N t W C s α δ b : ℝ} {r l d : ℕ}

def momentCost (s W : ℝ) := max 1 (max (√(1/s)) W)

theorem frame_cutoffs (hδ : 0 < δ) (hb : 0 < b) (hb₁ : b ≤ δ/4)
    (hb₂ : b ≤ jointRate B/16) (hr : r ≤ 2) (hN : N = (d:ℝ)+l) (hN₀ : 0 < N)
    (hd : δ*N ≤ d) (hl : N ≤ 2*l) (hn : 8/jointRate B ≤ N)
    (ht : err b N ≤ t) :
    exp (-(jointRate B/2)*l)/t^r ≤ 1/2 ∧
      err 1 ((l:ℝ)*(2*d)) ≤ t^(2*r*(d+l)) := by
  have hc := jointRate_pos B
  have hr' : (r:ℝ) ≤ 2 := by exact_mod_cast hr
  have hp := err_pos b N
  have htp := hp.trans_le ht
  have he (k : ℕ) : exp ((k:ℝ)*(-b*N)) ≤ t^k := by
    rw [exp_nat_mul]
    exact pow_le_pow_left₀ hp.le ht _
  have hu : (r:ℝ)*b*N ≤ 2*b*N :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hr' hb.le) hN₀.le
  constructor
  · apply (div_le_div_of_nonneg_left (exp_pos _).le (exp_pos _) (he r)).trans
    rw [← exp_sub]
    apply (exp_le_exp.mpr (show -(jointRate B/2)*l - r*(-b*N) ≤ -1 by
      linarith [(div_le_iff₀ hc).mp hn,mul_le_mul_of_nonneg_right hb₂ hN₀.le,
        mul_le_mul_of_nonneg_left hl hc.le])).trans
    rw [exp_neg,← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [add_one_le_exp 1])
  · apply le_trans _ (he _)
    rw [err,exp_le_exp]
    push_cast
    rw [← hN]
    have hd' : 0 ≤ δ*N := (mul_pos hδ hN₀).le
    have hu' : (r:ℝ)*b*N ≤ δ*N/2 := by
      linarith [mul_le_mul_of_nonneg_right hb₁ hN₀.le]
    linarith [mul_le_mul_of_nonneg_right hu' hN₀.le,
      mul_le_mul hl hd hd' (by positivity : 0 ≤ 2*(l:ℝ))]

theorem RectangleControl.fixed_moment (H : RectangleControl B C s α) (ν : EntryLaw B)
    (X : Fin d → Vec r) (hM : TorusBudget B X t ((W*t)^r)) (hW : 0 ≤ W)
    (htall : ((d+d:ℕ):ℝ) ≤ α*l) (hN : 0 < N) (ht : 0 < t) (hl : N ≤ 2*l)
    (hcut : exp (-(jointRate B/2)*l)/t^r ≤ 1/2)
    (he : err 1 ((l:ℝ)*(2*d)) ≤ t^(2*r*(d+l))) :
    (∫ Y, frameWeight ν X Y N t ^ 2 ∂gaussianColumns r l) ≤
      3*(momentCost s W*t)^(2*r*(d+l)) := by
  let A := momentCost s W
  have hA : 1 ≤ A := le_max_left _ _
  have hp : 0 < A := by linarith
  have h₁ : √(1/s) ≤ A := (le_max_left _ _).trans (le_max_right _ _)
  have h₂ : W ≤ A := (le_max_right _ _).trans (le_max_right _ _)
  rw [mul_pow,← mul_assoc]
  apply second_moment_sum r d l ht hcut (by positivity)
    (he.trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hA)))
  apply (H.frame_square ν X htall hN ht hl hM).trans
  exact add_le_add le_rfl (sum_le_sum fun k _ => frame_term hW ht hA h₁ h₂ r l d k)
end TwoPoint
