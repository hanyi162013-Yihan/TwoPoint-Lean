import TwoPoint.LocalLaw

/-! Stability needed for counts alone. The real part of the quadratic
residual excludes a small imaginary part in the bulk. -/
noncomputable section
open Real
namespace TwoPoint
variable {K r δ a : ℝ}

structure Interior (K r δ a : ℝ) : Prop where
  radius : 0 < r
  small : r ≤ 1/2
  margin : K^2/4 + 8*r ≤ 1
  error : 0 < δ
  bounded : δ ≤ 1
  residual : (5+1/r)*δ ≤ r
  threshold : 0 < a
  reserve : a ≤ r/2
  stability : 2*a/r^2 ≤ δ/2

theorem interior_exists (hK : 0 < K) (hK' : K < 2) : ∃ r δ a, Interior K r δ a := by
  let r := (1-K^2/4)/8
  have hr : 0 < r := by unfold r; nlinarith
  let δ := min 1 (r/(5+1/r))
  have hd : 0 < δ := by unfold δ; positivity
  let a := min (r/2) (δ*r^2/4)
  refine ⟨r,δ,a,hr,by unfold r; nlinarith,by unfold r; linarith,hd,min_le_left _ _,
    ?_,by unfold a; positivity,min_le_left _ _,?_⟩
  · rw [mul_comm]
    exact (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  · rw [div_le_iff₀ (by positivity)]
    linarith [show a ≤ δ*r^2/4 from min_le_right _ _]

namespace Interior
variable (P : Interior K r δ a)
include P

theorem bounds {s z : ℂ} (hz : |z.re| ≤ K) (hK : K < 2) (hv : 0 ≤ z.im)
    (hv' : z.im ≤ 2) (hi : 0 ≤ s.im) (hden : r ≤ ‖z+s‖)
    (he : ‖s+(z+s)⁻¹‖ ≤ δ) : 2*r ≤ s.im ∧ s.im ≤ 2 := by
  have hr := P.radius
  have hs : ‖s‖ ≤ δ+1/‖z+s‖ := by
    have h := norm_sub_le (s+(z+s)⁻¹) (z+s)⁻¹
    rw [add_sub_cancel_right,norm_inv,← one_div ‖z+s‖] at h
    linarith
  constructor
  · have hn : ‖z‖ ≤ 4 := by
      apply (Complex.norm_le_abs_re_add_abs_im _).trans
      rw [abs_of_nonneg hv]
      linarith
    have hb : ‖z+s‖ ≤ 5+1/r := by
      linarith [norm_add_le z s,one_div_le_one_div_of_le hr hden,P.bounded]
    have h := fixed_point_residual (norm_pos_iff.mp (hr.trans_le hden)) hb he
    have ht := (Complex.re_le_norm (s^2+z*s+1)).trans (h.trans P.residual)
    simp only [sq,Complex.add_re,Complex.mul_re,Complex.one_re] at ht
    by_contra! hl
    have h₁ : z.re^2 ≤ K^2 := by nlinarith [sq_abs z.re,abs_nonneg z.re]
    have h₂ : s.im ≤ 1 := by linarith [P.small]
    nlinarith [sq_nonneg (2*s.re+z.re), P.margin,mul_le_mul_of_nonneg_right hv' hi]
  · by_cases h : 1 ≤ s.im
    · have hu : 1 ≤ ‖z+s‖ := by
        apply le_trans _ (Complex.im_le_norm _)
        rw [Complex.add_im]
        linarith
      linarith [Complex.im_le_norm s,one_div_le_one_div_of_le zero_lt_one hu,P.bounded]
    · linarith
end Interior
end TwoPoint
