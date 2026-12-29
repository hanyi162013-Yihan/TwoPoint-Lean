import TwoPoint.Descent

/-! The positive-imaginary-part solution of the semicircle equation.
In the bulk, the real part of the equation gives a uniform lower bound. -/
noncomputable section
open Real
namespace TwoPoint
variable {z m : ℂ} {K r δ a ε : ℝ}

theorem upper_root (hz : 0 < z.im) : ∃! m : ℂ, m^2+z*m+1 = 0 ∧ 0 < m.im := by
  have hex : ∃ m : ℂ, m^2+z*m+1 = 0 ∧ 0 < m.im := by
    obtain ⟨d,hd⟩ := IsAlgClosed.exists_pow_nat_eq (z^2-4) (show 0 < 2 by decide)
    let w := (d-z)/2
    have hw : w^2+z*w+1 = 0 := by
      unfold w
      linear_combination hd / 4
    by_cases h : 0 < w.im
    · exact ⟨w,hw,h⟩
    have hmul : w*(-z-w) = 1 := by linear_combination -hw
    have hi : -z-w = w⁻¹ := eq_inv_of_mul_eq_one_right hmul
    have hn : 0 < Complex.normSq w := Complex.normSq_pos.mpr (by
      intro he
      simp [he] at hmul)
    have hl : w.im < 0 := by
      have ht := congrArg Complex.im hi
      rw [Complex.sub_im,Complex.neg_im,Complex.inv_im] at ht
      by_contra! h'
      have he := le_antisymm (le_of_not_gt h) h'
      rw [he,neg_zero,zero_div] at ht
      linarith
    exact ⟨-z-w,by linear_combination hw,by
      rw [hi,Complex.inv_im]; exact div_pos (neg_pos.mpr hl) hn⟩
  obtain ⟨u,hu,h⟩ := hex
  refine ⟨u,⟨hu,h⟩,?_⟩
  rintro v ⟨hv,hv'⟩
  have he : (v-u)*(v+z+u) = 0 := by linear_combination hv - hu
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp he).resolve_right
  intro hz'
  have ht := congrArg Complex.im hz'
  simp only [Complex.add_im,Complex.zero_im] at ht
  linarith

def semicircle (z : ℂ) : ℂ :=
  if h : 0 < z.im then (upper_root h).choose else 0

theorem semicircle_spec (hz : 0 < z.im) :
    (semicircle z)^2+z*semicircle z+1 = 0 ∧ 0 < (semicircle z).im := by
  rw [semicircle,dite_eq_left hz]
  exact (upper_root hz).choose_spec.1

namespace Interior
variable (P : Interior K r δ a)
include P

theorem root_lower (hz : |z.re| ≤ K) (hv : 0 < z.im) (hu : z.im ≤ 2) :
    2*r ≤ (semicircle z).im := by
  obtain ⟨he,h⟩ := semicircle_spec hv
  have ht := congrArg Complex.re he
  simp only [sq,Complex.add_re,Complex.mul_re,Complex.one_re,Complex.zero_re] at ht
  by_contra! hl
  have h₁ : z.re^2 ≤ K^2 := by nlinarith [sq_abs z.re,abs_nonneg z.re]
  have h₂ : (semicircle z).im ≤ 1 := by linarith [P.small]
  nlinarith [sq_nonneg (2*(semicircle z).re+z.re),P.margin,
    mul_le_mul_of_nonneg_right hu h.le,P.radius]

theorem accurate (hK : K < 2) (hz : |z.re| ≤ K) (hv : 0 < z.im) (hu : z.im ≤ 2)
    (hi : 0 ≤ m.im) (hden : r ≤ ‖z+m‖) (he : ‖m+(z+m)⁻¹‖ ≤ δ)
    (hδ : (5+1/r)*δ ≤ ε*r) : ‖m-semicircle z‖ ≤ ε := by
  have hr := P.radius
  have hn : ‖z‖ ≤ 4 := by
    apply (Complex.norm_le_abs_re_add_abs_im _).trans
    rw [abs_of_pos hv]
    linarith
  have hs : ‖m‖ ≤ δ+1/‖z+m‖ := by
    have h := norm_sub_le (m+(z+m)⁻¹) (z+m)⁻¹
    rw [add_sub_cancel_right,norm_inv,← one_div ‖z+m‖] at h
    linarith
  have hb : ‖z+m‖ ≤ 5+1/r := by
    linarith [norm_add_le z m,one_div_le_one_div_of_le hr hden,P.bounded]
  have h := fixed_point_residual (norm_pos_iff.mp (hr.trans_le hden)) hb he
  exact (root_stability hr hi hv.le (by linarith [P.root_lower hz hv hu])
    (semicircle_spec hv).1 h).trans ((div_le_iff₀ hr).mpr hδ)

end Interior

theorem precise_interior (hK : 0 < K) (hk : K < 2) (hε : 0 < ε) :
    ∃ r δ a, Interior K r δ a ∧ (5+1/r)*δ ≤ ε*r := by
  obtain ⟨r,d,_,P⟩ := interior_exists hK hk
  let δ := min d (ε*r/(5+1/r))
  have hr := P.radius
  have hd := P.error
  have hδ : 0 < δ := by unfold δ; positivity
  let a := min (r/2) (δ*r^2/4)
  have hl : δ ≤ d := min_le_left _ _
  refine ⟨r,δ,a,⟨hr,P.small,P.margin,hδ,hl.trans P.bounded,
    (mul_le_mul_of_nonneg_left hl (by positivity)).trans P.residual,
    by unfold a; positivity,min_le_left _ _,?_⟩,?_⟩
  · rw [div_le_iff₀ (by positivity)]
    linarith [show a ≤ δ*r^2/4 from min_le_right _ _]
  · rw [mul_comm]
    exact (le_div_iff₀ (by positivity)).mp (min_le_right _ _)

end TwoPoint
