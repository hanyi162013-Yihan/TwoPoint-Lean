import TwoPoint.ProjectionMoments
/-! Finite differences of the linear Fourier parameter. The remainder
uses two additional factors of the same projection. -/
noncomputable section
open Real MeasureTheory Filter Finset
open scoped RealInnerProductSpace
namespace TwoPoint.Uniform.Fresnel
variable {n p : ℕ} {B D c a b h U : ℝ} {z : ℂ} {μ : Measure (Col n)}
  {v w : Vec n} {F : Col n → ℂ}
variable {H : Col n → ℂ}

theorem wave_error (x : ℝ) : ‖wave x - 1 - (x:ℂ)*Complex.I‖ ≤ 3*x^2 := by
  have hn : ‖(x:ℂ)*Complex.I‖ = |x| := by simp
  rcases le_total |x| 1 with hx|hx
  · apply (Complex.norm_exp_sub_one_sub_id_le (hn.trans_le hx)).trans
    rw [hn,sq_abs]
    linarith [sq_nonneg x]
  apply (norm_sub_le _ _).trans
  rw [hn]
  have hh := norm_sub_le (wave x) 1
  rw [wave_norm,norm_one] at hh
  nlinarith [sq_abs x]

theorem times_remainder (v w : Vec n) (F : Col n → ℂ) (t : ℝ) (X : Col n) :
    ‖(F X*wave (pick (v+t • w) X)-F X*wave (pick v X))-
      (t:ℂ)*Complex.I*(times w F X*wave (pick v X))‖ ≤
        3*t^2*‖times w (times w F) X‖ := by
  rw [pick_shift,line]
  have he : F X*(wave (pick v X)*wave (t*pick w X))-F X*wave (pick v X)-
      (t:ℂ)*Complex.I*(times w F X*wave (pick v X)) =
      F X*wave (pick v X)*(wave (t*pick w X)-1-((t*pick w X:ℝ):ℂ)*Complex.I) := by
    unfold times
    push_cast
    ring
  rw [he,norm_mul,norm_mul,wave_norm,mul_one]
  apply (mul_le_mul_of_nonneg_left (wave_error _) (norm_nonneg _)).trans
  simp only [times,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow]
  exact le_of_eq (by rw [← mul_assoc |pick w X|,← sq,sq_abs]; ring)

theorem corr_step (ν : EntryLaw B) (hf : Unitary F) (h : Monomial F p H)
    (hw : ‖w‖ ≤ 1) (v : Vec n) {t : ℝ} (ht : 0 < t) :
    t*‖corr (ν.cols n) (times w H) v‖ ≤
      ‖corr (ν.cols n) H (v+t • w)‖+‖corr (ν.cols n) H v‖+3*t^2*moment B (p+2) := by
  let μ := ν.cols n
  have hi := (h.moment_bound hf ν).1
  have h₁ := (h.step hw).moment_bound hf ν
  have h₂ := ((h.step hw).step hw).moment_bound hf ν
  have hv := int_corr hi v
  have hu := int_corr hi (v+t • w)
  have hz := (int_corr h₁.1 v).const_mul ((t:ℂ)*Complex.I)
  have he : ‖(corr μ H (v+t • w)-corr μ H v)-
      (t:ℂ)*Complex.I*corr μ (times w H) v‖ ≤ 3*t^2*moment B (p+2) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left h₂.2 (by positivity : 0 ≤ 3*t^2))
    unfold corr μ
    rw [← integral_const_mul,← integral_const_mul,← integral_sub' hu hv,
      ← integral_sub (hu.sub hv) hz]
    apply (norm_integral_le_integral_norm _).trans
    exact integral_mono ((hu.sub hv).sub hz).norm (h₂.1.norm.const_mul _) (times_remainder v w H t)
  have hd := norm_le_norm_sub_add ((t:ℂ)*Complex.I*corr μ (times w H) v)
    (corr μ H (v+t • w)-corr μ H v)
  rw [norm_sub_rev,norm_mul,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,
    Real.norm_of_nonneg ht.le] at hd
  exact hd.trans (by rw [add_comm]; exact add_le_add (norm_sub_le _ _) he)
end TwoPoint.Uniform.Fresnel
