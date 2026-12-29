import TwoPoint.MinorArrow

/-! Normalized diagonal resolvent and Schur denominator in spacing units. -/
noncomputable section
open Real Finset
open scoped RealInnerProductSpace
namespace TwoPoint

def spectralPoint (N x v : ℝ) : ℂ := ⟨x/N,v/N⟩

theorem spectralPoint_eq {N : ℝ} (hN : 0 < N) (x v : ℝ) :
    (N:ℂ) * spectralPoint N x v = x + v*Complex.I := by
  apply Complex.ext <;> simp [spectralPoint,mul_div_cancel₀ _ hN.ne']

namespace Sample
variable {B v : ℝ} (s : Sample B) (ω : s.Ω) (x : ℝ)

def stieltjes (v : ℝ) := transform (s.levels ω √s.N x) v
def diagGreen (v : ℝ) (j : Fin s.n) :=
  (s.N : ℂ) * resolventForm (s.basis ω) (s.levels ω √s.N x) v (axis j)

theorem diag_sum (v : ℝ) : ∑ j, s.diagGreen ω x v j = (s.N : ℂ) * s.stieltjes ω x v := by
  unfold diagGreen stieltjes
  rw [← mul_sum,form_trace]

variable (j : Fin s.n) (hj : 0 < (keep j).card)
def minorS (v : ℝ) :=
  transform ((s.keptSample j hj).levels (s.deletion j ω).1 √s.N x) v
def minorQ (v : ℝ) := resolventForm ((s.keptSample j hj).basis (s.deletion j ω).1)
    ((s.keptSample j hj).levels (s.deletion j ω).1 √s.N x) v (column (s.deletion j ω).2)
def rowError (v : ℝ) :=
  s.minorQ ω x j hj v - s.stieltjes ω x v - (↑(ω (j,j)/√s.N) : ℂ)

theorem trace_comparison (hv : 0 < v) :
    ‖s.stieltjes ω x v - s.minorS ω x j hj v‖ ≤ 1/v :=
  (s.minorArrow j hj ω √s.N x).trace_bound hv

theorem diag_product (hv : 0 < v) :
    (spectralPoint s.N x v + s.stieltjes ω x v + s.rowError ω x j hj v) *
      s.diagGreen ω x v j = -1 := by
  let A := s.minorArrow j hj ω √s.N x
  have h := A.schur hv
  rw [links_coupling,← Complex.ofReal_pow,Real.sq_sqrt s.positive.le] at h
  have he : s.diagGreen ω x v j = (s.N : ℂ) * A.entry v := by
    unfold diagGreen resolventForm
    simp_rw [inner_axis,Complex.ofReal_pow]
    rfl
  have hm : (s.N:ℂ) * ↑(ω (j,j)/√s.N) = ↑(√s.N*ω (j,j)) := by
    rw [← Complex.ofReal_mul]
    congr 1
    have hp := Real.sqrt_pos.mpr s.positive
    field_simp
    rw [Real.sq_sqrt s.positive.le,mul_comm]
  rw [he,rowError]
  change (↑(√s.N*ω (j,j)-x) - (v:ℂ) * Complex.I - (s.N:ℂ) * s.minorQ ω x j hj v) *
    A.entry v = 1 at h
  rw [Complex.ofReal_sub] at h
  linear_combination -h + A.entry v * spectralPoint_eq s.positive x v - A.entry v * hm

theorem diag_identity (hv : 0 < v) :
    s.diagGreen ω x v j =
      -(spectralPoint s.N x v + s.stieltjes ω x v + s.rowError ω x j hj v)⁻¹ := by
  have h := s.diag_product ω x j hj hv
  have hz := left_ne_zero_of_mul (h.trans_ne (neg_ne_zero.mpr one_ne_zero))
  apply mul_left_cancel₀ hz
  rw [h,mul_neg,mul_inv_cancel₀ hz]

theorem rowError_im (v : ℝ) :
    (s.rowError ω x j hj v).im = (s.minorQ ω x j hj v).im - (s.stieltjes ω x v).im := by
  simp [rowError]

theorem diag_bound (hv : 0 < v) :
    (v/s.N+(s.minorQ ω x j hj v).im) * ‖s.diagGreen ω x v j‖ ≤ 1 := by
  have h := s.diag_product ω x j hj hv
  let z := spectralPoint s.N x v + s.stieltjes ω x v + s.rowError ω x j hj v
  have hz : z.im = v/s.N+(s.minorQ ω x j hj v).im := by
    simp only [z,Complex.add_im,rowError_im,spectralPoint]
    ring
  rw [← hz]
  apply (mul_le_mul_of_nonneg_right (Complex.im_le_norm z) (norm_nonneg _)).trans
  rw [← norm_mul,show z * _ = -1 from h,norm_neg,norm_one]

theorem minorQ_nonneg (hv : 0 < v) : 0 ≤ (s.minorQ ω x j hj v).im :=
  form_im_nonneg _ _ hv _

theorem minorQ_height {w : ℝ} (hv : 0 < v) (hw : v ≤ w) :
    (s.minorQ ω x j hj w).im ≤ w/v*(s.minorQ ω x j hj v).im := by
  unfold minorQ
  rw [form_im,form_im,mul_sum]
  apply sum_le_sum
  intro k _
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (poisson_heights hv hw _).2 (sq_nonneg _)
end Sample
end TwoPoint
