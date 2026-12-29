import TwoPoint.Arrow

/-! Rank-one trace comparison. The imaginary part of the denominator
controls both the diagonal entry and the change of trace. -/
noncomputable section
open Real Finset
namespace TwoPoint
variable {n m : ℕ} {v : ℝ} {t : Fin n → ℝ} {y b : Fin m → ℝ} {d : ℝ}

theorem coupling_im (y b : Fin m → ℝ) (v : ℝ) :
    (coupling y b v).im = ∑ k, poisson v (y k) * b k^2 := by
  simp only [coupling, Complex.im_sum, ← Complex.ofReal_pow, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add]
  rfl

theorem coupling_pos (y b : Fin m → ℝ) (hv : 0 < v) :
    0 ≤ (coupling y b v).im := by
  rw [coupling_im]
  exact sum_nonneg fun _ _ => mul_nonneg (poisson_nonneg hv _) (sq_nonneg _)

namespace Arrow
variable (A : Arrow t y b d)

theorem entry_bound (hv : 0 < v) :
    (v + (coupling y b v).im) * ‖A.entry v‖ ≤ 1 := by
  let z : ℂ := d - v * Complex.I - coupling y b v
  have h : v + (coupling y b v).im ≤ ‖z‖ := by
    simpa [z,add_comm] using (neg_le_abs z.im).trans (Complex.abs_im_le_norm z)
  apply (mul_le_mul_of_nonneg_right h (norm_nonneg _)).trans
  rw [← norm_mul, show z * A.entry v = 1 from A.schur hv, norm_one]

include A in
theorem trace_bound (hv : 0 < v) : ‖transform t v - transform y v‖ ≤ 1/v := by
  have hu : ‖1 + ∑ k, (green (y k) v * b k)^2‖ ≤ 1 + (coupling y b v).im/v := by
    apply (norm_add_le _ _).trans
    rw [norm_one,coupling_im,sum_div]
    apply add_le_add le_rfl
    apply (norm_sum_le _ _).trans
    apply sum_le_sum
    intro i _
    rw [norm_pow,norm_mul,mul_pow,green_sq _ hv,Complex.norm_real,Real.norm_eq_abs,sq_abs]
    exact le_of_eq (by ring)
  rw [A.trace hv,norm_mul,le_div_iff₀ hv]
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hu (norm_nonneg _)) hv.le).trans
  convert A.entry_bound hv using 1
  field_simp
end Arrow
end TwoPoint
