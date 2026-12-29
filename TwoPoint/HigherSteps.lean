import TwoPoint.RowError
import TwoPoint.Interior

/-! On a path with no earlier failures, comparison to the preceding
height gives the denominator bound. At the first height use v ≥ N. -/
noncomputable section
open Real MeasureTheory Finset
namespace TwoPoint
variable {B K r δ a v : ℝ} {J : ℕ}

def stepHeight (v : ℝ) (k : ℕ) := 2^k*v

theorem step_ge (hv : 0 < v) (k : ℕ) : v ≤ stepHeight v k :=
  le_mul_of_one_le_left hv.le (one_le_pow₀ (by norm_num))

theorem step_mono (hv : 0 < v) : Monotone (stepHeight v) :=
  fun _ _ h => mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) h) hv.le

theorem step_step (v : ℝ) (k l : ℕ) : stepHeight (stepHeight v k) l = stepHeight v (k+l) := by
  unfold stepHeight
  rw [pow_add]
  ring

namespace Sample
variable (s : Sample B) (ω : s.Ω) (x : ℝ)

def passes (r v : ℝ) := 2*r ≤ (s.stieltjes ω x v).im ∧ (s.stieltjes ω x v).im ≤ 2

def past (r v : ℝ) (J : ℕ) := ∀ k, 0 < k → k ≤ J → s.passes ω x r (stepHeight v k)

theorem stieltjes_nonneg (hv : 0 < v) : 0 ≤ (s.stieltjes ω x v).im := by
  rw [stieltjes,transform_im]
  exact sum_nonneg fun _ _ => poisson_nonneg hv _

theorem stieltjes_max (hv : 0 < v) : (s.stieltjes ω x v).im ≤ s.N/v := by
  rw [stieltjes,transform_im]
  apply (sum_le_sum (s := univ) fun _ _ => poisson_ceiling hv _).trans
  simp [N,div_eq_mul_inv]

theorem stieltjes_double (hv : 0 < v) :
    (s.stieltjes ω x v).im/2 ≤ (s.stieltjes ω x (2*v)).im ∧
    (s.stieltjes ω x (2*v)).im ≤ 2*(s.stieltjes ω x v).im := by
  unfold stieltjes
  rw [transform_im,transform_im,sum_div,mul_sum]
  have h (t : ℝ) := poisson_heights hv (show v ≤ 2*v by linarith) t
  have h₁ : v/(2*v) = 1/2 := by field_simp
  have h₂ : 2*v/v = 2 := by field_simp
  simp only [h₁,h₂] at h
  exact ⟨sum_le_sum fun _ _ => by rw [div_eq_inv_mul]; simpa only [one_div] using (h _).1,
    sum_le_sum fun _ _ => (h _).2⟩

theorem past_bounds (P : Interior K r δ a) (hv : 0 < v) (hJ : s.N ≤ stepHeight v J)
    (hp : s.past ω x r v J) :
    (s.stieltjes ω x v).im ≤ 4 ∧ r ≤ ‖spectralPoint s.N x v+s.stieltjes ω x v‖ := by
  have h : (s.stieltjes ω x v).im ≤ 4 ∧ r ≤ v/s.N+(s.stieltjes ω x v).im := by
    by_cases h : J = 0
    · simp [h,stepHeight] at hJ
      have hl := (one_le_div s.positive).mpr hJ
      have hu := (div_le_one hv).mpr hJ
      exact ⟨by linarith [s.stieltjes_max ω x hv],
        by linarith [P.small,s.stieltjes_nonneg ω x hv]⟩
    · have he : stepHeight v 1 = 2*v := by simp [stepHeight]
      obtain ⟨hl,hu⟩ := hp 1 (by decide) (by omega)
      rw [he] at hl hu
      obtain ⟨h₁,h₂⟩ := s.stieltjes_double ω x hv
      exact ⟨by linarith,by linarith [div_pos hv s.positive]⟩
  exact ⟨h.1,h.2.trans (Complex.im_le_norm (spectralPoint s.N x v+s.stieltjes ω x v))⟩

end Sample
end TwoPoint
