import TwoPoint.PlaneCovariance
/-! A containing parallelogram gives an absolute constant in the
two-dimensional volume estimate. -/
noncomputable section
open MeasureTheory Real Finset
namespace TwoPoint.Uniform.Plane
variable {ι : Type*} (I : Finset ι) (f g : ι → ℝ) {δ W P l : ℝ}

theorem ellipse_volume (hd : 0 < δ) (hw : 0 ≤ W) (h : δ^2 ≤ det I f g) :
    volume {z | form I f g z ≤ W} ≤ ENNReal.ofReal (4*W/δ) := by
  let A := ∑ i ∈ I, f i^2
  let B := ∑ i ∈ I, f i*g i
  have ha : 0 < A := by
    have h' : 0 ≤ A := sum_nonneg fun _ _ => sq_nonneg _
    rcases h'.eq_or_lt with h₀|h₀
    · change δ^2 ≤ A*(∑ i ∈ I, g i^2)-B^2 at h
      rw [← h₀,zero_mul] at h
      nlinarith [sq_nonneg B]
    exact h₀
  let T := √(A*W)
  have ht : 0 ≤ T := sqrt_nonneg _
  have he : T^2 = A*W := sq_sqrt (by positivity)
  have hu : {z | form I f g z ≤ W} ⊆ strip (B/A) 0 (T/δ) (T/A) := by
    rintro ⟨x,y⟩ hz
    have h₁ := mul_le_mul_of_nonneg_left (show form I f g (x,y) ≤ W from hz) ha.le
    rw [complete_square] at h₁
    change (A*x+B*y)^2 + det I f g*y^2 ≤ A*W at h₁
    have h₂ := mul_le_mul_of_nonneg_right h (sq_nonneg y)
    constructor
    · change |y| ≤ T/δ
      rw [le_div_iff₀ hd]
      apply le_of_sq_le_sq _ ht
      rw [mul_pow,sq_abs]
      nlinarith [sq_nonneg (A*x+B*y)]
    · change |x+B/A*y-0| ≤ T/A
      rw [sub_zero,le_div_iff₀ ha, show |x+B/A*y| * A = |A*x+B*y| by
        rw [← show (x+B/A*y)*A = A*x+B*y by field_simp,abs_mul,abs_of_pos ha]]
      apply le_of_sq_le_sq _ ht
      rw [sq_abs]
      linarith [mul_nonneg (sq_nonneg δ) (sq_nonneg y)]
  apply (measure_mono hu).trans
  rw [strip_volume _ _ _ _ (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  exact le_of_eq (by field_simp; linarith)

theorem scaled_det (a : ι → ℝ)
    (h : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → |a i*a j| ≤ P) :
    det I (fun i => a i*f i) (fun i => a i*g i) ≤ P^2*det I f g := by
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 2)
  rw [mul_left_comm 2 (P^2),← binet,← binet,mul_sum]
  apply sum_le_sum
  intro i hi
  unfold score
  rw [mul_sum]
  apply sum_le_sum
  intro j hj
  by_cases he : i = j
  · subst j
    simp [mul_comm]
  have hl := pow_le_pow_left₀ (abs_nonneg _) (h i hi j hj he) 2
  rw [sq_abs] at hl
  rw [show a i*f i*(a j*g j)-a i*g i*(a j*f j) =
    (a i*a j)*(f i*g j-g i*f j) by ring,mul_pow]
  exact mul_le_mul_of_nonneg_right hl (sq_nonneg _)

theorem scaled_lower (a : ι → ℝ) (hl : 0 < l) (hP : 0 < P)
    (h : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → |a i*a j| ≤ P)
    (hs : regular I (fun i => a i*f i) (fun i => a i*g i) l) :
    (l/P)^2 ≤ det I f g := by
  rw [div_pow,div_le_iff₀ (by positivity),mul_comm]
  exact (regular_det _ _ _ hl hs).trans (scaled_det _ _ _ a h)
end TwoPoint.Uniform.Plane
