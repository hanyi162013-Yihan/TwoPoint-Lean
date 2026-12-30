import TwoPoint.UpperDescent
import TwoPoint.Factorial

/-! Lemma 2.4 for real centers. The Poisson kernel at height one
dominates both counts on unit windows and truncated inverse squares. -/
noncomputable section
open Real MeasureTheory Finset
namespace TwoPoint.Uniform
variable {B : ℝ} (s : Sample B)

theorem poisson_tail (B : ℝ) :
    ∃ C c : ℝ, 1 ≤ C ∧ 0 < c ∧ ∀ (s : Sample B) (x u : ℝ), 0 ≤ u →
    s.μ.real {ω | u ≤ (s.stieltjes ω x 1).im} ≤ C*err c u := by
  obtain ⟨M,C,c,hM,hC,hc,H⟩ := upper_stieltjes B
  let a := c/(2*M)
  have hMp : 0 < M := by linarith
  have ha : 0 < a := by unfold a; positivity
  let D := max C (err a (8*M))⁻¹
  have hD : C ≤ D := le_max_left _ _
  refine ⟨D,a,hC.trans hD,ha,?_⟩
  intro s x u _
  rcases le_total u (8*M) with hu|hu
  · have he : err a (8*M) ≤ err a u := exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left hu (by linarith))
    exact measureReal_le_one.trans ((inv_mul_cancel₀ (err_pos a (8*M)).ne').symm.le.trans
      (mul_le_mul (le_max_right _ _) he (err_pos _ _).le (by linarith)))
  let v := u/(2*M)
  have hv : 4 ≤ v := (le_div_iff₀ (by positivity)).mpr (by linarith)
  have he : err c v = err a u := by unfold err v a; congr 1; ring
  have h := H s x v hv
  rw [he] at h
  apply le_trans _ (h.trans (mul_le_mul_of_nonneg_right hD (err_pos _ _).le))
  apply measureReal_mono _ (measure_ne_top _ _)
  intro ω hw
  have h₁ : 1/v*(s.stieltjes ω x 1).im ≤ (s.stieltjes ω x v).im := by
    rw [Sample.stieltjes,Sample.stieltjes,transform_im,transform_im,mul_sum]
    exact sum_le_sum fun i _ => (poisson_heights zero_lt_one (by linarith : 1 ≤ v) _).1
  have hv₀ : 0 < v := by linarith
  have h₂ := (mul_le_mul_of_nonneg_left (show u ≤ (s.stieltjes ω x 1).im from hw)
    (by positivity : 0 ≤ 1/v)).trans h₁
  have hu' : 0 < u := by linarith
  rw [show 1/v*u = 2*M by unfold v; field_simp] at h₂
  exact lt_of_lt_of_le (by linarith) h₂

theorem count_poisson (ω : s.Ω) (x : ℝ) :
    (pointCount (s.eig ω) x 1:ℝ) ≤ 2*(s.stieltjes ω x 1).im := by
  rw [Sample.stieltjes,transform_im,pointCount,← sum_boole,
    mul_sum]
  apply sum_le_sum
  intro i _
  split_ifs with h
  · have hp := poisson_inside zero_lt_one (show |s.levels ω √s.N x i| ≤ 1 from h)
    linarith
  exact mul_nonneg (by norm_num) (poisson_nonneg zero_lt_one _)

theorem lemma24_count (B : ℝ) :
    ∃ C c : ℝ, 1 ≤ C ∧ 0 < c ∧ ∀ (s : Sample B) (x u : ℝ), 1 ≤ u →
    s.μ.real {ω | u ≤ (pointCount (s.eig ω) x 1:ℝ)} ≤ C*err c u := by
  obtain ⟨C,c,hC,hc,H⟩ := poisson_tail B
  refine ⟨C,c/2,hC,by positivity,?_⟩
  intro s x u hu
  have h := H s x (u/2) (by linarith)
  rw [show err c (u/2) = err (c/2) u by unfold err; congr 1; ring] at h
  apply le_trans _ h
  apply measureReal_mono _ (measure_ne_top _ _)
  intro ω hw
  exact (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
    (by linarith [show u ≤ (pointCount (s.eig ω) x 1:ℝ) from hw, count_poisson s ω x])

def truncated (x : ℝ) := 1/max 1 (x^2)
def kStar (N x y : ℝ) (ω : s.Ω) := 2 + ∑ i, min 1
  (truncated (√N*s.ev ω i-x)+truncated (√N*s.ev ω i-y))

theorem kStar_measurable (N x y : ℝ) : Measurable (kStar s N x y) := by
  have h (i) : Measurable (fun ω => s.ev ω i) := Paper.measurable_eigen s i
  unfold kStar truncated
  fun_prop

theorem kStar_bounds (N x y : ℝ) (ω : s.Ω) : 2 ≤ kStar s N x y ω ∧
    kStar s N x y ω ≤ 2+s.N := by
  constructor
  · apply le_add_of_nonneg_right
    apply sum_nonneg
    intro i _
    unfold truncated
    positivity
  apply add_le_add le_rfl
  have h := sum_le_sum (s := univ) (fun i _ => min_le_left (1:ℝ)
    (truncated (√N*s.ev ω i-x)+truncated (√N*s.ev ω i-y)))
  simpa [Sample.N] using h
end TwoPoint.Uniform
