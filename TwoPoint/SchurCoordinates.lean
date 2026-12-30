import TwoPoint.Lemma23
/-! Dictionary between the spectral formulas in §2.3 and the
basis-independent tests in the two conclusions of Lemma 2.3. -/
noncomputable section
open Real MeasureTheory Filter Finset
open scoped RealInnerProductSpace
namespace TwoPoint.Uniform
open Plane
variable {B D c a b h U δ C ε R N x y α : ℝ} {m : Sample B} {W : m.Ω}
  {θ : ℝ × ℝ} {i : Fin m.n}
variable {d l K t r M : ℝ}
open scoped ENNReal
open Fresnel

theorem Q_spectral (m : Sample B) (W : m.Ω) (N x : ℝ) (X : Col m.n) :
    Q m W N x X = ∑ i, coeff m W N x i * coord m W X i^2 :=
  multiplier_phase _ _ _

theorem D_spectral (m : Sample B) (W : m.Ω) (N x y : ℝ) (X : Col m.n) (a b : ℝ) :
    ‖a • inverseAt m W N x (column X) + b • inverseAt m W N y (column X)‖^2 =
      ∑ i, (a*coeff m W N x i + b*coeff m W N y i)^2 * coord m W X i^2 := by
  rw [← (m.basis W).sum_sq_inner_right]
  apply sum_congr rfl
  intro i _
  rw [inner_add_right,real_inner_smul_right,real_inner_smul_right,inverseAt,inverseAt,
    multiplier_inner,multiplier_inner,← mul_pow,add_mul,mul_assoc,mul_assoc]
  rfl

theorem truncated_coeff (m : Sample B) (W : m.Ω) {N x h : ℝ} (hh : 0 < h)
    (hx : away m W N x h) (i : Fin m.n) :
    truncated (√N*m.ev W i-x) = min 1 ((coeff m W N x i)^2) := by
  apply le_antisymm _ (coeff_cut _ _)
  have hp := sq_pos_of_ne_zero (abs_pos.mp (hh.trans_le (hx i)))
  unfold truncated coeff
  rw [sub_sq_comm (√N*m.ev W i),inv_pow,← one_div]
  exact le_min ((one_div_le_one_div_of_le zero_lt_one (le_max_left _ _)).trans_eq
    ((by norm_num))) (one_div_le_one_div_of_le hp (le_max_right _ _))

theorem kStar_spectral (hh : 0 < h) (hx : away m W N x h) (hy : away m W N y h) :
    kStar m N x y W = 2+∑ i, min 1 (coeff m W N x i^2 + coeff m W N y i^2) := by
  unfold kStar
  refine congrArg (2+·) (sum_congr rfl ?_)
  intro i _
  rw [truncated_coeff m W hh hx,truncated_coeff m W hh hy]
  have h₁ := sq_nonneg (coeff m W N x i)
  have h₂ := sq_nonneg (coeff m W N y i)
  simp only [min_def]
  split_ifs <;> linarith

theorem oneStar_moment (B : ℝ) {p : ℝ} (hp : 0 < p) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ (s : Sample B) (N x : ℝ), s.N ≤ N →
      Integrable (fun ω => oneStar s N x ω ^ p) s.μ ∧
      (∫ ω, oneStar s N x ω ^ p ∂s.μ) ≤ L := by
  obtain ⟨L,hL,h⟩ := lemma24_moment B hp
  refine ⟨L,hL,?_⟩
  intro s N x hn
  obtain ⟨hi,hb⟩ := h s N x x hn
  have hm : Measurable (oneStar s N x) := by
    have hv (i) : Measurable (fun ω => s.ev ω i) := Paper.measurable_eigen s i
    unfold oneStar truncated
    fun_prop
  have hp' (ω) := zero_le_one.trans (oneStar_bound s N x ω).1
  have he (ω) : oneStar s N x ω^p ≤ kStar s N x x ω^p := by
    apply rpow_le_rpow (hp' _) _ hp.le
    apply add_le_add le_rfl
    apply sum_le_sum
    intro i _
    exact le_min ((one_div_le_one_div_of_le zero_lt_one (le_max_left _ _)).trans_eq (by norm_num))
      (le_add_of_nonneg_right (by unfold truncated; positivity))
  have hi' : Integrable (fun ω => oneStar s N x ω ^ p) s.μ := by
    apply hi.mono' (hm.pow_const p).aestronglyMeasurable
    filter_upwards with ω
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (hp' _) _)]
    exact he ω
  exact ⟨hi',(integral_mono hi' hi he).trans hb⟩
end TwoPoint.Uniform
