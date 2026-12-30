import TwoPoint.Lemma31
/-! Gaussian damping of a sum of two independent columns, equation
(3.4). All translations use one event for the minor. -/
noncomputable section
open Real MeasureTheory Filter Finset
open scoped RealInnerProductSpace
namespace TwoPoint.Uniform.Fresnel
variable {B D c a b h U : ℝ} {m : Sample B} {W : m.Ω}
  {A S : Finset (Fin m.n)} {i : Fin m.n}
variable {g d r C L : ℝ} {q n : ℕ}

def sumBell (m : Sample B) (W : m.Ω) (A : Finset (Fin m.n))
    (d : ℝ) (w : Fin m.n → ℝ) (z : Col m.n × Col m.n) :=
  exp (-d*∑ i ∈ A, (w i*⟪m.basis W i,diffSum z⟫)^2)

theorem sumBell_int (m : Sample B) (W : m.Ω) (A : Finset (Fin m.n))
    (hd : 0 < d) (w : Fin m.n → ℝ) :
    Integrable (sumBell m W A d w) (m.law.twins m.n) := by
  have hi (j : Fin m.n) : Continuous (fun z => ⟪m.basis W j,diffSum z⟫) :=
    continuous_const.inner (𝕜 := ℝ) sum_continuous
  have hm : Continuous (sumBell m W A d w) := by unfold sumBell; fun_prop
  apply (integrable_const (1:ℝ)).mono' hm.aestronglyMeasurable
  filter_upwards with z
  rw [sumBell,Real.norm_of_nonneg (exp_pos _).le,exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (sum_nonneg fun _ _ => sq_nonneg _)

def gaussianWidth (d w : ℝ) := 2/(1+√d*|w|)
def gaussianPrice (d : ℝ) := 2+2/√d
theorem width_nonneg (d w : ℝ) : 0 ≤ gaussianWidth d w := by unfold gaussianWidth; positivity
theorem price_large (hd : 0 < d) : 1 ≤ gaussianPrice d := by
  unfold gaussianPrice
  linarith [show 0 ≤ 2/√d by positivity]

theorem widths_bound (hd : 0 < d) (w : Fin m.n → ℝ) (hA : A.card ≤ q) :
    widths A (fun i => gaussianWidth d (w i)) ≤ gaussianPrice d^q*∏ i ∈ A, (1+|w i|)⁻¹ := by
  apply le_trans _ (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (price_large hd) hA)
    (prod_nonneg fun _ _ => by positivity))
  rw [← prod_const,← prod_mul_distrib]
  apply Finset.prod_le_prod₀ (fun _ _ => le_min zero_le_one (width_nonneg _ _))
  intro i _
  apply (min_le_right _ _).trans
  unfold gaussianWidth gaussianPrice
  have hp := sqrt_pos.mpr hd
  field_simp
  nlinarith [mul_nonneg (sq_nonneg (√d)) (abs_nonneg (w i))]

theorem sumBell_le (w u : Fin m.n → ℝ) (hd : 0 < d) (hs : S ⊆ A)
    (hu : ∀ i ∈ S, 1 ≤ u i ∧ u i*gaussianWidth d (w i) ≤ 1) (X Y : Col m.n) :
    sumBell m W A d w (X,Y) ≤ bell m W S u (fun i => -pick (m.basis W i) Y) X := by
  rw [sumBell,bell,← exp_sum,sum_neg_distrib,neg_mul,exp_le_exp,neg_le_neg_iff,mul_sum]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg hs
    (f := fun i => d*(w i*⟪m.basis W i,diffSum (X,Y)⟫)^2) fun _ _ _ => by positivity)
  apply sum_le_sum
  intro i hi
  have hv := (hu i hi).2
  rw [gaussianWidth,← mul_div_assoc,div_le_iff₀ (by positivity)] at hv
  have ht : u i ≤ √d*|w i| := by linarith [(hu i hi).1]
  have hh := pow_le_pow_left₀ (zero_le_one.trans (hu i hi).1) ht 2
  rw [mul_pow,sq_abs,Real.sq_sqrt hd.le] at hh
  simp only [pick,diffSum,inner_add_right,sub_neg_eq_add,mul_pow,← mul_assoc]
  exact mul_le_mul_of_nonneg_right hh (sq_nonneg _)
end TwoPoint.Uniform.Fresnel
