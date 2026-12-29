import TwoPoint.SquareMGF
import TwoPoint.LazyMoments

/-! A square exponential moment for the masked difference. -/
noncomputable section
open Real MeasureTheory Filter
namespace TwoPoint
variable {B t q : ℝ}

theorem EntryLaw.difference_square (ν : EntryLaw B) (ht : 0 < t)
    (hs : squareFactor B*(2*t) ≤ 1/2) :
    Integrable (fun x => exp (t*x^2)) ν.difference ∧
    (∫ x, exp (t*x^2) ∂ν.difference) ≤ exp (2*(2*t+squareCost B*(2*t)^2)) := by
  let g := fun x : ℝ => exp (2*t*x^2)
  have hf : Measurable (fun z : ℝ × ℝ => z.1-z.2) := by fun_prop
  have hg : Measurable (fun x => exp (t*x^2)) := by fun_prop
  obtain ⟨hi,he⟩ := ν.square_positive (by positivity) hs
  have hh (z : ℝ × ℝ) : exp (t*(z.1-z.2)^2) ≤ g z.1 * g z.2 := by
    unfold g
    rw [← exp_add,exp_le_exp]
    linarith [mul_nonneg ht.le (sq_nonneg (z.1+z.2))]
  unfold difference
  rw [integrable_map_measure hg.aestronglyMeasurable hf.aemeasurable,
    integral_map hf.aemeasurable hg.aestronglyMeasurable]
  simp only [Function.comp_def]
  have hpos : ∀ᵐ z ∂ν.copies, 0 ≤ exp (t*(z.1-z.2)^2) :=
    Eventually.of_forall fun _ => (exp_pos _).le
  constructor
  · apply (hi.mul_prod hi).mono' (by fun_prop)
    filter_upwards with z
    rw [Real.norm_of_nonneg (exp_pos _).le]
    exact hh z
  apply (integral_mono_of_nonneg hpos (hi.mul_prod hi) (Eventually.of_forall hh)).trans
  unfold copies
  rw [integral_prod_mul g g,two_mul (2*t+_),exp_add]
  exact mul_le_mul he he (integral_nonneg fun _ => (exp_pos _).le) (exp_pos _).le

theorem EntryLaw.lazy_square (ν : EntryLaw B) (hq : 0 ≤ q) (hq' : q ≤ 1) (ht : 0 < t)
    (hs : squareFactor B*(2*t) ≤ 1/2) :
    Integrable (fun x => exp (t*x^2)) (ν.lazyLaw q) ∧
    (∫ x, exp (t*x^2) ∂ν.lazyLaw q) ≤ exp (2*(2*t+squareCost B*(2*t)^2)) := by
  obtain ⟨hi,he⟩ := ν.difference_square ht hs
  have h₁ : Integrable (fun x => exp (t*x^2)) (ENNReal.ofReal (1-q) • Measure.dirac (0:ℝ)) :=
    (integrable_dirac (by finiteness)).smul_measure ENNReal.ofReal_ne_top
  have h₂ := hi.smul_measure (ENNReal.ofReal_ne_top (r := q))
  refine ⟨h₁.add_measure h₂,?_⟩
  unfold lazyLaw
  rw [integral_add_measure h₁ h₂,integral_smul_measure,integral_smul_measure,integral_dirac,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hq'),ENNReal.toReal_ofReal hq,
    smul_eq_mul,smul_eq_mul,zero_pow (by decide : 2 ≠ 0),mul_zero,exp_zero]
  have h₃ : 1 ≤ exp (2*(2*t+squareCost B*(2*t)^2)) :=
    one_le_exp_iff.mpr (by have := squareCost_pos B; positivity)
  linarith [mul_le_mul_of_nonneg_left he hq,mul_le_mul_of_nonneg_left h₃ (sub_nonneg.mpr hq')]

end TwoPoint
