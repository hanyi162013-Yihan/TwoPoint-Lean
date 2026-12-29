import TwoPoint.LazySquare
import TwoPoint.RoundImage

/-! The Hilbert–Schmidt cutoff for the rectangle in (11.5). -/
noncomputable section
open Real MeasureTheory Finset Filter
namespace TwoPoint
variable {B t C : ℝ} {l n : ℕ}

theorem tensor_squares {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (n : ℕ) {f : Ω → ℝ}
    (hi : Integrable (fun x => exp (t*f x)) μ)
    (he : ∫ x, exp (t*f x) ∂μ ≤ exp C) :
    Integrable (fun X => exp (t*∑ i, f (X i))) (Measure.pi (fun _ : Fin n => μ)) ∧
    (∫ X, exp (t*∑ i, f (X i)) ∂Measure.pi (fun _ : Fin n => μ)) ≤ exp (n*C) := by
  simp_rw [mul_sum,exp_sum]
  rw [exp_nat_mul]
  exact ⟨Integrable.fintype_prod (f := fun _ x => exp (t*f x)) (fun _ => hi),
    row_product μ (fun _ x => exp (t*f x)) (fun _ _ => (exp_pos _).le) (fun _ => he)⟩

theorem rectangle_cutoff (B : ℝ) : ∃ C : ℝ, 0 < C ∧
    ∀ (ν : EntryLaw B) (l n : ℕ),
      (LazyMatrix ν l n).real {P | C*l*n < hsEnergy P} ≤ err 1 ((l:ℝ)*n) := by
  let t := 1/(4*squareFactor B)
  let D := 2*(2*t+squareCost B*(2*t)^2)
  have h₀ := squareFactor_pos B
  have ht : 0 < t := by unfold t; positivity
  have hs : squareFactor B*(2*t) ≤ 1/2 := by
    unfold t
    exact le_of_eq (by field_simp; ring)
  have hD : 0 < D := by have := squareCost_pos B; unfold D; positivity
  let C := (D+1)/t
  refine ⟨C,by unfold C; positivity,?_⟩
  intro ν l n
  have hq : (0:ℝ) ≤ 1/4 := by norm_num
  have hq' : (1:ℝ)/4 ≤ 1 := by norm_num
  let := ν.lazy_probability hq hq'
  obtain ⟨hi,he⟩ := ν.lazy_square hq hq' ht hs
  obtain ⟨hi',he'⟩ := tensor_squares n (f := fun x : ℝ => x^2) hi he
  obtain ⟨hi'',he''⟩ := tensor_squares l (f := fun X : Col n => ∑ j, (X j)^2) hi' he'
  have hm := mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun _ => (exp_pos _).le) hi'' (exp (t*(C*l*n)))
  apply le_of_mul_le_mul_left _ (exp_pos (t*(C*l*n)))
  apply le_trans _ (hm.trans (he''.trans ?_))
  · apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
    exact measureReal_mono (fun P h => (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (le_of_lt h) ht.le))) (measure_ne_top _ _)
  · change exp (l*(n*D)) ≤ _
    rw [err,← exp_add,exp_le_exp]
    have hh : t*C = D+1 := mul_div_cancel₀ _ ht.ne'
    rw [← mul_assoc t,← mul_assoc t,hh]
    exact le_of_eq (by ring)
end TwoPoint
