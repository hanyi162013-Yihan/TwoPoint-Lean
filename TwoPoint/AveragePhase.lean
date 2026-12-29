import TwoPoint.ColumnPhase

/-! Hölder's inequality and averaging over the mask. Since the left
side of decoupling is independent of the mask, it suffices to choose one
whose integral of the inner modulus is at most its mean. -/
noncomputable section
open MeasureTheory Real Filter
open scoped RealInnerProductSpace
namespace TwoPoint
variable {B q : ℝ} {n : ℕ}

theorem doubleTilt_nonneg (v : Vec n) (j : Bits n) (z : Col n × Col n) :
    0 ≤ doubleTilt v j z := mul_nonneg (norm_nonneg _) (norm_nonneg _)

theorem bounded_integrable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {f : X → ℝ} (hf : StronglyMeasurable f) (h : ∀ x, 0 ≤ f x ∧ f x ≤ 1) :
    Integrable f μ := (integrable_const (1:ℝ)).mono' hf.aestronglyMeasurable
      (Eventually.of_forall fun x => by rw [Real.norm_of_nonneg (h x).1]; exact (h x).2)

variable (ν : EntryLaw B) (R : Operator n) (j : Bits n) {v : Vec n}

theorem fixed_mask_bound (hs : ∀ x y, ⟪x,R y⟫ = ⟪R x,y⟫) (hv : ‖v‖ ≤ 1) :
    quadraticChar ν R v ≤ tiltBound B * (∫ z, innerChar ν R j z ∂ν.twins n)^(3/8:ℝ) := by
  obtain ⟨hi,h4⟩ := doubleTilt_four ν v j hv
  have hf : MemLp (doubleTilt v j) (ENNReal.ofReal 4) (ν.twins n) := by
    apply (integrable_norm_rpow_iff (doubleTilt_integrable ν v j).aestronglyMeasurable
      (by norm_num) ENNReal.ofReal_ne_top).mp
    simp_rw [Real.norm_of_nonneg (doubleTilt_nonneg _ _ _)]
    norm_num
    exact hi
  have hg : MemLp (innerChar ν R j) (ENNReal.ofReal (4/3)) (ν.twins n) :=
    MemLp.of_bound (innerChar_measurable ν R j).aestronglyMeasurable 1
      (Eventually.of_forall fun z => by
        rw [Real.norm_of_nonneg (innerChar_bound ν R j z).1]
        exact (innerChar_bound ν R j z).2)
  apply fourth_moment_tilt hf hg (Eventually.of_forall (doubleTilt_nonneg _ _))
    (Eventually.of_forall fun z => (innerChar_bound ν R j z).1) (tiltBound_pos _).le
    (integral_nonneg fun z => (innerChar_bound ν R j z).1) (column_decoupling ν R j hs hv)
  · have ht : 1 ≤ tiltBound B := one_le_exp_iff.mpr (by positivity)
    have h₁ : (∫ z, (doubleTilt v j z)^(4:ℝ) ∂ν.twins n) ≤ (tiltBound B)^4 := by
      norm_num
      exact h4.trans (pow_le_pow_right₀ ht (by decide))
    apply (rpow_le_rpow (integral_nonneg fun z => rpow_nonneg (doubleTilt_nonneg _ _ _) _)
      h₁ (by norm_num : (0:ℝ) ≤ 1/4)).trans
    rw [← Real.rpow_natCast_mul (tiltBound_pos _).le]
    norm_num
  · have h₀ := innerChar_bound ν R j
    have hi' : Integrable (innerChar ν R j) (ν.twins n) :=
      bounded_integrable (innerChar_measurable _ _ _) h₀
    have hle : ∀ z, (innerChar ν R j z)^(4/3:ℝ) ≤ innerChar ν R j z :=
      fun z => rpow_le_self_of_le_one (h₀ z).1 (h₀ z).2 (by norm_num)
    apply integral_mono _ hi' hle
    apply hi'.mono' ((innerChar_measurable ν R j).measurable.pow_const _).aestronglyMeasurable
    exact Eventually.of_forall fun z => by rw [Real.norm_of_nonneg (rpow_nonneg (h₀ z).1 _)]; exact hle z

def modulus (ν : EntryLaw B) (R : Operator n) (z : Split n) := innerChar ν R z.1 z.2

theorem modulus_integrable [IsProbabilityMeasure (maskLaw q)] :
    Integrable (modulus ν R) (ν.splitLaw q n) := by
  have hg : Measurable (modulus ν R) := by
    apply measurable_from_prod_countable_right
    intro j
    exact (innerChar_measurable ν R j).measurable
  exact bounded_integrable hg.stronglyMeasurable fun z => innerChar_bound ν R z.1 z.2

theorem averaged_phase [IsProbabilityMeasure (maskLaw q)]
    (hs : ∀ x y, ⟪x,R y⟫ = ⟪R x,y⟫) (hv : ‖v‖ ≤ 1) :
    quadraticChar ν R v ≤ tiltBound B * (∫ z, modulus ν R z ∂ν.splitLaw q n)^(3/8:ℝ) := by
  have hi := modulus_integrable (q := q) ν R
  obtain ⟨j,hj⟩ := exists_le_integral hi.integral_prod_left
  apply (fixed_mask_bound ν R j hs hv).trans
  apply mul_le_mul_of_nonneg_left _ (tiltBound_pos _).le
  rw [integral_prod _ hi]
  exact rpow_le_rpow (integral_nonneg fun z => (innerChar_bound ν R j z).1) hj (by norm_num)
end TwoPoint
