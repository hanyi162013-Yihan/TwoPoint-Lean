import TwoPoint.Model

/-! The scalar law used to thicken frame centers in Lemma 12.5. -/
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal
namespace TwoPoint

def cubeLaw : Measure ℝ :=
  ENNReal.ofReal (1/2) • volume.restrict (Icc (-1:ℝ) 1)

instance cube_probability : IsProbabilityMeasure cubeLaw := by
  constructor
  rw [cubeLaw,Measure.smul_apply,smul_eq_mul,Measure.restrict_apply MeasurableSet.univ,
    univ_inter,Real.volume_Icc,← ENNReal.ofReal_mul (by norm_num)]
  norm_num

theorem cube_support : ∀ᵐ x ∂cubeLaw, |x| ≤ 1 := by
  rw [ae_iff,cubeLaw,Measure.smul_apply,Measure.restrict_apply' measurableSet_Icc]
  have h : {x : ℝ | ¬ |x| ≤ 1} ∩ Icc (-1:ℝ) 1 = ∅ := by
    exact eq_empty_of_forall_notMem fun x hx => hx.1 (abs_le.mpr hx.2)
  rw [h,measure_empty,smul_zero]

theorem cube_centered : (∫ x, x ∂cubeLaw) = 0 := by
  rw [cubeLaw,integral_smul_measure,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1),integral_id]
  norm_num

def cubePrice := 2*(√(2*π))⁻¹*exp (-1)

theorem cubePrice_pos : 0 < cubePrice := by unfold cubePrice; positivity

theorem shifted_cube {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) (x : ℝ) :
    ENNReal.ofReal (cubePrice*t*exp (-(x^2))) • cubeLaw.map (fun y => x+t*y) ≤
      gaussianReal 0 1 := by
  let I := Icc (x-t) (x+t)
  let c := (√(2*π))⁻¹*exp (-1-x^2)
  have hlow (z : ℝ) (hz : z ∈ I) : ENNReal.ofReal c ≤ gaussianPDF 0 1 z := by
    apply ENNReal.ofReal_le_ofReal
    simp only [c,gaussianPDFReal,NNReal.coe_one,mul_one,sub_zero]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply exp_le_exp.mpr
    have ha : |z-x| ≤ 1 := abs_le.mpr ⟨by linarith [hz.1],by linarith [hz.2]⟩
    have hb := pow_le_pow_left₀ (abs_nonneg _) ha 2
    rw [sq_abs] at hb
    nlinarith [sq_nonneg (z-2*x)]
  refine Measure.le_iff.mpr fun S hS => ?_
  have he : (fun y => x+t*y) ⁻¹' S ∩ Icc (-1:ℝ) 1 =
      (fun y => t*y) ⁻¹' ((fun y => x+y) ⁻¹' (S ∩ I)) := by
    ext y
    simp only [mem_inter_iff,mem_preimage,I,mem_Icc]
    constructor
    · rintro ⟨h,h₁,h₂⟩
      exact ⟨h,by nlinarith,by nlinarith⟩
    · rintro ⟨h,h₁,h₂⟩
      exact ⟨h,by nlinarith,by nlinarith⟩
  have hI : MeasurableSet I := measurableSet_Icc
  rw [Measure.smul_apply,smul_eq_mul,Measure.map_apply (by fun_prop) hS,cubeLaw,
    Measure.smul_apply,smul_eq_mul,Measure.restrict_apply' measurableSet_Icc,he,
    Real.volume_preimage_mul_left ht.ne',show (fun y : ℝ => x+y) = (fun y => y+x) from funext (add_comm x),
    measure_preimage_add_right,abs_of_pos (inv_pos.mpr ht),
    ← mul_assoc,← mul_assoc,← ENNReal.ofReal_mul (by have := cubePrice_pos; positivity),
    ← ENNReal.ofReal_mul (by have := cubePrice_pos; positivity),gaussianReal_apply _ one_ne_zero]
  have hcoeff : cubePrice*t*exp (-(x^2))*(1/2)*t⁻¹ = c := by
    unfold cubePrice c
    rw [sub_eq_add_neg,exp_add]
    field_simp
  rw [hcoeff,← setLIntegral_const]
  exact (setLIntegral_mono' (hS.inter hI) fun z hz => hlow z hz.2).trans
    (lintegral_mono_set inter_subset_left)
end TwoPoint
