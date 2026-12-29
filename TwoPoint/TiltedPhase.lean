import TwoPoint.TiltMoments

/-! Identify the tilted characteristic function with the split integral
in the weighted Cauchy–Schwarz estimate. -/
noncomputable section
open MeasureTheory Real Filter
open scoped RealInnerProductSpace ComplexConjugate
namespace TwoPoint
variable {B : ℝ} {n : ℕ}
abbrev Operator (n : ℕ) := Vec n →ₗ[ℝ] Vec n

def qWave (R : Operator n) (v : Vec n) (x : Col n) :=
  (exp ⟪v,column x⟫ : ℂ) * wave (phase R (column x))

def splitPhase (R : Operator n) (v : Vec n) (j : Bits n) :=
  tilted R (slice (opposite j)) (slice j) (blockTilt v j)

variable (ν : EntryLaw B) (R : Operator n) (v : Vec n) (j : Bits n)
theorem wave_continuous : Continuous wave := by unfold wave; fun_prop

theorem phase_continuous : Continuous (phase R) :=
  continuous_id.inner (𝕜 := ℝ) R.continuous_of_finiteDimensional

theorem qWave_continuous : Continuous (qWave R v) := by
  have hc : Continuous (column (n := n)) := PiLp.continuous_toLp 2 (fun _ => ℝ)
  exact (Complex.continuous_ofReal.comp ((continuous_const.inner (𝕜 := ℝ) hc).rexp)).mul
    (wave_continuous.comp ((phase_continuous R).comp hc))

theorem splitPhase_continuous : Continuous (Function.uncurry (splitPhase R v j)) :=
  ((tilt_continuous v j).comp continuous_snd).mul (wave_continuous.comp
    ((phase_continuous R).comp (((slice_continuous (opposite j)).comp continuous_fst).add
      ((slice_continuous j).comp continuous_snd))))

theorem splitPhase_norm (x y : Col n) :
    ‖splitPhase R v j x y‖ = ‖blockTilt v j y‖ := by
  rw [splitPhase,tilted,norm_mul,wave_norm,mul_one]

theorem splitPhase_memLp :
    MemLp (fun x => ∫ y, splitPhase R v j x y ∂ν.cols n) 2 (ν.cols n) := by
  apply MemLp.of_bound (splitPhase_continuous R v j).stronglyMeasurable.integral_prod_right.aestronglyMeasurable
    (∫ y, ‖blockTilt v j y‖ ∂ν.cols n)
  apply Eventually.of_forall
  intro x
  apply (norm_integral_le_integral_norm _).trans
  simp_rw [splitPhase_norm]
  exact le_rfl

theorem splitPhase_product :
    Integrable (fun w : Col n × (Col n × Col n) =>
      splitPhase R v j w.1 w.2.1 * conj (splitPhase R v j w.1 w.2.2))
        ((ν.cols n).prod (ν.twins n)) := by
  have hc := splitPhase_continuous R v j
  have ha : Continuous (fun w : Col n × (Col n × Col n) => (w.1,w.2.1)) := by fun_prop
  have hb : Continuous (fun w : Col n × (Col n × Col n) => (w.1,w.2.2)) := by fun_prop
  have h₁ := hc.comp ha
  have h₂ := hc.comp hb
  have hp : Continuous (fun w : Col n × (Col n × Col n) =>
      splitPhase R v j w.1 w.2.1 * conj (splitPhase R v j w.1 w.2.2)) :=
    h₁.mul (continuous_star.comp h₂)
  apply ((doubleTilt_integrable ν v j).comp_snd (ν.cols n)).mono'
    hp.aestronglyMeasurable
  exact Eventually.of_forall fun w => by
    rw [norm_mul,Complex.norm_conj,splitPhase_norm,splitPhase_norm]
    exact le_rfl

theorem qWave_mix (z : Col n × Col n) :
    qWave R v (mix j z) = blockTilt v (opposite j) z.1 * splitPhase R v j z.1 z.2 := by
  unfold qWave splitPhase tilted blockTilt
  rw [mix_eq,inner_add_right,exp_add,Complex.ofReal_mul,mul_assoc]

theorem qWave_split :
    (∫ x, qWave R v x ∂ν.cols n) =
      ∫ x, blockTilt v (opposite j) x*(∫ y, splitPhase R v j x y ∂ν.cols n) ∂ν.cols n := by
  let f := fun z : Col n × Col n => blockTilt v (opposite j) z.1*splitPhase R v j z.1 z.2
  have hi : Integrable f (ν.twins n) := by
    apply ((tilt_integrable ν v (opposite j)).mul_prod (tilt_integrable ν v j)).mono'
      (((tilt_continuous v (opposite j)).comp continuous_fst).mul
        (splitPhase_continuous R v j)).aestronglyMeasurable
    exact Eventually.of_forall fun z => by
      change ‖blockTilt v (opposite j) z.1*splitPhase R v j z.1 z.2‖ ≤ _
      rw [norm_mul,splitPhase_norm]
  rw [← push_integral (ν.mix_law j) (qWave_continuous R v).stronglyMeasurable]
  simp_rw [qWave_mix]
  rw [integral_prod f hi]
  simp only [f,integral_const_mul]
end TwoPoint
