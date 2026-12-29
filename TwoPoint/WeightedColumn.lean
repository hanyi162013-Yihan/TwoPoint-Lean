import TwoPoint.PointwisePhase

/-! Turn the exponential tilt into a finite positive measure, and
remove the translation of each quadratic test by a unit scalar. -/
noncomputable section
open MeasureTheory Real Filter
open scoped RealInnerProductSpace
namespace TwoPoint
variable {B : ℝ} {n : ℕ}
def weight (v : Vec n) (x : Col n) := exp ⟪v,column x⟫

theorem column_continuous : Continuous (column (n := n)) :=
  PiLp.continuous_toLp 2 (fun _ => ℝ)
theorem weight_continuous (v : Vec n) : Continuous (weight v) :=
  (continuous_const.inner (𝕜 := ℝ) column_continuous).rexp

namespace EntryLaw
variable (ν : EntryLaw B) (v : Vec n)

def weightedLaw := (ν.cols n).withDensity (fun x => ENNReal.ofReal (weight v x))

theorem weight_integrable : Integrable (weight v) (ν.cols n) := by
  have h := tilt_integrable ν v (fun _ => true)
  have he : slice (fun _ : Fin n => true) = column := by ext; simp [slice,column]
  simp_rw [tilt_norm,he] at h
  exact h

instance : IsFiniteMeasure (ν.weightedLaw v) := by
  constructor
  rw [weightedLaw,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  exact (ν.weight_integrable v).lintegral_lt_top

theorem weighted_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (g : Col n → E) :
    (∫ x, g x ∂ν.weightedLaw v) = ∫ x, weight v x • g x ∂ν.cols n := by
  unfold weightedLaw
  rw [integral_withDensity_eq_integral_toReal_smul (weight_continuous v).measurable.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (show 0 ≤ weight v _ from (exp_pos _).le)]

theorem weighted_event {S : Set (Col n)} (hs : MeasurableSet S) :
    (ν.weightedLaw v).real S = ∫ x in S, weight v x ∂ν.cols n := by
  rw [← integral_indicator_one hs,weighted_integral,← integral_indicator hs]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    by_cases hx : x ∈ S <;> simp [hx]

theorem weighted_cos (R : Operator n) (a : ℝ) :
    (∫ x, cos (2*π*(phase R (column x)-a)) ∂ν.weightedLaw v) ≤ quadraticChar ν R v := by
  have hm : Measurable (fun x => 2*π*(phase R (column x)-a)) :=
    measurable_const.mul (((phase_continuous R).comp column_continuous).measurable.sub measurable_const)
  rw [cos_average hm]
  apply (Complex.re_le_norm _).trans
  rw [weighted_integral]
  have he : ∀ x : Col n, weight v x • wave (2*π*(phase R (column x)-a)) =
      qWave ((2*π) • R) v x * wave (-(2*π*a)) := by
    intro x
    rw [mul_sub,sub_eq_add_neg,wave_add,Complex.real_smul,← mul_assoc]
    simp only [qWave,weight,phase,LinearMap.smul_apply,real_inner_smul_right]
  simp_rw [he]
  rw [integral_mul_const,norm_mul,wave_norm,mul_one]
  exact le_rfl
end EntryLaw
end TwoPoint
