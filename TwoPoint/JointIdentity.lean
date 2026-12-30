import TwoPoint.FairSwaps
import TwoPoint.WeightedColumn
/-! Exact symmetrization of the joint linear and quadratic phase.
The sum and the set of nonzero differences are kept on one space. -/
noncomputable section
open MeasureTheory Real Finset Filter
open scoped RealInnerProductSpace
namespace TwoPoint.Uniform
variable {n : ℕ} {B : ℝ} (ν : EntryLaw B) (T : Operator n) (v : Vec n)

def jointPhase (X : Col n) := phase T (column X) + ⟪column X,v⟫
def jointChar := ‖∫ X, wave (2*π*jointPhase T v X) ∂ν.cols n‖
def direction (z : Col n × Col n) := T (diffSum z)+v

theorem phase_measurable : Measurable (jointPhase T v) :=
  ((phase_continuous T).comp column_continuous).measurable.add
    (column_continuous.inner (𝕜 := ℝ) continuous_const).measurable

theorem phase_diff (hs : ∀ u w, ⟪u,T w⟫ = ⟪T u,w⟫) (z : Col n × Col n) :
    2*π*(jointPhase T v z.1-jointPhase T v z.2) =
      ∑ i, 2*π*mismatch z i*direction T v z i := by
  have he : jointPhase T v z.1-jointPhase T v z.2 =
      ⟪column z.1-column z.2,direction T v z⟫ := by
    simp only [jointPhase,phase,direction,diffSum,map_add,inner_sub_left,inner_add_right]
    rw [hs (column z.1) (column z.2),real_inner_comm (column z.2) (T (column z.1))]
    ring
  rw [he,EuclideanSpace.inner_eq_star_dotProduct,dotProduct,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  simp [mismatch,column,mul_assoc,mul_comm]

theorem joint_identity (hs : ∀ u w, ⟪u,T w⟫ = ⟪T u,w⟫) :
    (jointChar ν T v)^2 =
      ∫ z, ∏ i, cos (2*π*mismatch z i*direction T v z i) ∂ν.twins n := by
  let F := fun z : Col n × Col n => 2*π*(jointPhase T v z.1-jointPhase T v z.2)
  have hF : Measurable F := measurable_const.mul (((phase_measurable T v).comp measurable_fst).sub
    ((phase_measurable T v).comp measurable_snd))
  have hm : IsProbabilityMeasure (maskLaw (1/2)) := mask_probability (by norm_num) (by norm_num)
  let μ := EntryLaw.bitLaw (1/2) n
  let G := fun j (z : Col n × Col n) => cos (F (swapColumns j z))
  have hg (j) : (∫ z, G j z ∂ν.twins n) = (jointChar ν T v)^2 := by
    rw [show (∫ z, G j z ∂ν.twins n) = ∫ z, cos (F z) ∂ν.twins n from
      push_integral (swap_preserves ν j) hF.cos.stronglyMeasurable]
    exact kernel_sq (ν.cols n) (phase_measurable T v)
  have hi : Integrable (Function.uncurry G) (μ.prod (ν.twins n)) := by
    have H : Measurable (fun p : Bits n × Col n × Col n => swapColumns p.1 p.2) := by
      apply Measurable.prodMk
      · apply Measurable.of_eval
        intro i
        exact Measurable.ite (measurableSet_eq_fun ((measurable_pi_apply i).comp measurable_fst)
          measurable_const) (by fun_prop) (by fun_prop)
      · apply Measurable.of_eval
        intro i
        exact Measurable.ite (measurableSet_eq_fun
          ((measurable_of_finite (fun j : Bits n => opposite j i)).comp measurable_fst)
          measurable_const) (by fun_prop) (by fun_prop)
    exact cos_integrable (hF.comp H) _
  have he (z : Col n × Col n) : (∫ j, G j z ∂μ) =
      ∏ i, cos (2*π*mismatch z i*direction T v z i) := by
    rw [← fair_average (fun i => 2*π*mismatch z i*direction T v z i)]
    apply integral_congr_ae
    filter_upwards with j
    unfold G F
    rw [phase_diff T v hs]
    congr 1
    apply sum_congr rfl
    intro i _
    rw [swap_difference,direction,swap_sum,direction]
    cases hj : j i <;> simp [flipSign]
  have h := integral_integral_swap hi
  change (∫ j, ∫ z, G j z ∂ν.twins n ∂μ) = ∫ z, ∫ j, G j z ∂μ ∂ν.twins n at h
  simp_rw [hg,he] at h
  rwa [integral_const,probReal_univ,one_smul] at h
end TwoPoint.Uniform
