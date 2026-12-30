import TwoPoint.SwapDecay
import TwoPoint.BesselDamping
/-! Integration over the original product space, as required in (3.5).
The exceptional set can be correlated with the column sum. -/
noncomputable section
open MeasureTheory Real Finset Filter
open scoped RealInnerProductSpace
namespace TwoPoint.Uniform
variable {n : ℕ} {B c : ℝ} (ν : EntryLaw B) (T : Operator n) (v : Vec n)

theorem sum_continuous : Continuous (diffSum (n := n)) :=
  (column_continuous.comp continuous_fst).add (column_continuous.comp continuous_snd)

def sumDamping (c : ℝ) := ∫ z, exp (-c*‖T (diffSum z)‖^2) ∂ν.twins n

theorem product_integrable :
    Integrable (fun z => cosineProduct z (direction T v z)) (ν.twins n) := by
  have hd : Continuous (direction T v) :=
    (T.continuous_of_finiteDimensional.comp sum_continuous).add continuous_const
  have hf : Continuous (fun z => cosineProduct z (direction T v z)) := by
    unfold cosineProduct mismatch
    fun_prop
  apply (integrable_const (1:ℝ)).mono' hf.aestronglyMeasurable
  exact Eventually.of_forall fun _ => by rw [Real.norm_eq_abs]; exact cos_bound _ _

theorem joint_squared (hc : 0 ≤ c)
    (hs : ∀ u w, ⟪u,T w⟫ = ⟪T u,w⟫) (ho : T v = 0)
    (E : Set (Col n × Col n))
    (h : ∀ z ∉ E, ∃ I : Finset (Fin n),
      c*min (‖direction T v z‖^2) n ≤ latticeCost I (weight z) (direction T v z)) :
    (jointChar ν T v)^2 ≤ exp (-c*‖v‖^2)*sumDamping ν T c + err c n + (ν.twins n).real E := by
  rw [joint_identity ν T v hs]
  let F := toMeasurable (ν.twins n) E
  have hF := measurableSet_toMeasurable (ν.twins n) E
  have hi := damping_integrable (ν := ν.twins n)
    (T.continuous_of_finiteDimensional.comp sum_continuous) hc
  have hi' := (hi.const_mul (exp (-c*‖v‖^2))).add (integrable_const (err c n))
  have hj : Integrable (F.indicator (1 : Col n × Col n → ℝ)) (ν.twins n) :=
    (integrable_const _).indicator hF
  have he := integral_mono (product_integrable ν T v) (hi'.add hj) (by
    intro z
    simp only [Pi.add_apply,Function.comp_apply]
    by_cases hz : z ∈ F
    · rw [Set.indicator_of_mem hz,Pi.one_apply]
      exact ((le_abs_self _).trans (cos_bound _ _)).trans
        (le_add_of_nonneg_left (add_nonneg (by positivity) (err_pos _ _).le))
    rw [Set.indicator_of_notMem hz,add_zero]
    obtain ⟨I,hI⟩ := h z (fun ha => hz (subset_toMeasurable _ _ ha))
    have he : ‖direction T v z‖^2 = ‖T (diffSum z)‖^2+‖v‖^2 := by
      rw [direction,norm_add_sq_real,← hs,ho,inner_zero_right]
      ring
    rw [he] at hI
    exact split_decay hI)
  rw [integral_add' hi' hj,integral_add' (hi.const_mul _) (integrable_const _),integral_const_mul,
    integral_const,probReal_univ,one_smul,integral_indicator_one hF,Measure.real_def,
    measure_toMeasurable] at he
  exact he

theorem joint_estimate (hc : 0 ≤ c)
    (hs : ∀ u w, ⟪u,T w⟫ = ⟪T u,w⟫) (ho : T v = 0)
    (E : Set (Col n × Col n))
    (h : ∀ z ∉ E, ∃ I : Finset (Fin n),
      c*min (‖direction T v z‖^2) n ≤ latticeCost I (weight z) (direction T v z)) :
    jointChar ν T v ≤ exp (-(c/2)*‖v‖^2)*√(sumDamping ν T c) +
      √(err c n + (ν.twins n).real E) := by
  have hD : 0 ≤ sumDamping ν T c := integral_nonneg fun _ => (exp_pos _).le
  have hE := measureReal_nonneg (μ := ν.twins n) (s := E)
  have hr := err_pos c n
  apply le_of_sq_le_sq _ (by positivity)
  apply (joint_squared ν T v hc hs ho E h).trans
  rw [add_sq,mul_pow,sq_sqrt hD,sq_sqrt (by positivity),← exp_nat_mul,
    show (↑(2 : ℕ):ℝ)*(-(c/2)*‖v‖^2) = -c*‖v‖^2 by push_cast; ring]
  linarith [show 0 ≤ 2*(exp (-(c/2)*‖v‖^2)*√(sumDamping ν T c))*
    √(err c n + (ν.twins n).real E) by positivity]
end TwoPoint.Uniform
