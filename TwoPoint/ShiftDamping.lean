import TwoPoint.ShiftLattice
/-! A joint estimate with arbitrary bounded shifts of the linear
frequency. The unshifted vector is killed by the quadratic operator. -/
noncomputable section
open MeasureTheory Real Filter Finset
open scoped RealInnerProductSpace
namespace TwoPoint.Uniform
variable {n : ℕ} {B c R : ℝ} (ν : EntryLaw B) (T : Operator n) (v : Vec n)

theorem shift_squared {u : Vec n} (hu : ‖u‖ ≤ R) (hc : 0 < c)
    (hs : ∀ u w, ⟪u,T w⟫ = ⟪T u,w⟫) (ho : T v = 0)
    (E : Set (Col n × Col n))
    (h : ∀ z ∉ E,
      c*min (‖direction T v z‖^2) n ≤ latticeCost (active B z) (weight z) (direction T v z)) :
    (jointChar ν T (v+u))^2 ≤ penalty B R*
      (exp (-(c/2)*‖v‖^2)*sumDamping ν T (c/2) + err (c/2) n) + (ν.twins n).real E := by
  rw [joint_identity ν T (v+u) hs]
  have hp := zero_lt_one.trans_le (penalty_one B R)
  let F := toMeasurable (ν.twins n) E
  have hF := measurableSet_toMeasurable (ν.twins n) E
  have hi := damping_integrable (ν := ν.twins n)
    (T.continuous_of_finiteDimensional.comp sum_continuous) (half_pos hc).le
  have hi' := (hi.const_mul (exp (-(c/2)*‖v‖^2))).add (integrable_const (err (c/2) n))
  have hg := hi'.const_mul (penalty B R)
  have hj : Integrable (F.indicator (1 : Col n × Col n → ℝ)) (ν.twins n) :=
    (integrable_const _).indicator hF
  have he := integral_mono (product_integrable ν T (v+u)) (hg.add hj) (by
    intro z
    simp only [Pi.add_apply,Function.comp_apply]
    by_cases hz : z ∈ F
    · rw [Set.indicator_of_mem hz,Pi.one_apply]
      exact ((le_abs_self _).trans (cos_bound _ _)).trans
        (le_add_of_nonneg_left (mul_nonneg hp.le (add_nonneg (by positivity) (err_pos _ _).le)))
    rw [Set.indicator_of_notMem hz,add_zero]
    have hI := h z (fun ha => hz (subset_toMeasurable _ _ ha))
    have he : ‖direction T v z‖^2 = ‖T (diffSum z)‖^2+‖v‖^2 := by
      rw [direction,norm_add_sq_real,← hs,ho,inner_zero_right]
      ring
    rw [he] at hI
    rw [show direction T (v+u) z = direction T v z + u by simp [direction,add_assoc]]
    exact shifted_cos B hu hI)
  rw [integral_add' hg hj,integral_const_mul,integral_add' (hi.const_mul _) (integrable_const _),integral_const_mul,
    integral_const,probReal_univ,one_smul,integral_indicator_one hF,Measure.real_def,
    measure_toMeasurable] at he
  exact he
end TwoPoint.Uniform
