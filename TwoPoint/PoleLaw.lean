import TwoPoint.PoleGram
noncomputable section
open Real MeasureTheory Filter Finset
open scoped RealInnerProductSpace
namespace TwoPoint.Uniform
open Plane
variable {B D c a b h U δ C ε R N x y α : ℝ} {m : Sample B} {W : m.Ω}
  {θ : ℝ × ℝ} {i : Fin m.n}

open scoped ENNReal
open Fresnel
namespace Selection
variable (S : Selection m W N x y)

theorem major_cont (R : ℝ) : Continuous (S.major R) := by
  unfold major density gram bell coord
  have h (j : Fin m.n) := pick_cont (m.basis W j)
  fun_prop

theorem major_integrable (R : ℝ) (hi : Integrable (S.mix θ) (m.law.cols m.n)) :
    Integrable (S.major R) (m.law.cols m.n) := by
  apply (hi.norm.const_mul (gramFactor R)).congr
  refine Eventually.of_forall fun X => ?_
  change gramFactor R * ‖S.mix θ X‖ = S.major R X
  rw [mix,Fresnel.blend,norm_mul,Complex.norm_real,Real.norm_of_nonneg (density_nonneg _ _ _ _ _ _ _),
    (carrier_unit _).2,mul_one]
  rfl

def law (R : ℝ) := (m.law.cols m.n).withDensity (fun X => ENNReal.ofReal (S.major R X))

theorem finite (R : ℝ) (hi : Integrable (S.mix θ) (m.law.cols m.n)) :
    IsFiniteMeasure (S.law R) := by
  constructor
  rw [law,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  exact (S.major_integrable R hi).lintegral_lt_top

theorem dominates (R : ℝ) [IsFiniteMeasure (S.law R)] (T : Set (Col m.n)) :
    (m.law.cols m.n).real (gramRegion m W N R x y ∩ T) ≤ (S.law R).real T := by
  let A := {X | 1 ≤ S.major R X} ∩ toMeasurable (S.law R) T
  have ha : MeasurableSet A := (measurableSet_le measurable_const (S.major_cont R).measurable).inter
    (measurableSet_toMeasurable _ _)
  apply (measureReal_mono (μ := m.law.cols m.n) (s₁ := gramRegion m W N R x y ∩ T) (s₂ := A) (fun _ h =>
    ⟨S.major_one h.1,subset_toMeasurable _ _ h.2⟩) (measure_ne_top _ _)).trans
  have hb : (S.law R).real A ≤ (S.law R).real T := by
    simpa only [Measure.real_def,measure_toMeasurable] using
      measureReal_mono (μ := S.law R) (Set.inter_subset_right (s := {X | 1 ≤ S.major R X})
        (t := toMeasurable (S.law R) T)) (measure_ne_top _ _)
  apply le_trans _ hb
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  rw [law,withDensity_apply _ ha]
  apply le_trans _ (lintegral_mono_ae (f := fun _ => (1:ℝ≥0∞)) ?_)
  · simp
  exact (ae_restrict_mem ha).mono fun _ h => ENNReal.one_le_ofReal.mpr h.1

theorem phase_eq (X : Col m.n) (θ : ℝ × ℝ) :
    phase (multiplier (m.basis W) (symbol m W N x y (pure θ))) (column X) =
      θ.1*Q m W N x X+θ.2*Q m W N y X := by
  simp only [Q,phase,inverseAt,multiplier_phase,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [pure_eval,coeff,coeff]
  ring

theorem char_eq (R : ℝ) (θ : ℝ × ℝ) :
    char2 (S.law R) (Q m W N x) (Q m W N y) θ =
    gramFactor R * ‖∫ X, S.mix θ X ∂m.law.cols m.n‖ := by
  rw [char2,law,integral_withDensity_eq_integral_toReal_smul
    (S.major_cont R).measurable.ennreal_ofReal (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (S.major_nonneg R _),Complex.real_smul,major,
    Complex.ofReal_mul,mul_assoc (gramFactor R:ℂ),← phase_eq]
  rw [integral_const_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg (gramFactor_pos _).le]
  rfl
end Selection
end TwoPoint.Uniform
