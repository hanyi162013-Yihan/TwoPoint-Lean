import TwoPoint.LineMinor
noncomputable section
open Real MeasureTheory Filter Finset
open scoped RealInnerProductSpace
namespace TwoPoint.Uniform
open Plane
variable {B D c a b h U δ C ε R N x y α : ℝ} {m : Sample B} {W : m.Ω}
  {θ : ℝ × ℝ} {i : Fin m.n}
variable {d l K t r M : ℝ}
open scoped ENNReal

def char1 {X : Type*} [MeasurableSpace X] (μ : Measure X) (Q : X → ℝ) (t : ℝ) :=
  ‖∫ x, wave (2*π*(t*Q x)) ∂μ‖

open Fresnel
namespace Selection
variable (S : Selection m W N x x)

def soloMajor (X : Col m.n) := gramFactor 0 *
  Line.density m W S.H S.stretch (S.reduced x) (S.reduced x) X

theorem solo_cont : Continuous S.soloMajor := by
  unfold soloMajor Line.density Line.gram bell coord
  have h (j : Fin m.n) := pick_cont (m.basis W j)
  fun_prop

theorem solo_nonneg (X : Col m.n) : 0 ≤ S.soloMajor X :=
  mul_nonneg (gramFactor_pos _).le (Line.density_nonneg _ _ _ _ _ _ _)

theorem solo_lower {X : Col m.n} (hl : 0 < l)
    (h₁ : l ≤ ‖inverseAt m W N x (column X)‖^2)
    (h₂ : ‖inverseAt m W N x (column X)‖^2 ≤ d) :
    l^8*exp (-(2*d)) ≤ S.soloMajor X := by
  have h : 1 ≤ gramFactor 0 := by norm_num [gramFactor]
  apply le_trans _ (le_mul_of_one_le_left (Line.density_nonneg _ _ _ _ _ _ _) h)
  rw [Line.density,Line.gram_sq,← pow_mul,Line.massSq]
  simp_rw [S.coord_eq,(m.basis W).sum_sq_inner_right]
  exact mul_le_mul (pow_le_pow_left₀ hl.le h₁ 8)
    (S.range_bell h₂ h₂) (exp_pos _).le (by positivity)

def soloLaw := (m.law.cols m.n).withDensity (fun X => ENNReal.ofReal (S.soloMajor X))

theorem solo_finite (hi : Integrable (S.solo t) (m.law.cols m.n)) :
    IsFiniteMeasure S.soloLaw := by
  have he : Integrable S.soloMajor (m.law.cols m.n) := by
    apply (hi.norm.const_mul (gramFactor 0)).congr
    refine Eventually.of_forall fun X => ?_
    change gramFactor 0 * ‖S.solo t X‖ = S.soloMajor X
    rw [solo,Line.blend,norm_mul,Complex.norm_real,Real.norm_of_nonneg (Line.density_nonneg _ _ _ _ _ _ _),
      (carrier_unit _).2,mul_one]
    rfl
  constructor
  rw [soloLaw,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  exact he.lintegral_lt_top

theorem solo_char (t : ℝ) :
    char1 S.soloLaw (Q m W N x) t = gramFactor 0 * ‖∫ X, S.solo t X ∂m.law.cols m.n‖ := by
  have he (X : Col m.n) := phase_eq (m := m) (W := W) (N := N) (x := x) (y := x) X (t,0)
  simp only [zero_mul,add_zero] at he
  rw [char1,soloLaw,integral_withDensity_eq_integral_toReal_smul
    S.solo_cont.measurable.ennreal_ofReal (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (S.solo_nonneg _),Complex.real_smul,soloMajor,
    Complex.ofReal_mul,mul_assoc (gramFactor 0:ℂ),← he]
  rw [integral_const_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg (gramFactor_pos _).le]
  rfl
end Selection
end TwoPoint.Uniform
