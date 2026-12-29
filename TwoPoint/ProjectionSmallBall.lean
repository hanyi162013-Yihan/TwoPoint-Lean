import TwoPoint.JointProjection
import TwoPoint.Rectangular

/-! The probability consequence of (11.4), and row tensorization for
any fixed deterministic family of tests. -/
noncomputable section
open MeasureTheory ProbabilityTheory Real Finset
open scoped RealInnerProductSpace
namespace TwoPoint
variable {B t M : ℝ} {n p k l : ℕ}

theorem joint_projection_small_ball (ν : EntryLaw B) (U : Fin n → Vec k) (hU : TestRows U)
    (Y : Fin n → Vec p) (x : Vec p) (ht : 0 < t) (hM : TorusBudget B Y t M) :
    (ν.lazyRows n).real {X | (∀ i, |(synthesis Y X - x) i| ≤ t) ∧
      ‖synthesis U X‖ ≤ √(jointRate B*k/2)} ≤
      exp p * exp (-(jointRate B)*k/2)*M := by
  let E := {X | (‖synthesis Y X-x‖/t)^2 ≤ p ∧ ‖synthesis U X‖^2 ≤ jointRate B*k/2}
  have hs : MeasurableSet E :=
    (measurableSet_le ((((synthesis_continuous Y).sub continuous_const).norm.div_const t).pow
      2).measurable measurable_const).inter
    (measurableSet_le (((synthesis_continuous U).norm).pow 2).measurable measurable_const)
  apply le_trans _ (joint_laplace hs (jointLaplace_integrable Y U x t)
    (fun _ => (exp_pos _).le) _ (theorem112 ν U hU Y x hM))
  · apply measureReal_mono _ (measure_ne_top _ _)
    rintro X ⟨hx,hu⟩
    constructor
    · rw [div_pow,div_le_iff₀ (by positivity),← coord_energy]
      have hh := sum_le_sum (s := univ) fun i _ => pow_le_pow_left₀ (abs_nonneg _) (hx i) 2
      simpa only [sq_abs,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using hh
    · have hc := jointRate_pos B
      exact (pow_le_pow_left₀ (norm_nonneg _) hu 2).trans_eq (sq_sqrt (by positivity))
  · rintro X ⟨hx,hu⟩
    exact exp_le_exp.mpr (by linarith)

abbrev LazyMatrix (ν : EntryLaw B) (l n : ℕ) := Measure.pi (fun _ : Fin l => ν.lazyRows n)

def rowLoss (Y : Fin n → Vec p) (Q : Fin l → Vec p) (t : ℝ) (X : Fin l → Col n) :=
  ∑ i, (‖synthesis Y (X i)-Q i‖/t)^2

def testLoss (U : Fin n → Vec k) (X : Fin l → Col n) :=
  ∑ i, ‖synthesis U (X i)‖^2

theorem tested_matrix (ν : EntryLaw B) (Y : Fin n → Vec p) (Q : Fin l → Vec p)
    (hM : TorusBudget B Y t M) (hm : 0 ≤ M)
    (N : Finset (Fin n → Vec k)) (ht : ∀ U ∈ N, TestRows U)
    (hN : (N.card:ℝ) ≤ exp (jointRate B*l*k/4)) (S : Set (Fin l → Col n))
    (hS : ∀ X ∈ S, ∃ U ∈ N, testLoss U X ≤ jointRate B*l*k/4) :
    (∫ X, S.indicator (fun X => exp (-rowLoss Y Q t X)) X ∂LazyMatrix ν l n) ≤
      exp (-(jointRate B)*l*k/2)*M^l := by
  apply rectangular (ν.lazyRows n) hm N hN S (fun i X => ‖synthesis Y X-Q i‖/t)
    (fun U _ X => ‖synthesis U X‖) _ hS
  · exact fun U hU i => theorem112 ν U (ht U hU) Y (Q i) hM
  · exact fun U _ => Integrable.fintype_prod
      (f := fun i => jointLaplace Y U (Q i) t) (fun i => jointLaplace_integrable _ _ _ _)
end TwoPoint
