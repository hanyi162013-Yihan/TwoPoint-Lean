import TwoPoint.ColumnBessel
/-! The many-coefficient range of §5. First condition on the second
column, then lower the spectrum to the unit ball. -/
noncomputable section
open MeasureTheory Real Filter Finset
open scoped RealInnerProductSpace
namespace TwoPoint.Uniform
variable {B c D U : ℝ} {n : ℕ}

theorem sum_damped (ν : EntryLaw B) (hc : 0 < c)
    (e : OrthonormalBasis (Fin n) ℝ (Vec n)) (f : Fin n → ℝ) (h : ∀ j, |f j| ≤ 1) :
    sumDamping ν (multiplier e f) c ≤ exp (-dampRate B c*(∑ j, (f j)^2)) := by
  have hi := damping_integrable (ν := ν.twins n)
    ((multiplier e f).continuous_of_finiteDimensional.comp sum_continuous) hc.le
  simp only [Function.comp_apply] at hi
  rw [sumDamping,EntryLaw.twins,integral_prod_symm _ hi]
  apply le_trans (integral_mono hi.integral_prod_right (integrable_const
    (exp (-dampRate B c*(∑ j, (f j)^2)))) ?_)
  · simp
  intro X
  simp only [diffSum,map_add]
  exact column_damping e f ν hc h _

theorem sum_scaled (ν : EntryLaw B) (hc : 0 < c)
    (e : OrthonormalBasis (Fin n) ℝ (Vec n)) (f : Fin n → ℝ)
    (hD : 1 ≤ D) (h : ∀ j, |f j| ≤ D) :
    sumDamping ν (multiplier e f) c ≤ exp (-dampRate B c*((∑ j, (f j)^2)/D^2)) := by
  have hd := zero_lt_one.trans_le hD
  let g := fun j => f j/D
  have hg : ∀ j, |g j| ≤ 1 := fun j => by
    unfold g
    rw [abs_div,abs_of_pos hd]
    exact (div_le_one hd).mpr (h j)
  have hh := sum_damped ν hc e g hg
  have he : ∑ j, (g j)^2 = (∑ j, (f j)^2)/D^2 := by simp only [g,div_pow,sum_div]
  rw [he] at hh
  apply le_trans _ hh
  have hi (u : Fin n → ℝ) := damping_integrable (ν := ν.twins n)
    ((multiplier e u).continuous_of_finiteDimensional.comp sum_continuous) hc.le
  apply integral_mono (hi _) (hi _)
  intro z
  simp only [Function.comp_apply,multiplier_norm]
  apply exp_le_exp.mpr
  apply mul_le_mul_of_nonpos_left _ (neg_nonpos.mpr hc.le)
  apply sum_le_sum
  intro j _
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  rw [show (g j)^2 = (f j)^2/D^2 by rw [← div_pow]]
  exact div_le_self (sq_nonneg _) (one_le_pow₀ hD)

theorem many_damped (ν : EntryLaw B) (hc : 0 < c)
    (e : OrthonormalBasis (Fin n) ℝ (Vec n)) (f : Fin n → ℝ)
    (hu : 1 ≤ U) (h : ∀ j, |f j| ≤ U^2) (hs : U^6 ≤ ∑ j, (f j)^2) :
    sumDamping ν (multiplier e f) c ≤ exp (-dampRate B c*U^2) := by
  have hp := zero_lt_one.trans_le hu
  apply (sum_scaled ν hc e f (one_le_pow₀ hu) h).trans
  apply exp_le_exp.mpr
  apply mul_le_mul_of_nonpos_left _ (neg_nonpos.mpr (dampRate_pos B hc).le)
  rw [le_div_iff₀ (by positivity)]
  exact le_trans (le_of_eq (by ring)) hs

theorem damping_one (ν : EntryLaw B) (T : Operator n) (hc : 0 < c) :
    sumDamping ν T c ≤ 1 := by
  apply (integral_mono (damping_integrable (ν := ν.twins n)
    (T.continuous_of_finiteDimensional.comp sum_continuous) hc.le)
    (integrable_const (1:ℝ)) ?_).trans
  · simp
  intro z
  exact exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) (sq_nonneg _))
end TwoPoint.Uniform
