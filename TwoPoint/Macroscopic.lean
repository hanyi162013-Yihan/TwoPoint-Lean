import TwoPoint.Trace
import TwoPoint.Counts
import TwoPoint.Errors

/-! §5.2 with no local-law or regularity assumptions. -/
noncomputable section
open MeasureTheory Real Finset
namespace TwoPoint
variable {B : ℝ}

/-- The bound on the whole spectrum supplies the outer endpoints
of both macroscopic intervals. -/
def Sample.Macro (s : Sample B) (A : ℝ) (ω : s.Ω) :=
  (∀ i, |s.scaledEig ω i| ≤ A) ∧
  s.N/(16*A^2) ≤ (univ.filter fun i => 1/(16*A) ≤ s.scaledEig ω i).card ∧
  s.N/(16*A^2) ≤ (univ.filter fun i => s.scaledEig ω i ≤ -(1/(16*A))).card

def macroRate (B : ℝ) := min 4 (min (20/(4*(2*threshold B)*threshold B)^2) (squareRate B/4))

theorem macroRate_pos (B : ℝ) : 0 < macroRate B := by
  have := squareRate_pos B
  unfold macroRate threshold
  positivity

theorem macro_tail (s : Sample B) :
    s.μ.real {ω | ¬ s.Macro (2*threshold B) ω} ≤ 5*err (macroRate B) s.N := by
  let A := 2*threshold B
  let c := macroRate B
  let E := {ω | A*√s.N < ‖s.op ω‖}
  let T := {ω | s.N/(4*A) < |∑ i, s.scaledEig ω i|}
  let V := {ω | ∑ i, (s.scaledEig ω i)^2 < s.N/2}
  have hA : 0 < A := by unfold A threshold; positivity
  have hs := s.positive
  have hsub : {ω | ¬ s.Macro A ω} ⊆ E ∪ (T ∪ V) := by
    intro ω hw
    by_contra h
    have he : ‖s.op ω‖ ≤ A*√s.N := le_of_not_gt fun h' => h (Or.inl h')
    have ht : |∑ i, s.scaledEig ω i| ≤ s.N/(4*A) :=
      le_of_not_gt fun h' => h (Or.inr (Or.inl h'))
    have hv : s.N/2 ≤ ∑ i, (s.scaledEig ω i)^2 :=
      le_of_not_gt fun h' => h (Or.inr (Or.inr h'))
    have hmax : ∀ i, |s.scaledEig ω i| ≤ A := by
      intro i
      rw [Sample.scaledEig,abs_div,abs_of_nonneg (sqrt_nonneg _),
        div_le_iff₀ (Real.sqrt_pos.mpr hs)]
      exact (eigenvalue_le_norm s ω i).trans he
    exact hw ⟨hmax,macroscopic_counts _ hA hmax ht hv⟩
  have hsq : err c (s.N^2) ≤ err c s.N := by
    have hc : 0 < c := macroRate_pos B
    exact exp_le_exp.mpr (mul_le_mul_of_nonpos_left (by nlinarith [s.one]) (by linarith))
  have he : s.μ.real E ≤ 2*err c s.N := (op_tail s).trans
    (mul_le_mul_of_nonneg_left (err_mono (min_le_left _ _) hs.le) (by norm_num))
  have ht : s.μ.real T ≤ 2*err c s.N := (s.trace_tail hA).trans
    (mul_le_mul_of_nonneg_left ((err_mono ((min_le_right _ _).trans
      (min_le_left _ _)) (sq_nonneg _)).trans hsq) (by norm_num))
  have hv : s.μ.real V ≤ err c s.N := s.energy_tail.trans
    ((err_mono ((min_le_right _ _).trans (min_le_right _ _)) (sq_nonneg _)).trans hsq)
  apply (measureReal_mono hsub (measure_ne_top _ _)).trans
  apply (measureReal_union_le E (T ∪ V)).trans
  change _ ≤ 5*err c s.N
  linarith [measureReal_union_le (μ := s.μ) T V]
end TwoPoint
