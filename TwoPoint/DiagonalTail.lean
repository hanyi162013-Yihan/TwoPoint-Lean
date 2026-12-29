import TwoPoint.SchurFormula

/-! A single diagonal entry at a fixed normalized threshold. -/
noncomputable section
open MeasureTheory Real Finset
namespace TwoPoint
variable {B a v : ℝ}
def diagRate (B a : ℝ) := 10*(a/threshold B)^2

theorem diagRate_pos (B : ℝ) (ha : 0 < a) : 0 < diagRate B a := by
  unfold diagRate threshold
  positivity

theorem Sample.diagonal_tail (s : Sample B) (j : Fin s.n) (ha : 0 < a)
    (hv : v ≤ 2*s.N) :
    s.μ.real {ω | a ≤ |ω (j,j)/√s.N|} ≤ 2*err (diagRate B a) v := by
  let f := fun p : Fin s.n × Fin s.n => if p = (j,j) then (1:ℝ) else 0
  have hf : ∑ p, f p ^ 2 ≤ 4 := by simp [f,ite_pow]
  have hn := s.positive
  have ht : 0 < threshold B := by unfold threshold; positivity
  let r := a/threshold B
  have hr : 0 < r := div_pos ha ht
  have he : threshold B * √(r^2*s.N) = a*√s.N := by
    rw [sqrt_mul (sq_nonneg _),sqrt_sq hr.le,← mul_assoc,mul_div_cancel₀ _ ht.ne']
  apply le_trans _ ((linear_abs s.law f hf (by positivity : 0 ≤ r^2*s.N)).trans ?_)
  · apply measureReal_mono _ (measure_ne_top _ _)
    intro ω hω
    change a ≤ |ω (j,j)/√s.N| at hω
    rw [abs_div,abs_of_pos (sqrt_pos.mpr hn),le_div_iff₀ (sqrt_pos.mpr hn)] at hω
    simpa only [Set.mem_ofPred_eq,he,f,ite_mul,one_mul,zero_mul,sum_ite_eq',mem_univ,ite_true] using hω
  · apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply exp_le_exp.mpr
    change -20 * (r^2*s.N) ≤ -(10*r^2) * v
    linarith [mul_le_mul_of_nonneg_left hv (sq_nonneg r)]
end TwoPoint
