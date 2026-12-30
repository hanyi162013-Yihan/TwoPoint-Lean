import TwoPoint.ShiftDamping
noncomputable section
open MeasureTheory Real Filter Finset
open scoped RealInnerProductSpace
namespace TwoPoint.Uniform
variable {n : ℕ} {B c R : ℝ} (ν : EntryLaw B) (T : Operator n) (v : Vec n)

theorem shift_estimate {u : Vec n} (hu : ‖u‖ ≤ R) (hc : 0 < c)
    (hs : ∀ x w, ⟪x,T w⟫ = ⟪T x,w⟫) (ho : T v = 0)
    (E : Set (Col n × Col n)) (h : ∀ z ∉ E,
      c*min (‖direction T v z‖^2) n ≤ latticeCost (active B z) (weight z) (direction T v z)) :
    jointChar ν T (v+u) ≤ √(penalty B R)*
      (exp (-(c/2/2)*‖v‖^2)*√(sumDamping ν T (c/2)) +
        √(err (c/2) n + (ν.twins n).real E)) := by
  have hp := penalty_one B R
  have hD : 0 ≤ sumDamping ν T (c/2) := integral_nonneg fun _ => (exp_pos _).le
  have hE := measureReal_nonneg (μ := ν.twins n) (s := E)
  have hr := err_pos (c/2) n
  apply le_of_sq_le_sq _ (by positivity)
  apply (shift_squared ν T v hu hc hs ho E h).trans
  rw [mul_pow,sq_sqrt (zero_le_one.trans hp),add_sq,mul_pow,sq_sqrt hD,
    sq_sqrt (by positivity),← exp_nat_mul,
    show (↑(2 : ℕ):ℝ)*(-(c/2/2)*‖v‖^2) = -(c/2)*‖v‖^2 by push_cast; ring]
  have hj : 0 ≤ 2*(exp (-(c/2/2)*‖v‖^2)*√(sumDamping ν T (c/2)))*
      √(err (c/2) n + (ν.twins n).real E) := by positivity
  linarith [mul_le_mul_of_nonneg_right hp hE,mul_nonneg (zero_le_one.trans hp) hj]

end TwoPoint.Uniform
