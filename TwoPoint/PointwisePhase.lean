import TwoPoint.PhaseKernel

/-! The 3/8-power estimate for the weighted characteristic function,
with a dimension-independent exponential remainder. -/
noncomputable section
open MeasureTheory Real Filter
open scoped RealInnerProductSpace
namespace TwoPoint
variable {B q K C c : ℝ} {p : Tolerances}

def phaseRate (B c : ℝ) (p : Tolerances) := min (flatRate p (smallConst B)) c*(3/8)
def phaseCost (B C : ℝ) := tiltBound B*(1+C^(3/8:ℝ))

theorem phaseRate_pos (B : ℝ) (hc : 0 < c) (p : Tolerances) : 0 < phaseRate B c p := by
  have := flatRate_pos p (smallConst_bounds B).1
  unfold phaseRate
  positivity

theorem phaseCost_pos (B : ℝ) (hC : 0 ≤ C) : 0 < phaseCost B C := by
  have := tiltBound_pos B
  unfold phaseCost
  positivity

theorem phase_error (p : Tolerances) {m t : ℝ} (hm : 0 ≤ m) (ht : 0 ≤ t) (hC : 0 ≤ C) :
    tiltBound B * (t + err (flatRate p (smallConst B)) m+C*err c m)^(3/8:ℝ) ≤
      tiltBound B*t^(3/8:ℝ)+phaseCost B C*err (phaseRate B c p) m := by
  let d := min (flatRate p (smallConst B)) c
  have h₁ := err_mono (min_le_left (flatRate p (smallConst B)) c) hm
  have h₂ := err_mono (min_le_right (flatRate p (smallConst B)) c) hm
  have h₃ : 0 < err d m := err_pos _ _
  unfold phaseCost phaseRate
  rw [mul_assoc (tiltBound B),← mul_add]
  apply mul_le_mul_of_nonneg_left _ (tiltBound_pos B).le
  have h₄ := err_pos (flatRate p (smallConst B)) m
  have h₅ := err_pos c m
  apply (Real.rpow_le_rpow (by positivity)
    (add_le_add (add_le_add le_rfl h₁) (mul_le_mul_of_nonneg_left h₂ hC))
    (by norm_num : (0:ℝ) ≤ 3/8)).trans
  change (t+err d m+C*err d m)^(3/8:ℝ) ≤ t^(3/8:ℝ)+(1+C^(3/8:ℝ))*err (d*(3/8)) m
  apply (rpow_add_le_add_rpow (by positivity) (by positivity) (by norm_num) (by norm_num)).trans
  apply (add_le_add (rpow_add_le_add_rpow ht h₃.le (by norm_num : (0:ℝ) ≤ 3/8)
    (by norm_num)) le_rfl).trans
  rw [Real.mul_rpow hC h₃.le,err_power]
  exact le_of_eq (by ring)

namespace Sample
variable (s : Sample B) (ω : s.Ω)
theorem phase_estimate (hg : s.goodMinor p K q C c ω)
    (hq : 0 < q) (hq' : q ≤ 1) (hμ : q ≤ p.μ) (hC : 0 ≤ C)
    {R : Operator s.n} (hr : s.admissiblePhase ω p K q R)
    (hs : ∀ x y, ⟪x,R y⟫ = ⟪R x,y⟫) {v : Vec s.n} (hv : ‖v‖ ≤ 1) :
    quadraticChar s.law R v ≤
      tiltBound B*(kernelF s.law q (columnRate B p) R)^(3/8:ℝ) +
      phaseCost B C * err (phaseRate B c p) s.N := by
  let := mask_probability hq.le hq'
  apply (averaged_phase (q := q) s.law R hs hv).trans
  apply le_trans _ (phase_error p s.positive.le (kernel_nonneg _ _ _ _) hC)
  apply mul_le_mul_of_nonneg_left _ (tiltBound_pos _).le
  exact Real.rpow_le_rpow (integral_nonneg fun z => (innerChar_bound _ _ _ _).1)
    (s.modulus_bound ω hg hq hq' hμ hr) (by norm_num)
end Sample
end TwoPoint
