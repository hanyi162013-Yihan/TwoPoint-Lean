import TwoPoint.FrameMove
import TwoPoint.RetainHalf

/-! The good half of every cube, equation (12.8). The same constant
works for every frame and every concentration threshold. -/
noncomputable section
open Real MeasureTheory Filter
namespace TwoPoint
variable {B N K m M C s α t : ℝ} {d l r : ℕ}

set_option maxHeartbeats 500000 in
theorem RectangleControl.retain (H : RectangleControl B C s α)
    (ν : EntryLaw B) (Z : RawFrame d l r) (hN : 0 < N) (ht : 0 < t)
    (he : (d:ℝ)+l = N) (hr : r ≤ 2) (hM : 0 < M)
    (hsmall : err 1 ((l:ℝ)*d) ≤ M/8) (hw : M ≤ rawWeight ν N (2*t) Z) :
    1/2 ≤ (cubeNoise d l r).real {U |
      err (2*C) N*M/8 ≤ rawWeight ν N (4*t) (Z+t • U)} := by
  let μ := LazyMatrix ν l d
  let f := frameIntegrand (scaleFrame N Z.1) Z.2 N (2*t)
  let g := fun z : (Fin l → Col d) × RawFrame d l r =>
    frameIntegrand (scaleFrame N (Z+t • z.2).1) (Z+t • z.2).2 N (4*t) z.1
  let E := {P : Fin l → Col d | C*l*d < hsEnergy P}
  have hE : MeasurableSet E :=
    measurableSet_lt measurable_const (hsEnergy_continuous l d).measurable
  have hf : Measurable f := (frameIntegrand_continuous N (2*t)
    (continuous_const (y := scaleFrame N Z.1)) (continuous_const (y := Z.2)) continuous_id).measurable
  have hg : Measurable g := (frameIntegrand_continuous N (4*t)
    (show Continuous (fun z : (Fin l → Col d) × RawFrame d l r =>
      scaleFrame N (Z+t • z.2).1) by unfold scaleFrame; fun_prop)
    (show Continuous (fun z : (Fin l → Col d) × RawFrame d l r => (Z+t • z.2).2)
      by fun_prop) continuous_fst).measurable
  have h₁ : ∀ P, 0 ≤ f P ∧ f P ≤ 1 := frameIntegrand_range _ _ hN _
  have h₂ : ∀ p, 0 ≤ g p ∧ g p ≤ 1 := fun p => frameIntegrand_range _ _ hN _ _
  change M ≤ ∫ P, f P ∂μ at hw
  have hμ : μ.real E ≤ (∫ P, f P ∂μ)/8 := (H.cutoff ν l d).trans
    (hsmall.trans (by gcongr))
  have h : 1/2 ≤ (cubeNoise d l r).real {U |
      err (2*C) N*(∫ P, f P ∂μ)/8 ≤ ∫ P, g (P,U) ∂μ} := by
    apply retain_half hf hg h₁ h₂ (err_pos _ _) (hM.trans_le hw) hE hμ
    intro P hp
    have hP : hsEnergy P ≤ C*l*d := le_of_not_gt hp
    apply fixed_move P Z hr hN ht H.positive.1
    apply hP.trans
    have hc := H.positive.1
    rw [mul_assoc,sq]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (by linarith [Nat.cast_nonneg (α := ℝ) d])
      (by linarith [Nat.cast_nonneg (α := ℝ) l]) (by positivity) hN.le) hc.le
  apply h.trans
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro U hU
  exact le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hw
    (err_pos _ _).le) (by norm_num)) hU
end TwoPoint
