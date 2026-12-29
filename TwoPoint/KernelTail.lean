import TwoPoint.KernelAxis
import TwoPoint.MacroDirections
import TwoPoint.CommonDeletion

/-! Combining (5.7) and (5.8) with a common exponential rate.
The many-direction cutoff U is supplied separately for each window. -/
noncomputable section
open Real MeasureTheory
namespace TwoPoint
variable {B q c d m U F T A K a b : ℝ} {p : Tolerances}

def TailAt (c m U T F : ℝ) := U ≤ T → F ≤ err c (min m (√(T/U)))

def boxCost (B q : ℝ) (p : Tolerances) := axisCost B q (columnRate B p) p + exp 1
def boxRate (B q : ℝ) (p : Tolerances) (c : ℝ) :=
  min 1 (min (c*(1/8)) (axisRate B q p*(1/8)))

theorem boxCost_one (B q : ℝ) (p : Tolerances) : 1 ≤ boxCost B q p :=
  (axisCost_one _ _ _ _).trans (le_add_of_nonneg_right (exp_pos _).le)

theorem boxRate_pos (B : ℝ) (hq : 0 < q) (p : Tolerances) (hc : 0 < c) :
    0 < boxRate B q p c := by
  have := axisRate_pos B hq p
  unfold boxRate
  positivity

theorem tail_eighth (h : TailAt c m U T F) (hF : 0 ≤ F) (hF' : F ≤ 1)
    (hm : 0 ≤ m) (hU : 1 ≤ U) (B q : ℝ) (p : Tolerances) :
    F^(1/8:ℝ) ≤ boxCost B q p*err (boxRate B q p c) (min m (√(T/U))) := by
  have hA := boxCost_one B q p
  have he := err_pos (boxRate B q p c) (min m (√(T/U)))
  rcases le_or_gt U T with hT | hT
  · apply (rpow_le_rpow hF (h hT) (by norm_num : (0:ℝ) ≤ 1/8)).trans
    rw [err_power]
    exact (err_mono ((min_le_right _ _).trans (min_le_left _ _))
      (le_min hm (sqrt_nonneg _))).trans (le_mul_of_one_le_left he.le hA)
  · have hu : 0 < U := by linarith
    have hl : min m (√(T/U)) ≤ 1 := (min_le_right _ _).trans
      (sqrt_le_one.mpr ((div_le_one hu).mpr hT.le))
    have hr : boxRate B q p c ≤ 1 := min_le_left _ _
    have h₁ : 1 ≤ exp 1*err (boxRate B q p c) (min m (√(T/U))) := by
      rw [err,← exp_add,one_le_exp_iff]
      linarith [mul_le_mul_of_nonneg_right hr (le_min hm (sqrt_nonneg (T/U)))]
    apply (Real.rpow_le_one hF hF' (by norm_num : (0:ℝ) ≤ 1/8)).trans
    exact h₁.trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left (zero_le_one.trans (axisCost_one _ _ _ _))) he.le)

theorem constant_tail (h : F ≤ err c m) (hc : 0 < c) (U T : ℝ) : TailAt c m U T F :=
  fun _ => h.trans (exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left (min_le_left _ _) (neg_nonpos.mpr hc.le)))

def macroRateOne (B q : ℝ) (p : Tolerances) (A K : ℝ) :=
  kernelRate B q (columnRate B p) (1/(K+A))
def macroRateTwo (B q : ℝ) (p : Tolerances) (A K : ℝ) :=
  kernelRate B q (columnRate B p) (macroLevel A K)/(16*A^2)

namespace Sample
variable (s : Sample B) {ω : s.Ω}

theorem regular_axis (hr : RegularEigenvectors p (s.normalized ω))
    (hq : 0 < q) (hq' : q ≤ 1) {R : Operator s.n} {f : Fin s.n → ℝ}
    (h : EigenAction (s.basis ω) R f) (i : Fin s.n) (c : ℝ) :
    (kernelF s.law q (columnRate B p) R)^(1/8:ℝ) ≤
      boxCost B q p*(factor (f i)+err (boxRate B q p c) s.N) := by
  have hr' := hr _ _ ((s.basis ω).norm_eq_one i) ((s.basis ω).norm_eq_one i)
    _ _ (s.basis_eigen ω i) (s.basis_eigen ω i)
  have ha := kernel_axis s.law hq hq' (columnRate_pos B p) h i hr'
    (Submodule.subset_span (by simp))
  apply (eighth_axis (kernel_nonneg _ _ _ _) (axisCost_one _ _ _ _) ha).trans
  exact mul_le_mul (le_add_of_nonneg_right (exp_pos _).le)
    (add_le_add le_rfl (err_mono ((min_le_right _ _).trans (min_le_right _ _)) s.positive.le))
    (add_nonneg (factor_nonneg _) (err_pos _ _).le) (zero_le_one.trans (boxCost_one _ _ _))

theorem macro_tail_one (h : s.Macro A ω) (hA : 0 < A) (hK : 0 < K)
    (ha : |a| ≤ K*s.N) (h₁ : s.offSpectrum ω a)
    (hq : 0 < q) (hq' : q ≤ 1) (p : Tolerances) (x : ℝ) :
    TailAt (macroRateOne B q p A K) s.N (s.N^2) |x|
      (kernelF s.law q (columnRate B p) (x • s.resolvent ω a)) := by
  intro hx
  have hd := columnRate_pos B p
  have ht : 0 < 1/(K+A) := by positivity
  have hk := kernel_decay s.law hq hq' hd (s.single_action ω a x) Finset.univ ht
    (fun i _ => s.macro_one h hA hK ha h₁ hx i)
  rw [Finset.card_univ,Fintype.card_fin] at hk
  exact constant_tail hk (kernelRate_pos B hq hd ht) _ _ hx

theorem macro_tail_two (h : s.Macro A ω) (hA : 0 < A) (hK : 0 < K)
    (ha : |a| ≤ K*s.N) (hb : |b| ≤ K*s.N)
    (h₁ : s.offSpectrum ω a) (h₂ : s.offSpectrum ω b) (hab : a ≠ b)
    (hq : 0 < q) (hq' : q ≤ 1) (p : Tolerances) (x y : ℝ) :
    TailAt (macroRateTwo B q p A K) s.N (s.N^2/sep a b) (max |x| |y|)
      (kernelF s.law q (columnRate B p) (x • s.resolvent ω a+y • s.resolvent ω b)) := by
  intro hx
  obtain ⟨J,hJ,hj⟩ := s.macro_two h hA hK ha hb h₁ h₂ hab hx
  have hd := columnRate_pos B p
  have ht : 0 < macroLevel A K := by unfold macroLevel; positivity
  have hc := kernelRate_pos B hq hd ht
  have hk := kernel_decay s.law hq hq' hd (s.double_action ω a b x y) J ht hj
  have hc' : 0 < macroRateTwo B q p A K := by unfold macroRateTwo; positivity
  refine constant_tail (hk.trans ?_) hc' _ _ hx
  apply exp_le_exp.mpr
  apply (mul_le_mul_of_nonpos_left hJ (neg_nonpos.mpr hc.le)).trans
  unfold macroRateTwo
  exact le_of_eq (by ring)
end Sample
end TwoPoint
