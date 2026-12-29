import TwoPoint.KernelTail
import TwoPoint.ColumnCost

/-! Lemma 5.2 after cancellation of the volume of the frequency domain. -/
noncomputable section
open MeasureTheory Real Set
namespace TwoPoint
variable {B q c a b u U : ℝ} {p : Tolerances}

def boxMain (B q : ℝ) (p : Tolerances) (c : ℝ) (k : ℕ) :=
  (boxCost B q p)^3 * (if k = 1 then 4/(1-1/8) else 32/3) *
    (∑' j, shellCost (boxRate B q p c) k j)
def boxLoss (B q : ℝ) (p : Tolerances) (k : ℕ) := 2^k*(4*(boxCost B q p)^3)

theorem boxMain_nonneg (B q : ℝ) (p : Tolerances) (c : ℝ) (k : ℕ) :
    0 ≤ boxMain B q p c k := by
  have ha := zero_lt_one.trans_le (boxCost_one B q p)
  unfold boxMain
  apply mul_nonneg (mul_nonneg (by positivity) (by split <;> norm_num))
  exact tsum_nonneg fun j => mul_nonneg (by positivity) (err_pos _ _).le

theorem boxLoss_pos (B q : ℝ) (p : Tolerances) (k : ℕ) : 0 < boxLoss B q p k := by
  have ha := zero_lt_one.trans_le (boxCost_one B q p)
  unfold boxLoss
  positivity

theorem phaseBand_volume (hu : 0 < u) : volume.real (phaseBand u) = 2/u := by
  rw [phaseBand,Real.volume_real_Icc,max_eq_left (by linarith [show 0 < 1/u by positivity])]
  ring

namespace Sample
variable (s : Sample B) {ω : s.Ω}

def TailOne (ω : s.Ω) (p : Tolerances) (q c a U : ℝ) :=
  ∀ x : ℝ, TailAt c s.N U |x| (kernelF s.law q (columnRate B p) (x • s.resolvent ω a))

def TailTwo (ω : s.Ω) (p : Tolerances) (q c a b U : ℝ) :=
  ∀ x y : ℝ, TailAt c s.N U (max |x| |y|)
    (kernelF s.law q (columnRate B p) (x • s.resolvent ω a+y • s.resolvent ω b))

theorem nearest_scale (ω : s.Ω) (a : ℝ) :
    max 1 |s.reciprocal ω a (s.nearest ω a)| = s.poleScale ω a := by
  rw [poleScale,poleDistance,reciprocal,abs_inv]

theorem boxes_one (hr : RegularEigenvectors p (s.normalized ω))
    (hq : 0 < q) (hq' : q ≤ 1) (hc : 0 < c) (hU : 1 ≤ U)
    (ha : s.offSpectrum ω a) (h : s.TailOne ω p q c a U) :
    KernelOne s.law p q (s.resolvent ω a)
      (boxMain B q p c 1*U*(s.poleScale ω a)^(-1/8:ℝ))
      (boxLoss B q p 1*err (boxRate B q p c) s.N) := by
  intro u hu
  let R := s.resolvent ω a
  let P := fun x : ℝ => x • R
  let F := fun x => kernelF s.law q (columnRate B p) (P x)
  let i := s.nearest ω a
  have hd := columnRate_pos B p
  have hm : Measurable (fun z : ℝ × Col s.n => P z.1 (column z.2)) :=
    measurable_fst.smul ((R.continuous_of_finiteDimensional.comp column_continuous).measurable.comp
      measurable_snd)
  have hf := kernel_integrable s.law hq.le hq' hd.le (R := P) hm (phaseBand_finite u)
  have hi : s.reciprocal ω a i ≠ 0 := inv_ne_zero (sub_ne_zero.mpr (ha i))
  have hbox := frequency_integral_one s.n hU (boxRate_pos B hq p hc) (boxCost_one B q p)
    hi 0 (D := phaseBand u) measurableSet_Icc (phaseBand_finite u) (F := F) hf (by
      intro x _
      have h₀ := kernel_nonneg s.law q (columnRate B p) (P x)
      have h₁ := kernel_upper s.law hq.le hq' hd.le (P x)
      refine ⟨h₀,h₁,?_,tail_eighth (h x) h₀ h₁ s.positive.le hU B q p⟩
      rw [add_zero,reciprocal,mul_comm _ x,← div_eq_mul_inv]
      exact s.regular_axis hr hq hq' (s.single_action ω a x) i c)
  unfold i at hbox
  rw [s.nearest_scale,phaseBand_volume hu] at hbox
  refine (mul_le_mul_of_nonneg_left hbox hu.le).trans (le_of_eq ?_)
  simp only [boxMain,boxLoss,ite_true,Sample.N]
  field_simp
  ring

theorem boxes_two (hr : RegularEigenvectors p (s.normalized ω))
    (hq : 0 < q) (hq' : q ≤ 1) (hc : 0 < c) (hU : 1 ≤ U)
    (ha : s.offSpectrum ω a) (hb : s.offSpectrum ω b) (h : s.TailTwo ω p q c a b U) :
    KernelTwo s.law p q (s.resolvent ω a) (s.resolvent ω b)
      (boxMain B q p c 2*U^2*(s.poleScale ω a*s.poleScale ω b)^(-1/8:ℝ))
      (boxLoss B q p 2*err (boxRate B q p c) s.N) := by
  intro u t hu ht
  let R := s.resolvent ω a
  let T := s.resolvent ω b
  let P := fun z : ℝ × ℝ => z.1 • R+z.2 • T
  let D := phaseBand u ×ˢ phaseBand t
  let F := fun z => kernelF s.law q (columnRate B p) (P z)
  let i := s.nearest ω a
  let j := s.nearest ω b
  have hd := columnRate_pos B p
  have hm : Measurable (fun z : (ℝ × ℝ) × Col s.n => P z.1 (column z.2)) := by
    have h₁ := (R.continuous_of_finiteDimensional.comp column_continuous).measurable
    have h₂ := (T.continuous_of_finiteDimensional.comp column_continuous).measurable
    exact ((measurable_fst.comp measurable_fst).smul (h₁.comp measurable_snd)).add
      ((measurable_snd.comp measurable_fst).smul (h₂.comp measurable_snd))
  have hD : volume D ≠ ⊤ := by
    rw [Measure.volume_eq_prod,Measure.prod_prod]
    exact ENNReal.mul_ne_top (phaseBand_finite _) (phaseBand_finite _)
  have hf := kernel_integrable s.law hq.le hq' hd.le (R := P) hm hD
  have hi : s.reciprocal ω a i ≠ 0 := inv_ne_zero (sub_ne_zero.mpr (ha i))
  have hj : s.reciprocal ω b j ≠ 0 := inv_ne_zero (sub_ne_zero.mpr (hb j))
  have hv : volume.real D = 2/u*(2/t) := by
    rw [Measure.volume_eq_prod,measureReal_prod_prod,phaseBand_volume hu,phaseBand_volume ht]
  have hbox := frequency_integral_two s.n hU (boxRate_pos B hq p hc) (boxCost_one B q p)
    hi hj (b := fun y => y/(s.eig ω i-b)) (d := fun x => x/(s.eig ω j-a))
    (by fun_prop) (by fun_prop) (D := D) (measurableSet_Icc.prod measurableSet_Icc)
    hD (F := F) hf (by
      intro z _
      have h₀ := kernel_nonneg s.law q (columnRate B p) (P z)
      have h₁ := kernel_upper s.law hq.le hq' hd.le (P z)
      refine ⟨h₀,?_,?_,tail_eighth (h z.1 z.2) h₀ h₁ s.positive.le hU B q p⟩
      · rw [reciprocal,mul_comm _ z.1,← div_eq_mul_inv]
        exact s.regular_axis hr hq hq' (s.double_action ω a b z.1 z.2) i c
      · rw [reciprocal,mul_comm _ z.2,← div_eq_mul_inv,add_comm (z.2 / _)]
        exact s.regular_axis hr hq hq' (s.double_action ω a b z.1 z.2) j c)
  unfold i j at hbox
  rw [s.nearest_scale,s.nearest_scale,hv] at hbox
  refine (mul_le_mul_of_nonneg_left hbox (mul_pos hu ht).le).trans (le_of_eq ?_)
  simp only [boxMain,boxLoss,show (2:ℕ) ≠ 1 by decide,ite_false,Sample.N]
  field_simp
  ring
end Sample
end TwoPoint
