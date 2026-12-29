import TwoPoint.WidthAverage

/-! Insert the kernel integral bound in (3.7). The error is multiplied
by the frequency-box volume only before the widths are cancelled. -/
noncomputable section
open MeasureTheory Real Set
namespace TwoPoint
variable {B q c C K L E b δ ε H J A D : ℝ} {n : ℕ} {p : Tolerances}

def KernelOne (ν : EntryLaw B) (p : Tolerances) (q : ℝ) (R : Operator n) (L E : ℝ) :=
  ∀ u : ℝ, 0 < u → u * (∫ θ in phaseBand u,
    (kernelF ν q (columnRate B p) (θ • R))^(3/8:ℝ)) ≤ u*L+E

def KernelTwo (ν : EntryLaw B) (p : Tolerances) (q : ℝ) (R T : Operator n) (L E : ℝ) :=
  ∀ u t : ℝ, 0 < u → 0 < t → u*t * (∫ θ in phaseBand u ×ˢ phaseBand t,
    (kernelF ν q (columnRate B p) (θ.1 • R+θ.2 • T))^(3/8:ℝ)) ≤ u*t*L+E

def fixedCost (B : ℝ) (p : Tolerances) (C c m Z E : ℝ) :=
  512*tiltBound B*(Z+E)+4*phaseCost B C*err (phaseRate B c p) m

theorem fixedCost_nonneg {m Z : ℝ} (hC : 0 ≤ C) (hZ : 0 ≤ Z) (hE : 0 ≤ E) :
    0 ≤ fixedCost B p C c m Z E := by
  have := tiltBound_pos B
  have := phaseCost_pos B hC
  have := err_pos (phaseRate B c p) m
  unfold fixedCost
  positivity

theorem pay_width {m V Z X a : ℝ} (hC : 0 ≤ C) (hL : 0 ≤ L) (hE : 0 ≤ E) (hZ : 0 ≤ Z)
    (j : ℕ) (hv : V ≤ 2*(1+(j:ℝ)^2)*Z)
    (ha : 0 ≤ a) (ha' : a ≤ 256) (hx : V*X ≤ V*L+E) :
    a*tiltBound B*V*X + 4*phaseCost B C*err (phaseRate B c p) m ≤
      (1+(j:ℝ)^2)*fixedCost B p C c m (Z*L) E := by
  have ht := tiltBound_pos B
  have hh := phaseCost_pos B hC
  have he := err_pos (phaseRate B c p) m
  let u := 1+(j:ℝ)^2
  have hu : 1 ≤ u := le_add_of_nonneg_right (sq_nonneg _)
  have h₁ : V*X ≤ 2*u*(Z*L+E) := by
    apply hx.trans
    linarith [mul_le_mul_of_nonneg_right hv hL,
      mul_le_mul_of_nonneg_right (show 1 ≤ 2*u by linarith) hE]
  have h₂ : a*tiltBound B*V*X ≤ u*(512*tiltBound B*(Z*L+E)) := by
    rw [mul_assoc (a*tiltBound B) V X]
    apply (mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ a*tiltBound B)).trans
    apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha' ht.le)
      (by unfold u; positivity : 0 ≤ 2*u*(Z*L+E))).trans
    exact le_of_eq (by ring)
  unfold fixedCost
  rw [mul_add u]
  exact add_le_add h₂ (le_mul_of_one_le_left (by positivity) hu)

theorem binWidth_pos (hb : 0 < b) (hδ : 0 < δ) (hH : 0 < H) (j : ℕ) :
    0 < binWidth b δ H j := (mul_pos hδ hH).trans_le (binWidth_lo hb hδ.le hH.le j)

theorem binWidth_cut {m : ℝ} (hb : 0 < b) (hδ : 0 < δ)
    (hA : A ≤ H) (hH : 0 ≤ H) (hcut : err (p.b/2) m ≤ δ) (j : ℕ) :
    A*err (p.b/2) m ≤ binWidth b δ H j := by
  apply le_trans _ (binWidth_lo hb hδ.le hH j)
  rw [mul_comm δ]
  exact mul_le_mul hA hcut (err_pos _ _).le hH

theorem binWidth_eq (b δ H : ℝ) (j : ℕ) :
    binWidth b δ H j = ((j:ℝ)+1)*(widthFactor b*δ*H) := by unfold binWidth; ring

theorem binWidth_one_le (hb : 0 < b) (hδ : 0 ≤ δ) (hH : 0 ≤ H) (j : ℕ) :
    binWidth b δ H j ≤ 2*(1+(j:ℝ)^2)*(widthFactor b*δ*H) := by
  have hf := zero_lt_one.trans_le (widthFactor_one hb)
  rw [binWidth_eq]
  exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg ((j:ℝ)-1)]) (by positivity)

theorem binWidth_two_le (hb : 0 < b) (hδ : 0 ≤ δ) (hε : 0 ≤ ε)
    (hH : 0 ≤ H) (hJ : 0 ≤ J) (j : ℕ) :
    binWidth b δ H j*binWidth b ε J j ≤
      2*(1+(j:ℝ)^2)*((widthFactor b*δ*H)*(widthFactor b*ε*J)) := by
  have hf := zero_lt_one.trans_le (widthFactor_one hb)
  rw [binWidth_eq,binWidth_eq,mul_mul_mul_comm]
  exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg ((j:ℝ)-1)]) (by positivity)
end TwoPoint
