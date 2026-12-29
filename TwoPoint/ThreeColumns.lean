import TwoPoint.UniformResidual

/-! Lemma 10.1. The variational definition of the least singular value
of the three-column matrix gives a uniform statement over the unit sphere. -/
noncomputable section
open MeasureTheory Real
namespace TwoPoint

def inverseCost (K d ρ : ℝ) :=
  let A := 1+K^2/ρ
  A + A/d*K + A/d + 1/ρ

theorem inverseCost_pos {K d ρ : ℝ} (hK : 0 < K) (hd : 0 < d) (hr : 0 < ρ) :
    0 < inverseCost K d ρ := by unfold inverseCost; dsimp; positivity

theorem three_columns {n : ℕ} {H : Vec n →ₗ[ℝ] Vec n} {w : Vec n}
    {K d ρ : ℝ} (hK : 0 < K) (hd : 0 < d) (hr : 0 < ρ)
    (hw : ‖w‖ = 1) (hH : ∀ x, ‖H x‖ ≤ K*‖x‖)
    (hl : ∀ t : ℝ, d ≤ ‖H w-t • w‖) (hq : ∀ a b, ρ ≤ ‖residual H w a b‖)
    (a b c : ℝ) :
    |a|+|b|+|c| ≤ inverseCost K d ρ * ‖a • w + b • H w + c • H (H w)‖ := by
  let v := a • w + b • H w
  let z := v + c • H (H w)
  let A := 1+K^2/ρ
  have h₁ := hH w
  rw [hw,mul_one] at h₁
  have h₂ : ‖H (H w)‖ ≤ K^2 := (hH _).trans (by rw [sq]; gcongr)
  have hc : |c| ≤ ‖z‖/ρ := by
    by_cases hc : c = 0
    · rw [hc,abs_zero]; positivity
    rw [le_div_iff₀ hr]
    apply (mul_le_mul_of_nonneg_left (hq (-b/c) (-a/c)) (abs_nonneg c)).trans
    rw [← Real.norm_eq_abs,← norm_smul]
    apply le_of_eq
    congr 1
    unfold residual z v
    rw [smul_sub,smul_sub,smul_smul,smul_smul,
      show c*(-b/c) = -b by field_simp,show c*(-a/c) = -a by field_simp]
    module
  have hv : ‖v‖ ≤ A*‖z‖ := by
    have h := norm_sub_le z (c • H (H w))
    rw [show z - c • H (H w) = v by unfold z; abel,norm_smul,Real.norm_eq_abs] at h
    apply (h.trans (add_le_add le_rfl (mul_le_mul hc h₂ (norm_nonneg _) (by positivity)))).trans
    exact le_of_eq (by unfold A; ring)
  have hb : |b| ≤ A/d*‖z‖ := by
    rw [div_mul_eq_mul_div]
    by_cases hb : b = 0
    · rw [hb,abs_zero]; unfold A; positivity
    rw [le_div_iff₀ hd]
    apply (mul_le_mul_of_nonneg_left (hl (-a/b)) (abs_nonneg b)).trans
    rw [← Real.norm_eq_abs,← norm_smul,smul_sub,smul_smul,
      show b*(-a/b) = -a by field_simp,neg_smul,sub_neg_eq_add,add_comm]
    exact hv
  have ha : |a| ≤ A*‖z‖ + A/d*‖z‖*K := by
    have h := norm_sub_le v (b • H w)
    rw [show v-b • H w = a • w by unfold v; abel,
      norm_smul,Real.norm_eq_abs,hw,mul_one,norm_smul,Real.norm_eq_abs] at h
    exact h.trans (add_le_add hv (mul_le_mul hb h₁ (norm_nonneg _) ((abs_nonneg _).trans hb)))
  apply (add_le_add (add_le_add ha hb) hc).trans
  change _ ≤ (A+A/d*K+A/d+1/ρ)*‖z‖
  exact le_of_eq (by ring)

theorem lemma101 (B : ℝ) : ∃ ε : ℝ, 0 < ε ∧
    Bound B fun s p z => ∃ w : Vec s.n, ‖w‖ = 1 ∧
      p = s.μ.real {ω | ∃ a b c : ℝ, a^2+b^2+c^2 = 1 ∧
        ‖a • w + b • s.normalized ω w + c • s.normalized ω (s.normalized ω w)‖ < ε} ∧
      z = 0 := by
  obtain ⟨K,d,ρ,hK,hd,hr,C,hC,e,he,h⟩ := stable_tail B
  have hi := inverseCost_pos hK hd hr
  refine ⟨1/inverseCost K d ρ,by positivity,C,hC,e,he,?_⟩
  rintro s _ _ ⟨w,hw,rfl,rfl⟩
  apply le_trans _ (h s _ _ ⟨w,hw,rfl,rfl⟩)
  refine measureReal_mono ?_ (measure_ne_top _ _)
  rintro ω ⟨a,b,c,hunit,hsmall⟩ ⟨hu,hl,hq⟩
  have hb := three_columns hK hd hr hw hu hl hq a b c
  have ht : 1 ≤ |a|+|b|+|c| := by
    have ha := abs_nonneg a
    have hbb := abs_nonneg b
    have hc := abs_nonneg c
    apply le_of_sq_le_sq _ (by positivity)
    nlinarith [sq_abs a,sq_abs b,sq_abs c,mul_nonneg ha hbb,mul_nonneg ha hc,mul_nonneg hbb hc]
  rw [lt_div_iff₀ hi,mul_comm] at hsmall
  exact hsmall.not_ge (ht.trans hb)

end TwoPoint
