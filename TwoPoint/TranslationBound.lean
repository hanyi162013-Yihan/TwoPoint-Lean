import TwoPoint.TranslatedDistance
import TwoPoint.PhaseBound

/-! Lemma 11.1 with a different uniform rate. The proof uses an auxiliary
Fourier series and a Gaussian square moment. It does not assume a
concentration or Poincaré inequality. -/
noncomputable section
open MeasureTheory ProbabilityTheory Real Finset
open scoped RealInnerProductSpace
namespace TwoPoint
variable {a l b u p c : ℝ} {n k : ℕ}

def combinedRate (c p : ℝ) := min c 1*p/(p+2)

theorem combine_exponents {K Y M : ℝ} (hc : 0 < c) (hp : 0 < p)
    (hK : 0 ≤ K) (hY : 0 ≤ Y) (h₁ : M ≤ err c K) (h₂ : M ≤ exp (K-p*Y)) :
    M ≤ err (combinedRate c p) (K+Y) := by
  rcases le_total (p*Y) (2*K) with h|h
  · apply h₁.trans
    apply exp_le_exp.mpr
    rw [neg_mul,neg_mul,neg_le_neg_iff,combinedRate,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    apply (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (min_le_left c 1) hp.le) (add_nonneg hK hY)).trans
    linarith [mul_le_mul_of_nonneg_left h hc.le]
  · apply h₂.trans
    apply exp_le_exp.mpr
    rw [neg_mul,le_neg,combinedRate,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    apply (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (min_le_right c 1) hp.le) (add_nonneg hK hY)).trans
    linarith [mul_le_mul_of_nonneg_right h hp.le]

def translationRate (a l u : ℝ) := combinedRate (signRate a l) (shiftCost a u)
theorem translationRate_pos (ha : 0 < a) (hl : 0 < l) (hu : 0 < u) :
    0 < translationRate a l u := by
  have hc := signRate_pos ha hl
  have hp := shiftCost_pos ha hu
  unfold translationRate combinedRate
  positivity

theorem bessel_translation (ha : 0 < a) (hl : 0 < l) (hb : l ≤ b) (hu : b ≤ u)
    (w : Fin n → Vec k) (hw : BesselFamily w) (he : (k:ℝ)/16 ≤ energy w) (y : Col n) :
    (∫ g, exp (-a*torSq (shiftRow y w b g)) ∂stdGaussian (Vec k)) ≤
      err (translationRate a l u) (k+torSq y) :=
  combine_exponents (signRate_pos ha hl) (shiftCost_pos ha ((hl.trans_le hb).trans_le hu))
    (by positivity) (sum_nonneg fun _ _ => sq_nonneg _)
    (translated_rank ha hl hb w hw he y) (translated_distance ha (hl.trans_le hb) hu w hw y)

def TestRows (U : Fin n → Vec k) :=
  (∀ g, ∑ i, ⟪U i,g⟫^2 ≤ 4*‖g‖^2) ∧ (k:ℝ)/4 ≤ energy U

theorem lemma111 (ha : 0 < a) (hl : 0 < l) (hb : l ≤ b) (hu : b ≤ u)
    (U : Fin n → Vec k) (hU : TestRows U) (y : Col n) :
    (∫ g, exp (-a*torSq (shiftRow y U b g)) ∂stdGaussian (Vec k)) ≤
      err (translationRate a (2*l) (2*u)) (k+torSq y) := by
  let w := fun i => (1/2:ℝ) • U i
  have hw : BesselFamily w := by
    intro g
    simp only [w,real_inner_smul_left,mul_pow,← mul_sum]
    linarith [hU.1 g]
  have he : (k:ℝ)/16 ≤ energy w := by
    simp only [energy,w,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,← mul_sum]
    have hh := hU.2
    unfold energy at hh
    linarith
  have h (g : Vec k) : shiftRow y U b g = shiftRow y w (2*b) g := by
    funext i
    simp only [shiftRow,w,real_inner_smul_right]
    ring
  simp_rw [h]
  exact bessel_translation ha (by positivity) (by linarith) (by linarith) w hw he y
end TwoPoint
