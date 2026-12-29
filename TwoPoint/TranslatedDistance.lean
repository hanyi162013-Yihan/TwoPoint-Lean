import TwoPoint.GaussianPhase
import TwoPoint.GaussianNorm

/-! Control the torus-distance term of (11.2) with a Gaussian norm
moment. The estimate loses exp(k), which the separate rank estimate
can absorb. -/
noncomputable section
open MeasureTheory ProbabilityTheory Real Finset Filter
open scoped RealInnerProductSpace
namespace TwoPoint
variable {a u b : ℝ} {n k : ℕ}

theorem shifted_torus (hb : 0 ≤ b) (hu : b ≤ u) (w : Fin n → Vec k)
    (hw : BesselFamily w) (y : Col n) (g : Vec k) :
    torSq y ≤ 2*torSq (shiftRow y w b g) + 2*u^2*‖g‖^2 := by
  have h (i : Fin n) :
      tor (y i)^2 ≤ 2*tor (shiftRow y w b g i)^2 + 2*u^2*⟪w i,g⟫^2 := by
    have ht : tor (y i) ≤ tor (shiftRow y w b g i) + tor (b*⟪g,w i⟫) := by
      simpa only [shiftRow,add_sub_cancel_right] using tor_sub (shiftRow y w b g i) (b*⟪g,w i⟫)
    have hv : tor (b*⟪g,w i⟫) ≤ |b*⟪g,w i⟫| := by
      simpa using tor_nearest (b*⟪g,w i⟫) 0
    have hh := pow_le_pow_left₀ (tor_nonneg _) hv 2
    rw [sq_abs,mul_pow,real_inner_comm] at hh
    have hh' := pow_le_pow_left₀ (tor_nonneg _) ht 2
    rw [real_inner_comm] at hh'
    nlinarith [sq_nonneg (tor (shiftRow y w b g i)-tor (b*⟪w i,g⟫)),
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hb hu 2) (sq_nonneg ⟪w i,g⟫)]
  have he := sum_le_sum (s := univ) fun i _ => h i
  rw [sum_add_distrib,← mul_sum,← mul_sum] at he
  exact he.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hw g) (by positivity)))

def shiftCost (a u : ℝ) := min (a/2) (1/(8*u^2))

theorem shiftCost_pos (ha : 0 < a) (hu : 0 < u) : 0 < shiftCost a u :=
  lt_min (by positivity) (by positivity)

theorem translated_distance (ha : 0 < a) (hb : 0 < b) (hu : b ≤ u)
    (w : Fin n → Vec k) (hw : BesselFamily w) (y : Col n) :
    (∫ g, exp (-a*torSq (shiftRow y w b g)) ∂stdGaussian (Vec k)) ≤
      exp (k-shiftCost a u*torSq y) := by
  let p := shiftCost a u
  have hu₀ := hb.trans_le hu
  have hp : 0 < p := shiftCost_pos ha hu₀
  have hp₁ : p ≤ a/2 := min_le_left _ _
  have hp₂ : p*(8*u^2) ≤ 1 := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have hi := (gaussian_norm_integrable k).const_mul (exp (-p*torSq y))
  apply (integral_mono_of_nonneg (Eventually.of_forall fun _ => (exp_pos _).le) hi ?_).trans
  · rw [integral_const_mul,gaussian_norm_moment,sub_eq_neg_add,neg_mul,exp_add]
    apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
    rw [← mul_one (k:ℝ),exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity)
      ((show (√2:ℝ) ≤ 1+1 by nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]).trans
        (add_one_le_exp 1)) k
  · filter_upwards with g
    rw [← exp_add,exp_le_exp]
    have ht : 0 ≤ torSq (shiftRow y w b g) := sum_nonneg fun _ _ => sq_nonneg _
    linarith [mul_le_mul_of_nonneg_left (shifted_torus hb.le hu w hw y g) hp.le,
      mul_le_mul_of_nonneg_right hp₁ ht,mul_le_mul_of_nonneg_right hp₂ (sq_nonneg ‖g‖)]
end TwoPoint
