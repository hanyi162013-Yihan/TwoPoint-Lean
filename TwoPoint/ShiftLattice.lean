import TwoPoint.MixedWeights
/-! Stability of the restriction estimate under bounded translations
of the linear frequency. This allows weights in arbitrary directions. -/
noncomputable section
open MeasureTheory Real Filter Finset
namespace TwoPoint.Uniform
variable {n k q : ℕ} {B K p l L b c : ℝ} {H : Operator n} {w v : Vec n}
variable {u : Vec n} {I : Finset (Fin n)} {d : Fin n → ℝ}

theorem cost_shift (hd : ∀ i ∈ I, 1 ≤ d i ∧ d i ≤ L) (u v : Vec n) :
    latticeCost I d u ≤ 2*latticeCost I d (u+v)+2*L^2*‖v‖^2 := by
  apply le_trans _ (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (show ∑ i ∈ I, (v i)^2 ≤ ‖v‖^2 by
      rw [← cut_sq]; exact pow_le_pow_left₀ (norm_nonneg _) (cut_le I _) 2)
    (by positivity)))
  rw [latticeCost,latticeCost,mul_sum,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro i hi
  obtain ⟨hl,hu⟩ := hd i hi
  let y := d i*((u+v) i)
  have he : tor (d i*u i) ≤ tor y+|d i*v i| := by
    have h : d i*u i = y-d i*v i := by
      change d i*u i = d i*(u i+v i)-d i*v i
      ring
    rw [h]
    exact (tor_sub _ _).trans (add_le_add le_rfl (by simpa using tor_nearest (d i*v i) 0))
  have h₁ := pow_le_pow_left₀ (tor_nonneg _) he 2
  have h₂ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (zero_le_one.trans hl) hu 2)
    (sq_nonneg (v i))
  change _ ≤ 2*tor y^2+_
  nlinarith [sq_nonneg (tor y-|d i*v i|),sq_abs (d i*v i)]

def penalty (B R : ℝ) := exp ((4*upperScale B)^2*R^2)
theorem penalty_one (B R : ℝ) : 1 ≤ penalty B R :=
  one_le_exp_iff.mpr (by positivity)

theorem shifted_cos (B : ℝ) {R r s t : ℝ} {z : Pairs n} (hv : ‖v‖ ≤ R)
    (hu : c*min (r+s) t ≤ latticeCost (active B z) (weight z) u) :
    cosineProduct z (u+v) ≤ penalty B R*
      (exp (-(c/2)*s)*exp (-(c/2)*r)+exp (-(c/2)*t)) := by
  let M := (4*upperScale B)^2*R^2
  have h : c/2*min (r+s) t ≤ latticeCost (active B z) (weight z) (u+v)+M := by
    unfold M
    linarith [cost_shift (active_weight (B := B) z) u v,
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hv 2)
        (sq_nonneg (4*upperScale B))]
  apply (cosine_le (active B z) _ _).trans
  change _ ≤ exp M*_
  rw [← exp_add,mul_add,← exp_add,← exp_add]
  rcases le_total (r+s) t with he|he
  · rw [min_eq_left he] at h
    exact le_add_of_le_of_nonneg (exp_le_exp.mpr (by linarith)) (exp_pos _).le
  rw [min_eq_right he] at h
  exact le_add_of_nonneg_of_le (exp_pos _).le (exp_le_exp.mpr (by linarith))
end TwoPoint.Uniform
