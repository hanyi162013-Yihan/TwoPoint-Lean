import TwoPoint.FixedTrial
import TwoPoint.RestrictionEvent
import TwoPoint.LatticeDirection
/-! The diagonal multipliers are prescribed before sampling. We round
in the weighted coordinates and undo the weights at the net points. -/
noncomputable section
open Real Finset MeasureTheory Filter
namespace TwoPoint.Uniform.Many
variable {n r : ℕ} {B δ η K M γ a b t L W : ℝ}
variable {l h c R Q F : ℝ} {I : Finset (Fin n)} {d : Fin n → ℝ} {v : Vec n}

def undo (I : Finset (Fin n)) (d : Fin n → ℝ) (z : Fin I.card → ℤ) : Vec I.card :=
  column (fun i => (z i:ℝ)/d (idx I i))

theorem weighted_round (hl : 0 < l) (hL : 0 < L)
    (hd : ∀ i ∈ I, l ≤ d i ∧ d i ≤ L) (u : Vec n) :
    ∃ z : Fin I.card → ℤ, ‖integerVector z‖ ≤ L*‖u‖+√(latticeCost I d u) ∧
      ‖cut I u-undo I d z‖ ≤ √(latticeCost I d u)/l := by
  let y := column (fun i => d (idx I i)*u (idx I i))
  let z := fun i => round (y i)
  have he : ‖y-integerVector z‖ = √(latticeCost I d u) := by
    rw [← Real.sqrt_sq (norm_nonneg _),← coord_energy,latticeCost,
      ← idx_sum I (fun i => tor (d i*u i)^2)]
    congr 1
    apply sum_congr rfl
    intro i _
    rw [tor,sq_abs]
    rfl
  have hy : ‖y‖ ≤ L*‖cut I u‖ := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [← coord_energy,mul_pow,← coord_energy,mul_sum]
    apply sum_le_sum
    intro i _
    change (d (idx I i)*u (idx I i))^2 ≤ L^2*(u (idx I i))^2
    rw [mul_pow]
    have hh := hd _ (idx_mem I i)
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hl.le.trans hh.1) hh.2 _) (sq_nonneg _)
  rw [← he]
  refine ⟨z,?_,?_⟩
  · rw [norm_sub_rev,add_comm]
    exact (norm_le_norm_sub_add (integerVector z) y).trans
      (add_le_add le_rfl (hy.trans (mul_le_mul_of_nonneg_left (cut_le I u) hL.le)))
  rw [le_div_iff₀ hl]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [mul_pow,← coord_energy,← coord_energy,sum_mul]
  apply sum_le_sum
  intro i _
  have hh := hd _ (idx_mem I i)
  have hp := hl.trans_le hh.1
  change (u (idx I i)-(z i:ℝ)/d (idx I i))^2*l^2 ≤ (d (idx I i)*u (idx I i)-(z i:ℝ))^2
  apply le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl.le hh.1 2) (sq_nonneg _))
  rw [← mul_pow,sub_mul,div_mul_cancel₀ _ hp.ne',mul_comm (u _)]

theorem undo_close {z : Fin I.card → ℤ} (hv : ‖v‖ = 1)
    (hQ : 0 < Q) (hR : Q ≤ R) (hr : R ≤ Q+h)
    (he : ‖cut I (R • v)-undo I d z‖ ≤ h/l) :
    ‖cut I v-Q⁻¹ • undo I d z‖ ≤ (1+1/l)*h/Q := by
  rw [le_div_iff₀ hQ,mul_comm,← Real.norm_of_nonneg hQ.le,← norm_smul,smul_sub,Real.norm_of_nonneg hQ.le,
    smul_inv_smul₀ hQ.ne']
  apply (norm_sub_le_norm_sub_add_norm_sub _ (cut I (R • v)) _).trans
  rw [map_smul,← sub_smul,norm_smul,Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr hR)]
  have hh' := mul_le_of_le_one_right (by linarith : 0 ≤ -(Q-R)) ((cut_le I v).trans hv.le)
  rw [map_smul] at he
  linarith [show (1:ℝ)/l*h = h/l by ring]

end TwoPoint.Uniform.Many
