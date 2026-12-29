import TwoPoint.FrameWeight
import TwoPoint.Frames

/-! Combining (12.6) with the deficit estimate in Gaussian frequency
coordinates. The upper frame block remains fixed in this integral. -/
noncomputable section
open Real MeasureTheory Finset Filter
namespace TwoPoint
variable {B N t M C s α : ℝ} {r l d : ℕ}

theorem frame_square_integral (ν : EntryLaw B) (X : Fin d → Vec r) (hN : 0 < N) (t : ℝ)
    (l : ℕ) :
    (∫ Y, frameWeight ν X Y N t ^ 2 ∂gaussianColumns r l) =
      ∫ P, exp (-rowLoss (doubleFrame X) 0 t P)*gaussianPenalty r N t P
        ∂LazyMatrix ν l (d+d) := by
  let f := fun z : (Fin r → Vec l) × (Fin l → Col (d+d)) => exp (-rowLoss (doubleFrame X) 0 t z.2 - dualLoss z.2 N t z.1)
  have hi : Integrable f ((gaussianColumns r l).prod (LazyMatrix ν l (d+d))) := by
    apply bounded_integrable
    · simp only [f,dualLoss_formula,rowLoss,synthesis]
      fun_prop
    intro z
    have hh : 0 ≤ dualLoss z.2 N t z.1 :=
      mul_nonneg (by positivity) (sum_nonneg fun _ _ => sq_nonneg _)
    exact ⟨(exp_pos _).le,exp_le_one_iff.mpr (by linarith [rowLoss_nonneg (doubleFrame X) 0 t z.2])⟩
  simp_rw [frameWeight_sq ν X _ hN t]
  change (∫ Y, ∫ P, f (Y,P) ∂LazyMatrix ν l (d+d) ∂gaussianColumns r l) = _
  rw [← integral_prod _ hi,integral_prod_symm _ hi]
  apply integral_congr_ae
  filter_upwards with P
  dsimp only [f,gaussianPenalty]
  rw [← integral_const_mul]
  simp_rw [sub_eq_add_neg,exp_add]

theorem RectangleControl.frame_square (H : RectangleControl B C s α) (ν : EntryLaw B)
    (X : Fin d → Vec r) (htall : ((d+d:ℕ):ℝ) ≤ α*l) (hN : 0 < N) (ht : 0 < t)
    (hl : N ≤ 2*l) (hM : TorusBudget B X t M) :
    (∫ Y, frameWeight ν X Y N t ^ 2 ∂gaussianColumns r l) ≤
      err 1 ((l:ℝ)*(2*d)) + ∑ k ∈ range (2*d+1),
        (√(1/s)*t)^(r*(2*d-k))*(exp (-(jointRate B)*l*k/2)*(M^2)^l) := by
  rw [frame_square_integral ν X hN]
  have hh := H.deficit_average ν htall (doubleFrame X) 0 hM.double r hN ht hl
  simpa only [two_mul,Nat.cast_add] using hh

theorem frame_term {W A c : ℝ} (hW : 0 ≤ W) (ht : 0 < t)
    (hA : 1 ≤ A) (h₁ : √(1/s) ≤ A) (h₂ : W ≤ A) (r l d k : ℕ) :
    (√(1/s)*t)^(r*(2*d-k)) * (exp (-c*l*k/2)*(((W*t)^r)^2)^l) ≤
      A^(2*r*(d+l))*(t^(r*(2*d-k))*exp (-(c/2)*l*k)*t^(2*r*l)) := by
  have h₀ : 0 < A := by linarith
  have he : -(c/2)*l*k = -c*l*k/2 := by ring
  have hp : (((W*t)^r)^2)^l = W^(2*r*l)*t^(2*r*l) := by
    rw [← pow_mul,← pow_mul,← Nat.mul_assoc,Nat.mul_comm r 2,mul_pow]
  rw [hp,mul_pow,he]
  have hu : √(1/s)^(r*(2*d-k)) * W^(2*r*l) ≤ A^(2*r*(d+l)) := by
    apply (mul_le_mul (pow_le_pow_left₀ (sqrt_nonneg _) h₁ _) (pow_le_pow_left₀ hW h₂ _)
      (by positivity) (by positivity)).trans
    rw [← pow_add]
    apply pow_le_pow_right₀ hA
    have hk := Nat.sub_le (2*d) k
    nlinarith
  apply le_trans _ (mul_le_mul_of_nonneg_right hu (by positivity :
    0 ≤ t^(r*(2*d-k))*exp (-c*l*k/2)*t^(2*r*l)))
  exact le_of_eq (by ring)
end TwoPoint
