import TwoPoint.QuadraticWeight
import TwoPoint.BesselDamping

/-! Integrability and one step of the quadratic exponential moment.
The scalar square and linear terms are separated by Cauchy–Schwarz. -/
noncomputable section
open MeasureTheory Real Finset Filter
namespace TwoPoint
variable {B : ℝ} {n : ℕ}

def hwCost (B : ℝ) := 1+32*B^2+2*squareCost B+squareFactor B
def hwRadius (B : ℝ) := 1/(4*hwCost B)

theorem hwCost_pos (B : ℝ) : 0 < hwCost B := by
  have := squareCost_pos B
  have := squareFactor_pos B
  unfold hwCost
  positivity

theorem hwRadius_pos (B : ℝ) : 0 < hwRadius B :=
  div_pos one_pos (by have := hwCost_pos B; positivity)

theorem hw_small (B : ℝ) : hwCost B*hwRadius B = 1/4 := by
  have := hwCost_pos B
  unfold hwRadius
  field_simp

theorem hw_square {a : ℝ} (h : |a| ≤ hwRadius B) :
    squareFactor B * |2*a| ≤ 1/2 := by
  have hs := squareCost_pos B
  have hf := squareFactor_pos B
  have hh := mul_le_mul (show squareFactor B ≤ hwCost B by unfold hwCost; nlinarith [sq_nonneg B])
    h (abs_nonneg _) (hwCost_pos B).le
  rw [hw_small] at hh
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith

namespace EntryLaw
variable (ν : EntryLaw B)

theorem hw_coordinate {a : ℝ} (h : |a| ≤ hwRadius B) (u : ℝ) :
    (∫ x, exp (a*x^2+2*u*x) ∂ν.μ) ≤ exp (a+hwCost B*a^2+hwCost B*u^2) := by
  obtain ⟨ha,ha'⟩ := ν.square_mgf (hw_square h)
  obtain ⟨hu,hu'⟩ := ν.exp_integral (4*u)
  have hfg : (∫ x, exp (a*x^2+2*u*x) ∂ν.μ) ≤
      exp ((a+2*squareCost B*a^2)+(32*B^2*u^2)) := by
    apply exp_pair (by fun_prop) (by fun_prop)
    · simp_rw [← mul_assoc]
      exact ha
    · simpa only [← mul_assoc,show (2:ℝ)*2 = 4 by norm_num] using hu
    · simp_rw [← mul_assoc 2 a]
      exact ha'.trans_eq (by ring_nf)
    · simp only [← mul_assoc,show (2:ℝ)*2 = 4 by norm_num]
      exact hu'.trans_eq (by ring_nf)
  have hs := squareCost_pos B
  have hf := squareFactor_pos B
  have h₁ : 2*squareCost B ≤ hwCost B := by unfold hwCost; nlinarith [sq_nonneg B]
  have h₂ : 32*B^2 ≤ hwCost B := by unfold hwCost; linarith
  apply hfg.trans
  apply exp_le_exp.mpr
  linarith [mul_le_mul_of_nonneg_right h₁ (sq_nonneg a),mul_le_mul_of_nonneg_right h₂ (sq_nonneg u)]
end EntryLaw

namespace RealForm
variable (ν : EntryLaw B) {A : RealForm n}

theorem quad_integrable (h : Contract A (hwRadius B)) :
    Integrable (fun x => exp (quad A x)) (iid ν (Fin n)) := by
  have hr := hwRadius_pos B
  have hh : squareFactor B * |hwRadius B| ≤ 1/2 := by
    have hd := hw_square (le_refl |hwRadius B| |>.trans (abs_of_pos hr).le)
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)] at hd
    linarith [mul_pos (squareFactor_pos B) (abs_pos.mpr hr.ne')]
  have hi : Integrable (fun x : Fin n → ℝ => exp (hwRadius B*mass x)) (iid ν (Fin n)) := by
    simp only [mass,mul_sum,exp_sum]
    exact Integrable.fintype_prod (fun _ => (ν.square_mgf hh).1)
  apply hi.mono' (by unfold quad action rowForm; fun_prop)
  exact Eventually.of_forall fun x => by
    rw [Real.norm_of_nonneg (exp_pos _).le,exp_le_exp]
    exact quad_le hr h x

theorem split_integral {T : RealForm (n+1)} (ha : Symm T) :
    (∫ x, exp (quad T x) ∂iid ν (Fin (n+1))) =
      ∫ z : ℝ × Col n, exp (T 0 0*z.1^2+2*rowForm (first T) z.2*z.1+
        quad (block T) z.2) ∂ν.μ.prod (iid ν (Fin n)) := by
  let f := fun z : ℝ × Col n => exp (T 0 0*z.1^2+2*rowForm (first T) z.2*z.1+
    quad (block T) z.2)
  have h := measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => ν.μ) 0
  apply Eq.trans _ (h.integral_comp' f)
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  dsimp only
  rw [quad_split ha]
  change _ = exp (T 0 0*(x 0)^2+2*rowForm (first T)
    (fun i : Fin n => x (Fin.succAbove 0 i))*x 0+
    quad (block T) (fun i : Fin n => x (Fin.succAbove 0 i)))
  rw [Fin.succAbove_zero]
end RealForm
end TwoPoint
