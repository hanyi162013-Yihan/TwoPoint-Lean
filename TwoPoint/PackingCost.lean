import TwoPoint.FramePacking

/-! Constants for the large concentration levels. The total exponent
q equals the number of coordinates in a frame. -/
noncomputable section
open Real
namespace TwoPoint
variable {C N W L t D : ℝ} {q : ℕ}

def coverLoss (C W : ℝ) := 8*exp (2*C)*(1+4*W)
def coverFactor (C W : ℝ) := 4*(coverLoss C W)^2/(cubePrice*exp (-1))

theorem coverLoss_one (hC : 0 < C) (hW : 0 < W) : 1 ≤ coverLoss C W := by
  have he := one_le_exp_iff.mpr (show 0 ≤ 2*C by positivity)
  unfold coverLoss
  nlinarith [mul_pos (exp_pos (2*C)) hW]

theorem coverFactor_pos (hW : 0 < W) (C : ℝ) : 0 < coverFactor C W := by
  have := cubePrice_pos
  unfold coverFactor coverLoss
  positivity

theorem cover_bad (hL : 1 ≤ L) (hD : 1 ≤ D) (hq : (q:ℝ) ≤ 2*N) :
    err (4*L) N ≤ (D/L)^(2*q) := by
  have hp : 0 < L := by linarith
  apply le_trans (b := (exp (-L))^(2*q))
  · rw [err,← exp_nat_mul,exp_le_exp]
    push_cast
    nlinarith
  apply pow_le_pow_left₀ (exp_pos _).le
  rw [exp_neg,← one_div]
  exact (one_div_le_one_div_of_le hp (by linarith [add_one_le_exp L])).trans
    (div_le_div_of_nonneg_right hD hp.le)

theorem cover_markov (hC : 0 < C) (hW : 0 < W) (ht : 0 < t)
    (hL : 1 ≤ L) (hN : 0 < N) (hq : N ≤ q) :
    (W*(4*t))^(2*q)/(err (2*C) N*(L*t)^q/8)^2 ≤ (coverLoss C W/L)^(2*q) := by
  have hp : 0 < L := by linarith
  have h₀ := err_pos (2*C) N
  have he : (8:ℝ) ≤ 8^q := by
    have hh : 0 < q := by exact_mod_cast (hN.trans_le hq)
    simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 8) (show 1 ≤ q from hh)
  have he' : exp (2*C*N) ≤ (exp (2*C))^q := by
    rw [← exp_nat_mul,exp_le_exp]
    nlinarith
  have hh : 8*exp (2*C*N)*(4*W)^q ≤ (coverLoss C W)^q := by
    unfold coverLoss
    rw [mul_pow (8*exp (2*C)),mul_pow 8]
    exact mul_le_mul (mul_le_mul he he' (exp_pos _).le (by positivity))
      (pow_le_pow_left₀ (by positivity) (by linarith) q) (by positivity) (by positivity)
  rw [Nat.mul_comm 2 q,pow_mul,pow_mul,← div_pow]
  apply pow_le_pow_left₀ (by positivity)
  rw [div_pow]
  apply le_trans _ (div_le_div_of_nonneg_right hh (by positivity))
  apply le_of_eq
  rw [err,neg_mul,exp_neg,show W*(4*t) = 4*W*t by ring,mul_pow (4*W) t,mul_pow L t]
  field_simp

theorem cover_cost (hC : 0 < C) (hW : 0 < W) (ht : 0 < t) (hL : 1 ≤ L)
    (hN : 0 < N) (h₁ : N ≤ q) (h₂ : (q:ℝ) ≤ 2*N) :
    (err (4*L) N + (W*(4*t))^(2*q)/(err (2*C) N*(L*t)^q/8)^2) /
      ((cubePrice*exp (-1)*t)^q/2) ≤ (coverFactor C W/(L^2*t))^q := by
  have hc := cubePrice_pos
  have hp : 0 < L := by linarith
  have hh := add_le_add (cover_bad hL (coverLoss_one hC hW) h₂)
    (cover_markov hC hW ht hL hN h₁)
  apply (div_le_div_of_nonneg_right hh (by positivity)).trans
  rw [← two_mul,pow_mul,div_div_eq_mul_div]
  let F := (coverLoss C W/L)^2/(cubePrice*exp (-1)*t)
  have hF : 0 ≤ F := by unfold F; positivity
  have he : (4:ℝ) ≤ 4^q := by
    have hh : 0 < q := by exact_mod_cast (hN.trans_le h₁)
    simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4) (show 1 ≤ q from hh)
  have h : coverFactor C W/(L^2*t) = 4*F := by
    unfold F coverFactor
    field_simp
  rw [h,mul_pow 4]
  apply le_trans _ (mul_le_mul_of_nonneg_right he (pow_nonneg hF _))
  unfold F
  rw [div_pow]
  exact le_of_eq (by ring)
end TwoPoint
