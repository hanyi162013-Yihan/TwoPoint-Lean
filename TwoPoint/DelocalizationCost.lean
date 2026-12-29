import TwoPoint.Reserve

/-! The exponent difference 15/16 − 7/8 absorbs the choice of support
and the approximation of the unit vector. Only the scalar net remains
as a prefactor independent of dimension. -/
noncomputable section
open Real MeasureTheory Finset
namespace TwoPoint
variable {η b D K : ℝ}

theorem deloc_cost (he : 0 < η) (hD : 0 < D) (hK : 0 < K) :
    ∃ b : ℝ, 0 < b ∧ b ≤ 1/2 ∧ 3*b ≤ η/2 ∧
      ∀ n j k : ℕ, 8*j ≤ 7*n → 15*n ≤ 16*k →
        (2:ℝ)^n*(1+2/b)^j*exp n*(D*((6*K+1)*b))^k ≤ err 1 n := by
  let W := D*(6*K+1)
  have hw : 0 < W := by unfold W; positivity
  let Q := 16*(W+10)+6/η
  have hq : 16*(W+10) ≤ Q := le_add_of_nonneg_right (by positivity)
  have hq' : 6/η ≤ Q := le_add_of_nonneg_left (by positivity)
  have hq₀ : 0 < Q := by linarith
  have hu : W ≤ Q := by linarith
  let b := exp (-Q)
  have hb : 0 < b := exp_pos _
  have hb' : b ≤ 1/2 := by
    unfold b
    rw [exp_neg,← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [add_one_le_exp Q])
  have hb'' : 3*b ≤ η/2 := by
    unfold b
    rw [exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
    linarith [(div_le_iff₀ he).mp hq',mul_le_mul_of_nonneg_left (add_one_le_exp Q) he.le]
  refine ⟨b,hb,hb',hb'',?_⟩
  intro n j k hj hk
  have hn : (0:ℝ) ≤ n := by positivity
  have hj' : 8*(j:ℝ) ≤ 7*n := by exact_mod_cast hj
  have hk' : 15*(n:ℝ) ≤ 16*k := by exact_mod_cast hk
  have h₁ : (2:ℝ) ≤ exp 2 := by linarith [add_one_le_exp 2]
  have h₂ : 1+2/b ≤ exp (3+Q) := by
    rw [exp_add,show b = exp (-Q) from rfl,exp_neg,div_inv_eq_mul]
    linarith [add_one_le_exp Q,mul_le_mul_of_nonneg_right (add_one_le_exp 3) (exp_pos Q).le]
  have h₃ : D*((6*K+1)*b) ≤ exp (W-Q) := by
    rw [← mul_assoc,exp_sub]
    unfold b
    rw [exp_neg,← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right (by change W ≤ exp W; linarith [add_one_le_exp W])
      (exp_pos _).le
  apply le_trans (b := exp 2^n*exp (3+Q)^j*exp n*exp (W-Q)^k) (by gcongr)
  rw [← exp_nat_mul,← exp_nat_mul,← exp_nat_mul,← exp_add,← exp_add,← exp_add]
  apply exp_le_exp.mpr
  linarith [mul_le_mul_of_nonneg_right hj' (by positivity : 0 ≤ 3+Q),
    mul_le_mul_of_nonpos_right hk' (by linarith : W-Q ≤ 0),
    mul_le_mul_of_nonneg_right hq hn,mul_nonneg hw.le hn]

variable {n : ℕ} {δ : ℝ} {H : Vec n →ₗ[ℝ] Vec n} {v y : Vec n} {a r : ℝ}

theorem approx_eigenvector (hK : 0 < K) (h : ∀ x, ‖H x‖ ≤ K*‖x‖)
    (ha : |a| ≤ K) (hv : H v = a • v) (hy : ‖y‖ = 1)
    (hvy : ‖v-y‖ ≤ 3*b) (hr : |a-r| ≤ b) :
    ‖H y-r • y‖ ≤ (6*K+1)*b := by
  have he : H y-r • y = H (y-v) + a • (v-y) + (a-r) • y := by
    rw [map_sub,hv]; module
  rw [he]
  apply (norm_add_le _ _).trans
  apply (add_le_add (norm_add_le _ _) le_rfl).trans
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,hy,mul_one]
  have hh := h (y-v)
  rw [norm_sub_rev] at hh
  linarith [mul_le_mul_of_nonneg_right ha (norm_nonneg (v-y)),
    mul_le_mul_of_nonneg_left hvy hK.le]

theorem approx_dispersed (h : dispersed v δ η) (hb : 3*b ≤ η/2) (hvy : ‖v-y‖ ≤ 3*b) :
    dispersed y δ (η/2) := by
  intro S hS
  have hu := (cut_le Sᶜ (v-y)).trans hvy
  rw [map_sub] at hu
  linarith [norm_sub_norm_le (cut Sᶜ v) (cut Sᶜ y),h S hS]
end TwoPoint
