import TwoPoint.PoleRange
noncomputable section
open Real MeasureTheory Filter Finset
open scoped RealInnerProductSpace
namespace TwoPoint.Uniform
open Plane
variable {B D c a b h U δ C ε R N x y α : ℝ} {m : Sample B} {W : m.Ω}
  {θ : ℝ × ℝ} {i : Fin m.n}
namespace Selection
variable (S : Selection m W N x y)

theorem rough_load (hm : m.N+1 = N) (hn : Ample α N)
    (hx : away m W N x (err α N)) (hy : away m W N y (err α N)) :
    S.load ≤ exp (α*N)^64 := by
  let Z := exp (α*N)
  have hz : 500 ≤ Z := hn.1.trans hn.2
  have hZ : 1 ≤ Z := by linarith
  have ht : size (S.reduced x) (S.reduced y) ≤ Z^4 := by
    have hp (j) : S.reduced x j^2+S.reduced y j^2 ≤ 2*Z^2 := by
      have h₁ := pow_le_pow_left₀ (abs_nonneg _) (coeff_bound m W hx j) 2
      have h₂ := pow_le_pow_left₀ (abs_nonneg _) (coeff_bound m W hy j) 2
      rw [sq_abs] at h₁ h₂
      exact (add_le_add (S.reduced_small x j) (S.reduced_small y j)).trans
        ((add_le_add h₁ h₂).trans_eq (two_mul _).symm)
    apply (add_le_add le_rfl (sum_le_sum fun j _ => hp j)).trans
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    have he : (m.n:ℝ) ≤ Z := (show m.N ≤ N by linarith).trans hn.2
    apply (add_le_add le_rfl (mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ 2*Z^2))).trans
    nlinarith only [one_le_pow₀ hZ (n := 3),mul_le_mul_of_nonneg_right hz (show 0 ≤ Z^3 by positivity)]
  unfold load weightCost
  apply (pow_le_pow_left₀ (by positivity) (mul_le_mul (show 4 ≤ Z by linarith)
    (pow_le_pow_left₀ (zero_le_one.trans (size_one _ _)) ht 2) (sq_nonneg _) (by positivity)) 4).trans
  rw [← pow_mul,← pow_succ',← pow_mul]
  exact pow_le_pow_right₀ hZ (by decide)
end Selection

open Fresnel

theorem tiny_error (h : 2 ≤ N) (hd : 0 < α) {d : ℝ} {k : ℕ} (hk : (k+8:ℝ)*2*α ≤ d) :
    err d (N-1)*exp (α*N)^k ≤ (err (4*α) N)^2 := by
  rw [err,err,← exp_nat_mul,← exp_nat_mul,← exp_add,exp_le_exp]
  push_cast
  have he : 0 ≤ (k+8:ℝ)*α := by positivity
  nlinarith only [mul_le_mul_of_nonneg_right hk (show 0 ≤ N-1 by linarith),
    mul_le_mul_of_nonneg_left h he]

def tailCost (B C : ℝ) := C*Fresnel.factor 1^44+44*moment B 18

theorem tailCost_pos (B : ℝ) (hC : 1 ≤ C) : 0 < tailCost B C := by
  have := factor_one 1
  have := moment_pos B 18
  unfold tailCost
  positivity

theorem remainder_bound (hm : m.N+1 = N) (hn : Ample α N) (ha : 0 < α)
    (hd : 1000000*α ≤ δ) (hc : 1 ≤ C) :
    let Z := exp (α*N)
    packetError B C δ (Z^10) (Z^200) (Z^320)⁻¹ m.N * Z^64 ≤
      tailCost B C*(err (4*α) N)^2 := by
  intro Z
  have hz : 1 ≤ Z := le_trans (by norm_num) (hn.1.trans hn.2)
  have h₁ : err δ m.N*Z^(200*18*44+64) ≤ (err (4*α) N)^2 := by
    rw [show m.N = N-1 by linarith]
    exact tiny_error (by linarith [hn.1]) ha (by norm_num; linarith)
  have h₂ : Z^(10*16)*(Z^320)⁻¹*Z^64 ≤ (err (4*α) N)^2 := by
    have he : (err (4*α) N)^2 = (Z^8)⁻¹ := by
      unfold err Z
      rw [← exp_nat_mul,← exp_nat_mul,← exp_neg]
      congr 1
      push_cast
      ring
    rw [he,← div_eq_mul_inv,div_mul_eq_mul_div,← pow_add,div_le_iff₀ (by positivity),
      ← div_eq_inv_mul,le_div_iff₀ (by positivity),← pow_add]
    exact pow_le_pow_right₀ hz (by decide)
  have := factor_one 1
  have := moment_pos B 18
  rw [packetError,tailCost,add_mul,add_mul,mul_pow ((Z^200)^18),← pow_mul,← pow_mul,← pow_mul]
  apply le_trans _ (add_le_add (mul_le_mul_of_nonneg_left h₁
    (by positivity : 0 ≤ C*Fresnel.factor 1^44)) (mul_le_mul_of_nonneg_left h₂
    (by positivity : 0 ≤ 44*moment B 18)))
  rw [pow_add]
  exact le_of_eq (by ring)
end TwoPoint.Uniform
