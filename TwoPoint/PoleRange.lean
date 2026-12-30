import TwoPoint.PoleLaw
import TwoPoint.DyadicSchur
noncomputable section
open Real MeasureTheory Filter Finset
open scoped RealInnerProductSpace
namespace TwoPoint.Uniform
open Plane
variable {B D c a b h U δ C ε R N x y α : ℝ} {m : Sample B} {W : m.Ω}
  {θ : ℝ × ℝ} {i : Fin m.n}

def Ample (α N : ℝ) := 500 ≤ N ∧ N ≤ exp (α*N)

theorem ample_eventually (ha : 0 < α) : ∀ᶠ t in atTop, Ample α t := by
  filter_upwards [eventually_ge_atTop (500:ℝ),absorb 1 ha] with t ht he
  refine ⟨ht,?_⟩
  rw [rpow_one,err,err,neg_zero,zero_mul,exp_zero,neg_mul,exp_neg,← div_eq_mul_inv,
    div_le_one (exp_pos _)] at he
  exact he

theorem small_theta (hθ : θ ∈ FourierBox R (err (4*α) N)) :
    |θ.1| ≤ exp (α*N)^4 ∧ |θ.2| ≤ exp (α*N)^4 := by
  have he : 1/(price R*err (4*α) N) ≤ exp (α*N)^4 := by
    apply (one_div_le_one_div_of_le (err_pos _ _) (le_mul_of_one_le_left (err_pos _ _).le
      (show 1 ≤ price R from le_add_of_nonneg_right (by positivity)))).trans
    rw [err,neg_mul,exp_neg,one_div,inv_inv,← exp_nat_mul]
    exact le_of_eq (by push_cast; ring_nf)
  exact ⟨(abs_le.mpr hθ.1).trans he,(abs_le.mpr hθ.2).trans he⟩

theorem pure_box (hn : 0 ≤ N) (hb : 4*α ≤ b)
    (hθ : θ ∈ FourierBox R (err (4*α) N)) : (pure θ).box (exp (b*N)) := by
  have he : exp (α*N)^4 ≤ exp (b*N) := by
    rw [← exp_nat_mul,exp_le_exp]
    push_cast
    nlinarith
  obtain ⟨h₁,h₂⟩ := small_theta hθ
  refine ⟨h₁.trans he,h₂.trans he,?_,?_,?_⟩ <;> simp [pure,(exp_pos _).le]

theorem symbol_small (hZ : 2 ≤ exp (α*N)) (hx : away m W N x (err α N))
    (hy : away m W N y (err α N)) (hθ : θ ∈ FourierBox R (err (4*α) N)) (j : Fin m.n) :
    |symbol m W N x y (pure θ) j| ≤ exp (α*N)^10 := by
  let Z := exp (α*N)
  have hz : 1 ≤ Z := le_trans (by norm_num) hZ
  rw [pure_eval]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  obtain ⟨h₁,h₂⟩ := small_theta hθ
  apply (add_le_add (mul_le_mul (coeff_bound m W hx j) h₁ (abs_nonneg _) (exp_pos _).le)
    (mul_le_mul (coeff_bound m W hy j) h₂ (abs_nonneg _) (exp_pos _).le)).trans
  exact (show Z*Z^4+Z*Z^4 ≤ Z^6 by
    nlinarith only [mul_le_mul_of_nonneg_right (show 2 ≤ Z from hZ) (show 0 ≤ Z^5 by positivity)]).trans
    (pow_le_pow_right₀ hz (by decide))

theorem cutoff_space {Z : ℝ} (hZ : 500 ≤ Z) :
    4*((1+2*π)*Z^10)^2 ≤ (Z^320)⁻¹ * (Z^200)^2 := by
  have hz : 1 ≤ Z := by linarith
  have hp : 4*(1+2*π)^2 ≤ Z := by nlinarith [pi_lt_four,pi_pos]
  rw [mul_pow,← mul_assoc,← pow_mul,← pow_mul]
  apply (mul_le_mul_of_nonneg_right hp (by positivity : 0 ≤ Z^(10*2))).trans
  rw [← pow_succ',← div_eq_inv_mul,le_div_iff₀ (by positivity),← pow_add]
  exact pow_le_pow_right₀ hz (by decide)

namespace Selection
variable (S : Selection m W N x y)

theorem space (hn : Ample α N) (hx : away m W N x (err α N)) (hy : away m W N y (err α N))
    (hθ : θ ∈ FourierBox R (err (4*α) N)) :
    Fresnel.Space (exp (α*N)^10) (exp (α*N)^200) (exp (α*N)^320)⁻¹
      S.stretch (symbol m W N x y (pure θ)) := by
  have hZ := hn.1.trans hn.2
  have hz : 2 ≤ exp (α*N) := by linarith
  have hu : 1 ≤ exp (α*N) := by linarith
  refine ⟨one_le_pow₀ hu,one_le_pow₀ hu,by positivity,inv_le_one_of_one_le₀ (one_le_pow₀ hu),
    cutoff_space hZ,fun j => ⟨S.stretch_one _,?_,symbol_small hz hx hy hθ _⟩⟩
  apply (pow_le_pow_left₀ (zero_le_one.trans (S.stretch_one j)) (S.stretch_le j) 2).trans
  unfold scale
  rw [max_def]
  split
  · rw [sq_sqrt (by positivity)]
    have h₁ := pow_le_pow_left₀ (abs_nonneg _) (coeff_bound m W hx j) 2
    have h₂ := pow_le_pow_left₀ (abs_nonneg _) (coeff_bound m W hy j) 2
    rw [sq_abs] at h₁ h₂
    apply le_trans _ (pow_le_pow_right₀ hu (by decide : 3 ≤ 10))
    nlinarith [mul_le_mul_of_nonneg_right hz (sq_nonneg (exp (α*N)))]
  simpa using one_le_pow₀ hu (n := 10)
end Selection
end TwoPoint.Uniform
