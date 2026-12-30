import TwoPoint.JointMultiplier
/-! The frequency budget in Proposition 3.2. It suffices to work with
a box of coefficients, including the mixed term of the symmetric form. -/
noncomputable section
open MeasureTheory Real Filter Finset
open scoped RealInnerProductSpace
namespace TwoPoint.Uniform
variable {B K N x y D b β : ℝ}

def Dual.box (p : Dual) (D : ℝ) :=
  |p.t| ≤ D ∧ |p.u| ≤ D ∧ |p.a| ≤ D ∧ |p.b| ≤ D ∧ |p.d| ≤ D

theorem symbol_bound {r s : ℝ} (hD : 1 ≤ D) {p : Dual} (hp : p.box D)
    (hr : |r| ≤ D) (hs : |s| ≤ D) :
    |p.eval r s| ≤ 5*D^3 := by
  obtain ⟨ht,hu,ha,hb,hd⟩ := hp
  have h := zero_lt_one.trans_le hD
  have h₁ {a z : ℝ} (h : |a| ≤ D) (g : |z| ≤ D) : |a*z| ≤ D^2 := by
    rw [abs_mul,sq]
    gcongr
  have h₂ {a z u : ℝ} (h : |a| ≤ D) (g : |z| ≤ D) (k : |u| ≤ D) : |a*z*u| ≤ D^3 := by
    rw [abs_mul,pow_succ]
    exact mul_le_mul (h₁ h g) k (abs_nonneg _) (sq_nonneg _)
  unfold Dual.eval
  apply (abs_add_le _ _).trans
  apply (add_le_add (abs_add_le _ _) (h₂ hd hr hs)).trans
  apply (add_le_add (add_le_add (abs_add_le _ _) (h₂ hb hs hs)) le_rfl).trans
  linarith [abs_add_le (p.t*r) (p.u*s),h₁ ht hr,h₁ hu hs,h₂ ha hr hr,
    show D^2 ≤ D^3 from pow_le_pow_right₀ hD (by norm_num)]

theorem coeff_bound (m : Sample B) (W : m.Ω)
    (hx : away m W N x (err β N)) (i : Fin m.n) :
    |coeff m W N x i| ≤ exp (β*N) := by
  rw [coeff,abs_inv]
  rw [← one_div]
  apply (one_div_le_one_div_of_le (err_pos β N) (hx i)).trans_eq
  rw [err,neg_mul,exp_neg,one_div,inv_inv]

theorem multiplier_bound {n : ℕ} (e : OrthonormalBasis (Fin n) ℝ (Vec n))
    (hD : 0 ≤ D) {f : Fin n → ℝ} (hf : ∀ i, |f i| ≤ D) (w : Vec n) :
    ‖multiplier e f w‖ ≤ D*‖w‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [multiplier_norm,mul_pow,← e.sum_sq_inner_right w,mul_sum]
  apply sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hf i) 2

theorem complement_bound (m : Sample B) (W : m.Ω) (hx : away m W N x (err β N))
    (hy : away m W N y (err β N)) (hD : 1 ≤ exp (β*N)) {p : Dual} (hp : p.box (exp (β*N)))
    (A : Finset (Fin m.n)) (w : Vec m.n) :
    ‖complementOp m W N x y p A w‖ ≤ 5*exp (β*N)^3*‖w‖ := by
  apply multiplier_bound _ (by positivity)
  intro i
  unfold outside
  split
  · rw [abs_zero]; positivity
  exact symbol_bound hD hp (coeff_bound m W hx i) (coeff_bound m W hy i)

theorem joint_room (B : ℝ) (hb : 0 < b) :
    ∀ᶠ t : ℝ in atTop, 5*exp (b/12*(t+1))^3*(4*threshold B*√t)+exp (b/12*(t+1)) <
      exp (b*t) := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1/2) (b/2)
    (by positivity)).const_mul (20*threshold B+1)
  rw [mul_zero] at h
  filter_upwards [h.eventually (gt_mem_nhds zero_lt_one),eventually_ge_atTop (1:ℝ)] with t ht hn
  change (20*threshold B+1)*(t^(1/2:ℝ)*exp (-(b/2)*t)) < 1 at ht
  rw [← sqrt_eq_rpow,neg_mul,exp_neg,← div_eq_mul_inv,← mul_div_assoc,
    div_lt_iff₀ (exp_pos _),one_mul] at ht
  have hu : exp (b/12*(t+1))^3 ≤ exp (b/2*t) := by
    rw [← exp_nat_mul,exp_le_exp]
    push_cast
    nlinarith
  have hv : exp (b/12*(t+1)) ≤ exp (b/2*t) := exp_le_exp.mpr (by nlinarith)
  have hm : 1 ≤ √t := Real.one_le_sqrt.mpr hn
  have hp : 0 < threshold B := by unfold threshold; positivity
  apply lt_of_le_of_lt (add_le_add (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hu (by norm_num)) (by positivity : 0 ≤ 4*threshold B*√t)) hv)
  have he : exp (b*t) = exp (b/2*t)*exp (b/2*t) := by rw [← exp_add]; congr 1; ring
  rw [he]
  nlinarith [mul_lt_mul_of_pos_right ht (exp_pos (b/2*t)),
    mul_le_mul_of_nonneg_right hm (exp_pos (b/2*t)).le]
end TwoPoint.Uniform
