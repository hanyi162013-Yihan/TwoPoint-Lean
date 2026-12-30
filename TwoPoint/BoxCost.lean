import TwoPoint.BoxWidths
/-! Choose the lower resolution after fixing the rank. -/
noncomputable section
open Real MeasureTheory Filter Finset
open scoped RealInnerProductSpace
namespace TwoPoint.Uniform.Fresnel
variable {B D c a b h U : ℝ} {p : ℕ} {z : ℂ} {m : Sample B} {W : m.Ω}
  {F : Col m.n → ℂ} {A S : Finset (Fin m.n)} {i : Fin m.n}
variable {T : Operator m.n} {g d r C L : ℝ}
variable {q k : ℕ} {η N : ℝ}

def resolution (r : ℝ) (q : ℕ) := r/(18*q+1)
theorem resolution_pos (hr : 0 < r) (q : ℕ) : 0 < resolution r q := by
  unfold resolution
  positivity

theorem room (hr : 0 < r) (q : ℕ) : 18*q*resolution r q ≤ r := by
  unfold resolution
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith

def boxCost (q : ℕ) (C r : ℝ) :=
  exp q*(C*factor r^q+C*(2^18*factor 1)^q)
theorem boxCost_pos (q : ℕ) (hc : 0 < C) (r : ℝ) : 0 < boxCost q C r := by
  have := factor_one r
  have := factor_one 1
  unfold boxCost
  positivity

theorem axis_error (hn : 0 ≤ N) (he : 0 < η) (hr : 18*q*η ≤ r) (hk : k ≤ q) :
    err r N*((2/err η N)^18*factor 1)^k ≤ (2^18*factor 1)^q := by
  have he' : 1 ≤ 2/err η N := (one_le_div (err_pos _ _)).mpr
    ((err_le_one he.le hn).trans (by norm_num))
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_right₀
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ he') (factor_one 1)) hk)
      (err_pos r N).le).trans
  have ht : err r N ≤ (err η N ^ 18)^q := by
    rw [err,err,← exp_nat_mul,← exp_nat_mul,exp_le_exp]
    push_cast
    linarith [mul_le_mul_of_nonneg_right hr hn]
  have ht' := err_pos η N
  have hf := factor_one 1
  apply (mul_le_mul_of_nonneg_right ht (by positivity)).trans
  rw [← mul_pow,← mul_assoc,← mul_pow,mul_div_cancel₀ _ ht'.ne']

theorem box_cost (hn : 0 ≤ N) (hr : 0 < r) (hC : 1 ≤ C) (hk : k ≤ q) :
    exp k*(C*factor r^k+
      C*err r N*((2/err (resolution r q) N)^18*factor 1)^k) ≤ boxCost q C r := by
  have he := resolution_pos hr q
  have h₁ := factor_one 1
  have h₂ := factor_one r
  have h₃ := err_pos (resolution r q) N
  have h₄ := err_pos r N
  rw [mul_assoc C (err _ _)]
  exact mul_le_mul (exp_le_exp.mpr (by exact_mod_cast hk)) (add_le_add
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h₂ hk) (by linarith))
    (mul_le_mul_of_nonneg_left (axis_error hn he (room hr q) hk) (by linarith)))
    (by positivity) (exp_pos _).le

theorem box_control (hA : A.card ≤ q) (hr : 0 < r) (hC : 1 ≤ C)
    {f : Col m.n → ℝ} (hf : Integrable f (m.law.cols m.n)) (hf' : ∀ X, 0 ≤ f X)
    (H : ∀ S ⊆ A, Control m W S (fun X => (f X:ℂ)) r C (C*err r m.N))
    (y t : Fin m.n → ℝ) (ht : ∀ i ∈ A, 0 ≤ t i) :
    (∫ X in projBox m W A y t, f X ∂m.law.cols m.n) ≤
      boxCost q C r*(widths A t+err (resolution r q) m.N) := by
  let ε := err (resolution r q) m.N
  have he : 0 < ε := err_pos _ _
  have he' : ε ≤ 1 := err_le_one (resolution_pos hr q).le m.positive.le
  obtain ⟨S,u,hs,hu,hut,hw⟩ := clip ht he he'
  have hd : 1 ≤ 2/ε := (one_le_div he).mpr (by linarith)
  obtain ⟨hi,h⟩ := (H S hs).bell_bound hr hd hu y
  let E := projBox m W A y t
  have hm := projBox_measurable m W A y t
  rw [← integral_indicator hm]
  apply le_trans (integral_mono (hf.indicator hm) (hi.const_mul (exp S.card)) ?_)
  · rw [integral_const_mul]
    apply (mul_le_mul_of_nonneg_left h (exp_pos _).le).trans
    rw [← mul_assoc]
    have hh := box_cost m.positive.le hr hC ((card_le_card hs).trans hA)
    exact mul_le_mul hh hw (prod_nonneg fun i hi => inv_nonneg.mpr (zero_le_one.trans (hu i hi).1))
      (boxCost_pos q (by linarith) _).le
  intro X
  by_cases hx : X ∈ E
  · rw [Set.indicator_of_mem hx]
    have he₁ := bell_lower hs hu hut hx
    linarith [mul_le_mul_of_nonneg_left he₁ (hf' X)]
  rw [Set.indicator_of_notMem hx]
  exact mul_nonneg (exp_pos _).le (mul_nonneg (hf' X) (bell_pos _ _ _ _ _ _).le)
end TwoPoint.Uniform.Fresnel
