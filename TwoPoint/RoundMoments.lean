import TwoPoint.RoundLaw

/-! Uniform first and second moment controls for linear functions of
the error in stochastic rounding. -/
noncomputable section
open MeasureTheory Real Finset Filter
namespace TwoPoint.Rounding
variable {ι : Type*} [Fintype ι] (z u : ι → ℝ)

theorem linear_upper {r : ℝ} (hr : 0 ≤ r) (hu : ∑ i, u i^2 ≤ 1) :
    (law z).real {b | 21*√r ≤ linear z u b} ≤ err 20 r := by
  have hi : Integrable (fun b => exp (√r * linear z u b)) (law z) := Integrable.of_finite
  have hm := mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun _ => (exp_pos _).le) hi (exp (√r*(21*√r)))
  apply le_of_mul_le_mul_left _ (exp_pos (√r*(21*√r)))
  apply le_trans _ (hm.trans ((linear_mgf z u _).trans ?_))
  · apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
    exact measureReal_mono (fun b hb => exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left hb (sqrt_nonneg _))) (measure_ne_top _ _)
  · rw [err,← exp_add,exp_le_exp,mul_left_comm,Real.mul_self_sqrt hr,sq_sqrt hr]
    nlinarith

theorem linear_tail {r : ℝ} (hr : 0 ≤ r) (hu : ∑ i, u i^2 ≤ 1) :
    (law z).real {b | 21*√r ≤ |linear z u b|} ≤ 2*err 20 r := by
  have hs : {b | 21*√r ≤ |linear z u b|} ⊆
      {b | 21*√r ≤ linear z u b} ∪ {b | 21*√r ≤ linear z (-u) b} := by
    intro b hb
    change 21*√r ≤ |linear z u b| at hb
    rcases le_abs.mp hb with h|h
    · exact Or.inl h
    · right
      simpa [linear] using h
  apply (measureReal_mono hs (measure_ne_top _ _)).trans
  apply (measureReal_union_le _ _).trans
  rw [two_mul]
  exact add_le_add (linear_upper z u hr hu) (linear_upper z (-u) hr (by simpa using hu))

private theorem exp_square (x : ℝ) : x^2 ≤ 4*(exp x + exp (-x)) := by
  have h (t : ℝ) (ht : 0 ≤ t) : t^2 ≤ 4*exp t := by
    have he := add_one_le_exp (t/2)
    have hs : exp (t/2)^2 = exp t := by rw [sq,← exp_add,add_halves]
    nlinarith [exp_pos (t/2)]
  rcases le_total 0 x with hx|hx
  · linarith [h x hx,exp_pos (-x)]
  · linarith [h (-x) (by linarith),exp_pos x]

theorem linear_second :
    (∫ b, (linear z u b)^2 ∂law z) ≤ 24*∑ i, u i^2 := by
  let S := ∑ i, u i^2
  have hs : 0 ≤ S := sum_nonneg fun _ _ => sq_nonneg _
  rcases hs.eq_or_lt with h|h
  · have hu : u = 0 := by
      funext i
      exact sq_eq_zero_iff.mp ((sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp
        h.symm i (mem_univ _))
    simp [hu,linear]
  let t := (√S)⁻¹
  have ht : t^2*S = 1 := by
    rw [show t = _ from rfl,inv_pow,sq_sqrt hs,inv_mul_cancel₀ h.ne']
  have h₁ : (∫ b, exp (t*linear z u b) ∂law z) ≤ 3 := by
    apply (linear_mgf _ _ _).trans
    apply le_trans _ (exp_one_lt_d9.le.trans (by norm_num : (2.7182818286:ℝ) ≤ 3))
    exact exp_le_exp.mpr (by unfold S at ht; linarith)
  have h₂ : (∫ b, exp (-t*linear z u b) ∂law z) ≤ 3 := by
    apply (linear_mgf _ _ _).trans
    apply le_trans _ (exp_one_lt_d9.le.trans (by norm_num : (2.7182818286:ℝ) ≤ 3))
    exact exp_le_exp.mpr (by unfold S at ht; linarith)
  have hm (b) : (linear z u b)^2 ≤ (4*S)*(exp (t*linear z u b)+exp (-t*linear z u b)) := by
    have hh := mul_le_mul_of_nonneg_left (exp_square (t*linear z u b)) hs
    rw [mul_pow,← mul_assoc,mul_comm S,ht,one_mul] at hh
    rw [neg_mul]
    linarith
  apply (integral_mono Integrable.of_finite Integrable.of_finite hm (μ := law z)).trans
  rw [integral_const_mul,integral_add Integrable.of_finite Integrable.of_finite]
  exact (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (by positivity : 0 ≤ 4*S)).trans_eq
    (by change 4*S*(3+3) = 24*S; ring)
end TwoPoint.Rounding
