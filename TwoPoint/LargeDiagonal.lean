import TwoPoint.HigherSteps

/-! A finite dyadic alternative to integrating the tail in (4.5).
For each bad row a single exceptional event, possibly at a higher
height, pays for the entire size of that row. -/
noncomputable section
open Real MeasureTheory Finset
namespace TwoPoint
variable {B K r δ a v : ℝ} {J : ℕ}

theorem dyadic_index {u : ℝ} (h : u ≤ 2*(2:ℝ)^J) :
    ∃ k ≤ J, u ≤ 2*2^k ∧ (k = 0 ∨ 2^k < u) := by
  have he : ∃ k : ℕ, u ≤ 2*2^k := ⟨J,h⟩
  refine ⟨Nat.find he,Nat.find_min' he h,Nat.find_spec he,?_⟩
  by_cases hz : Nat.find he = 0
  · exact Or.inl hz
  right
  have hl := lt_of_not_ge (Nat.find_min he (show Nat.find he - 1 < Nat.find he by omega))
  rwa [show (2:ℝ)^Nat.find he = 2*2^(Nat.find he-1) by
    conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ Nat.find he),pow_succ,mul_comm]]

namespace Sample
variable (s : Sample B) (ω : s.Ω) (x : ℝ) (j : Fin s.n) (hj : 0 < (keep j).card)

theorem large_row (P : Interior K r δ a) (hv : 0 < v) (hJ : s.N ≤ stepHeight v J)
    (hp : s.past ω x r v J) (he : a < ‖s.rowError ω x j hj v‖) :
    ∃ k ≤ J, ω ∈ s.badRow x j hj 4 a (stepHeight v k) ∧
      r*‖s.diagGreen ω x v j‖ ≤ 2*2^k := by
  let D := ‖s.diagGreen ω x v j‖
  let Q := (s.minorQ ω x j hj v).im
  have hd : 0 ≤ D := norm_nonneg _
  have hq : 0 ≤ Q := s.minorQ_nonneg ω x j hj hv
  have hb : (v/s.N+Q)*D ≤ 1 := s.diag_bound ω x j hj hv
  have h₁ : v/s.N*D ≤ 1 := by nlinarith
  have h₂ : Q*D ≤ 1 := by nlinarith [mul_nonneg (div_pos hv s.positive).le hd]
  have hm : D ≤ 2^J := by
    rw [div_mul_eq_mul_div,div_le_iff₀ s.positive,one_mul] at h₁
    exact le_of_mul_le_mul_right ((mul_comm D v).le.trans (h₁.trans hJ)) hv
  have hr : r*D ≤ 2*2^J := mul_le_mul (by linarith [P.small]) hm hd (by norm_num)
  obtain ⟨k,hk,hu,hk'⟩ := dyadic_index hr
  refine ⟨k,hk,?_,hu⟩
  by_cases hk0 : k = 0
  · subst k
    rw [show stepHeight v 0 = v by simp [stepHeight]]
    exact ⟨(s.past_bounds ω x P hv hJ hp).1,he⟩
  have hk' := hk'.resolve_left hk0
  obtain ⟨hl,hh⟩ := hp k (Nat.pos_of_ne_zero hk0) hk
  refine ⟨by linarith,?_⟩
  have hu' : (s.minorQ ω x j hj (stepHeight v k)).im ≤ 2^k * Q := by
    have ht := s.minorQ_height ω x j hj hv (step_ge hv k)
    rwa [stepHeight,mul_div_cancel_right₀ _ hv.ne'] at ht
  have hc : 2^k * Q ≤ r := by
    have hr' := P.radius
    nlinarith [mul_le_mul_of_nonneg_right hk'.le hq,mul_le_mul_of_nonneg_left h₂ hr'.le]
  let e := s.rowError ω x j hj (stepHeight v k)
  have hi : a < -e.im := by
    unfold e
    rw [rowError_im]
    linarith [P.reserve,P.radius]
  exact hi.trans_le ((neg_le_abs _).trans (Complex.abs_im_le_norm _))

end Sample
end TwoPoint
