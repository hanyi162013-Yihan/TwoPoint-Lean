import TwoPoint.Model

/-! Uniform exponential bookkeeping, including finite dimensions,
zero radii and polynomial losses. -/
noncomputable section
open Filter Real
namespace TwoPoint

theorem err_le_one {c n : ℝ} (hc : 0 ≤ c) (hn : 0 ≤ n) : err c n ≤ 1 :=
  exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc) hn)

theorem err_power (c n a : ℝ) : (err c n)^a = err (c*a) n := by
  unfold err
  rw [← Real.exp_mul]
  congr 1
  ring

theorem err_div (c d n : ℝ) : err c n / err d n = err (c-d) n := by
  unfold err
  rw [← Real.exp_sub]
  congr 1
  ring

theorem absorb {c d : ℝ} (p : ℝ) (hd : d < c) :
    ∀ᶠ n : ℝ in atTop, n^p * err c n ≤ err d n := by
  filter_upwards [(tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero p (c-d)
    (sub_pos.mpr hd)).eventually (gt_mem_nhds zero_lt_one)] with n hn
  rw [← div_le_one (err_pos d n), mul_div_assoc, err_div]
  exact le_of_lt hn

/-- This helper works even when the original estimates are only given
for sufficiently large dimensions. -/
theorem bound_large {B : ℝ} {Q : Sample B → ℝ → ℝ → Prop} {C c : ℝ}
    (hC : 1 ≤ C) (hc : 0 < c)
    (basic : ∀ s p x, Q s p x → p ≤ 1 ∧ 0 ≤ x)
    (big : ∀ᶠ n : ℝ in atTop, ∀ (s : Sample B), s.N = n →
      ∀ p x, Q s p x → p ≤ C * (x + err c n)) : Bound B Q := by
  obtain ⟨M,hM⟩ := eventually_atTop.1 big
  refine ⟨max C (err c M)⁻¹, hC.trans (le_max_left _ _), c, hc, ?_⟩
  intro s p x h
  obtain ⟨hp,hx⟩ := basic s p x h
  rcases le_total M s.N with hn|hn
  · exact (hM _ hn s rfl p x h).trans (mul_le_mul_of_nonneg_right
      (le_max_left _ _) (add_nonneg hx (err_pos _ _).le))
  · have he : err c M ≤ err c s.N := exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left hn (by linarith))
    calc
      _ ≤ 1 := hp
      _ = (err c M)⁻¹ * err c M := (inv_mul_cancel₀ (err_pos _ _).ne').symm
      _ ≤ _ := mul_le_mul (le_max_right _ _) (he.trans (le_add_of_nonneg_left hx))
        (err_pos _ _).le (by linarith [le_max_left C (err c M)⁻¹])

/-- A grid cost n²/u times an exponential error can be paid by
enlarging the target to u = max ε (exp (-cn/2)). -/
theorem cutoff {B : ℝ} {Q : Sample B → ℝ → ℝ → Prop} {C c a b : ℝ}
    (hC : 1 ≤ C) (hc : 0 < c) (ha : 0 ≤ a) (hb : 0 < b)
    (basic : ∀ s p x, Q s p x → p ≤ 1 ∧ ∃ ε : ℝ, 0 ≤ ε ∧ x = s.N^a * ε^b ∧
      (3 ≤ s.N → ∀ u : ℝ, 0 < u → u ≤ 1 → ε ≤ u →
        p ≤ C * (s.N^a * u^b + s.N^2/u * err c s.N))) : Bound B Q := by
  let d := min (c/4) (c/4*b)
  have hd : 0 < d := by unfold d; positivity
  have hC' : 0 ≤ C := by linarith
  refine bound_large (C := 2*C) (by linarith) hd ?_ ?_
  · intro s p x h
    obtain ⟨hp,ε,hε,rfl,_⟩ := basic s p x h
    have hn := s.positive
    exact ⟨hp,by positivity⟩
  have hd₁ : d < c/2*b := by
    have h := min_le_right (c/4) (c/4*b)
    unfold d
    nlinarith
  have hd₂ : d < c-c/2 := by
    unfold d
    linarith [min_le_left (c/4) (c/4*b)]
  filter_upwards [eventually_ge_atTop (3:ℝ), absorb a hd₁, absorb 2 hd₂] with n hn h₁ h₂
  rintro s rfl p x h
  obtain ⟨hp,ε,hε,rfl,hu⟩ := basic s p x h
  have hn' := s.positive
  have hx : 0 ≤ s.N^a * ε^b := by positivity
  have hd' := err_pos d s.N
  by_cases he : ε ≤ 1
  · let u := max ε (err (c/2) s.N)
    have hul : err (c/2) s.N ≤ u := le_max_right _ _
    have hu0 := (err_pos _ _).trans_le hul
    have hu1 : u ≤ 1 := max_le he (err_le_one (by linarith) hn'.le)
    have hm : s.N^a*u^b ≤ s.N^a*ε^b + err d s.N := by
      rcases le_total ε (err (c/2) s.N) with hl|hl
      · unfold u
        rw [max_eq_right hl, err_power]
        exact h₁.trans (le_add_of_nonneg_left hx)
      · unfold u
        rw [max_eq_left hl]
        exact le_add_of_nonneg_right hd'.le
    have hr : s.N^2/u * err c s.N ≤ err d s.N := by
      calc
        _ = s.N^2 * (err c s.N / u) := by ring
        _ ≤ s.N^2 * (err c s.N / err (c/2) s.N) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left
            (err_pos _ _).le (err_pos _ _) hul) (sq_nonneg _)
        _ ≤ _ := by rw [err_div]; norm_num at h₂; exact h₂
    apply (hu hn u hu0 hu1 (le_max_left _ _)).trans
    rw [mul_comm 2 C, mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith) hC'
  · exact hp.trans (one_le_mul_of_one_le_of_one_le (by linarith)
      (le_add_of_le_of_nonneg (one_le_mul_of_one_le_of_one_le
        (Real.one_le_rpow s.one ha) (Real.one_le_rpow (le_of_not_ge he) hb.le)) hd'.le))

end TwoPoint
