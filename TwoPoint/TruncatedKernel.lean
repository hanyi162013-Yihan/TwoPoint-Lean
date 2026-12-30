import TwoPoint.UpperCounts
/-! A pole contributes exactly one to K*. Scaling a minor using the
full dimension can only decrease the rescaled Poisson majorant. -/
noncomputable section
open Real MeasureTheory Finset
namespace TwoPoint.Uniform
variable {B N : ℝ} (s : Sample B)

theorem truncated_le {t d : ℝ} (h : |d| ≤ |t|) : truncated t ≤ 2*poisson 1 d := by
  have h₁ : d^2 ≤ t^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h 2
  unfold truncated poisson
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith [le_max_left (1:ℝ) (t^2),le_max_right (1:ℝ) (t^2)]

theorem kernel_bound (hN : s.N ≤ N) (ω : s.Ω) (x : ℝ) (i : Fin s.n) :
    truncated (√N*s.ev ω i-x) ≤
      2*poisson 1 (s.levels ω √s.N (√s.N/√N*x) i) := by
  have hn := sqrt_pos.mpr (s.positive.trans_le hN)
  apply truncated_le
  have he : s.levels ω √s.N (√s.N/√N*x) i =
      √s.N/√N*(√N*s.ev ω i-x) := by
    unfold Sample.levels
    rw [mul_sub,← mul_assoc,div_mul_cancel₀ _ hn.ne']
  rw [he,abs_mul,abs_of_nonneg (by positivity : 0 ≤ √s.N/√N)]
  exact mul_le_of_le_one_left (abs_nonneg _) ((div_le_one hn).mpr (sqrt_le_sqrt hN))

theorem kStar_poisson (hN : s.N ≤ N) (ω : s.Ω) (x y : ℝ) :
    kStar s N x y ω ≤ 2+2*(s.stieltjes ω (√s.N/√N*x) 1).im +
      2*(s.stieltjes ω (√s.N/√N*y) 1).im := by
  rw [kStar,Sample.stieltjes,Sample.stieltjes,transform_im,transform_im,
    add_assoc,mul_sum,mul_sum,← sum_add_distrib]
  apply add_le_add le_rfl
  exact sum_le_sum fun i _ => (min_le_right _ _).trans
    (add_le_add (kernel_bound s hN ω x i) (kernel_bound s hN ω y i))

theorem kStar_tail (B : ℝ) :
    ∃ C c : ℝ, 1 ≤ C ∧ 0 < c ∧ ∀ (s : Sample B) (N x y u : ℝ), s.N ≤ N → 0 ≤ u →
    s.μ.real {ω | u ≤ kStar s N x y ω} ≤ C*err c u := by
  obtain ⟨C,c,hC,hc,H⟩ := poisson_tail B
  let a := c/8
  have ha : 0 < a := by unfold a; positivity
  let D := max (C+C) (err a 4)⁻¹
  have hD : C+C ≤ D := le_max_left _ _
  refine ⟨D,a,by linarith,ha,?_⟩
  intro s N x y u hN hu
  rcases le_total u 4 with h|h
  · have he : err a 4 ≤ err a u := exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left h (by linarith))
    exact measureReal_le_one.trans ((inv_mul_cancel₀ (err_pos a 4).ne').symm.le.trans
      (mul_le_mul (le_max_right _ _) he (err_pos _ _).le (by linarith)))
  have he : err a u = err c (u/8) := by unfold err a; congr 1; ring
  rw [he]
  apply le_trans _ (mul_le_mul_of_nonneg_right hD (err_pos _ _).le)
  rw [add_mul]
  apply le_trans _ ((measureReal_union_le _ _).trans (add_le_add
    (H s (√s.N/√N*x) (u/8) (by positivity)) (H s (√s.N/√N*y) (u/8) (by positivity))))
  apply measureReal_mono _ (measure_ne_top _ _)
  intro ω hw
  simp only [Set.mem_union,Set.mem_ofPred_eq]
  by_contra! h'
  linarith [kStar_poisson s hN ω x y,show u ≤ kStar s N x y ω from hw]
end TwoPoint.Uniform
