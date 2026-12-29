import TwoPoint.TruncatedPrice

/-! Lemma 7.1 with uniform constants for any fixed exponent gap.
The moment hypothesis only uses one order. -/
noncomputable section
open MeasureTheory Real Filter
namespace TwoPoint.Truncation
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

def coarse (μ : Measure Ω) (W : Ω → ENNReal) (C m a α c : ℝ) :=
  ∀ u : ℝ, 1 ≤ u → μ.real (above W u) ≤ C*(m^a*u^(-α)+err c m)

theorem lemma71 {A C c c₀ a₀ α₀ δ : ℝ} (hA : 1 ≤ A) (hC : 1 ≤ C)
    (hc : 0 < c) (hc₀ : 0 < c₀) (ha₀ : 0 < α₀) (hδ : 0 < δ) :
    ∃ U b : ℝ, 1 ≤ U ∧ 0 < b ∧ ∀ (μ : Measure Ω) [IsProbabilityMeasure μ]
    (n : ℕ) (W : Ω → ENNReal) (L : Ω → ℝ) (P a α β d : ℝ),
    1 ≤ P → 0 ≤ a → α ≤ 1 → 0 < β → β ≤ 1 → δ ≤ α-7/8*β → 0 < d →
    Measurable W → Measurable L →
    MemLp (fun ω => L ω^6) (ENNReal.ofReal (δ/2)⁻¹) μ →
    (∫ ω, (L ω^6)^((δ/2)⁻¹) ∂μ)^(1/((δ/2)⁻¹)) ≤ A →
    logarithmic μ W C (P^a) α (err c n) → coarse μ W C n a₀ α₀ c₀ →
    (∫ ω, price C d P (L ω) (W ω) ∂μ) ≤ U*P^(a+6)*d^β + U*err b n := by
  let b := min c₀ (min (α₀/2) (c/2))
  have hb : 0 < b := by unfold b; positivity
  have hb₁ : b < α₀ := (min_le_of_right_le (min_le_left _ _)).trans_lt (by linarith)
  have hb₂ : b < c := (min_le_of_right_le (min_le_right _ _)).trans_lt (by linarith)
  obtain ⟨N,hN⟩ := eventually_atTop.1
    ((absorb a₀ hb₁).and ((absorb 2 hb₂).and (eventually_ge_atTop (1:ℝ))))
  let U := max (exp (b*N)) (max (priceFactor A C δ) (2*C+A*(2*C)*4))
  have h₁ : 2*C+A*(2*C)*4 ≤ U := le_max_of_le_right (le_max_right _ _)
  have h₂ : priceFactor A C δ ≤ U := le_max_of_le_right (le_max_left _ _)
  have hA' : 0 < A := by linarith
  have hC' : 0 < C := by linarith
  have hU : 1 ≤ U := by linarith [show 0 < A*(2*C)*4 by positivity]
  refine ⟨U,b,hU,hb,?_⟩
  intro ν hν n W L P a α β d hP ha hα hβ hβ' hg hd hw hl hm hn ht hh
  have hQ := one_le_rpow hP ha
  have hP' : 0 < P := by linarith
  have hU' : 0 < U := by linarith
  by_cases h : N ≤ (n:ℝ)
  · obtain ⟨h₃,h₄,h₅⟩ := hN n h
    rw [rpow_two] at h₄
    have he : ν.real (above W (exp n)) ≤ 2*C*err b n := by
      have he' := hh (exp n) (one_le_exp (by positivity))
      rw [← exp_mul,mul_comm (n:ℝ) (-α₀)] at he'
      apply he'.trans
      have h₆ := err_mono (show b ≤ c₀ from min_le_left _ _) (Nat.cast_nonneg (α := ℝ) n)
      unfold err at h₃ h₆ ⊢
      nlinarith [mul_le_mul_of_nonneg_left (add_le_add h₃ h₆) hC'.le]
    have he' : ((n:ℝ)+1)^2*err c n ≤ 4*err b n := by
      have h₆ : ((n:ℝ)+1)^2 ≤ 4*(n:ℝ)^2 := by nlinarith
      linarith [mul_le_mul_of_nonneg_right h₆ (err_pos c n).le]
    apply (price_bound n hδ hA hC hQ hP (err_pos _ _).le hd.le hβ hβ' hα hg
      hw hl hm hn ht).trans
    have hpow : P^(a+6) = P^a*P^6 := by rw [rpow_add hP']; norm_num
    rw [hpow]
    have hmain := mul_le_mul_of_nonneg_right h₂ (show 0 ≤ P^a*P^6*d^β by positivity)
    linarith [mul_le_mul_of_nonneg_left he' (show 0 ≤ A*(2*C) by positivity),
      mul_le_mul_of_nonneg_right h₁ (err_pos b n).le]
  · have hle := integral_mono (price_integrable (μ := ν) hC'.le hd.le P hw hl)
      (integrable_const (1:ℝ)) (fun ω => price_le _ _ _ _ _)
    simp only [integral_const,probReal_univ,one_smul] at hle
    apply hle.trans
    apply le_add_of_nonneg_of_le (by positivity)
    apply le_trans _ (mul_le_mul_of_nonneg_right (show exp (b*N) ≤ U from le_max_left _ _)
      (err_pos b n).le)
    rw [err,← exp_add,one_le_exp_iff]
    nlinarith

end TwoPoint.Truncation
