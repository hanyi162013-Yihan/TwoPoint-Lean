import TwoPoint.Model

/-! §5.4. A scalar majorant gives the exponential weight of (5.15)
directly. No assumption of independence between the widths and the
quadratic forms is made. -/
noncomputable section
open MeasureTheory Real Filter Finset
namespace TwoPoint

def tilt (x : ℝ) := exp x + exp (-x)

theorem exp_dominates_sq {z : ℝ} (hz : 0 ≤ z) : z^2 ≤ 4*exp z := by
  have h : z/2 ≤ exp (z/2) := by linarith [Real.add_one_le_exp (z/2)]
  have hs := pow_le_pow_left₀ (by positivity) h 2
  rw [sq (exp _),← exp_add,add_halves] at hs
  linarith

theorem width_scalar {t : ℝ} (ht : 1 ≤ t) (x : ℝ) :
    x^2 ≤ t^2-t+(6*exp 1*exp (-t))*t*tilt x := by
  have ht0 : 0 ≤ t := by linarith
  have he : exp |x| ≤ tilt x := by
    unfold tilt
    rcases le_total 0 x with h|h
    · rw [abs_of_nonneg h]
      exact le_add_of_nonneg_right (exp_pos _).le
    · rw [abs_of_nonpos h]
      exact le_add_of_nonneg_left (exp_pos _).le
  have hx := abs_nonneg x
  by_cases h : |x| ≤ t-1
  · apply le_add_of_le_of_nonneg _ (mul_nonneg (by positivity) ((exp_pos _).le.trans he))
    nlinarith [sq_abs x]
  let z := |x|-(t-1)
  have hz : 0 ≤ z := by unfold z; linarith
  have h₁ : z ≤ exp z := by linarith [add_one_le_exp z]
  have h₂ := exp_dominates_sq hz
  have h₃ : exp z ≤ exp 1*exp (-t)*tilt x := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ exp 1*exp (-t)))
    rw [← exp_add,← exp_add]
    unfold z
    exact exp_le_exp.mpr (by linarith)
  have h₄ : x^2 = (z+(t-1))^2 := by unfold z; rw [sub_add_cancel,sq_abs]
  rw [h₄]
  linarith [mul_le_mul_of_nonneg_left h₁ ht0, mul_le_mul_of_nonneg_left h₃ ht0,
    le_mul_of_one_le_left (exp_pos z).le ht]

theorem weighted_width {ι : Type*} [Fintype ι] (p x : ι → ℝ) {t : ℝ}
    (hp : ∀ i, 0 ≤ p i) (hm : ∑ i, p i ≤ 1) (ht : 1 ≤ t)
    (hw : t^2 ≤ ∑ i, p i*(x i)^2) :
    1 ≤ (6*exp 1*exp (-t))*(∑ i, p i*tilt (x i)) := by
  have h := sum_le_sum (s := univ) fun i _ =>
    mul_le_mul_of_nonneg_left (width_scalar ht (x i)) (hp i)
  let C := 6*exp 1*exp (-t)
  have h' : t^2 ≤ (∑ i, p i)*(t^2-t)+C*t*(∑ i, p i*tilt (x i)) := by
    apply (hw.trans h).trans
    rw [sum_mul,mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro i _
    unfold C
    exact le_of_eq (by ring)
  apply le_of_mul_le_mul_left _ (by linarith : 0 < t)
  change t*1 ≤ t*(C*_)
  linarith [mul_le_of_le_one_left (by nlinarith : 0 ≤ t^2-t) hm]

theorem weighted_piece {Ω ι : Type*} [Fintype ι] [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (p : ι → ℝ) (X : ι → Ω → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hm : ∑ i, p i ≤ 1) {t M : ℝ} (ht : 1 ≤ t) (hM : 0 ≤ M)
    {S D : Set Ω} (hs : MeasurableSet S) (hd : MeasurableSet D) (hsd : S ⊆ D)
    (hw : ∀ ω ∈ S, t^2 ≤ ∑ i, p i*(X i ω)^2)
    (hi : ∀ i, Integrable (fun ω => tilt (X i ω)) μ)
    (h : ∀ i, (∫ ω in D, tilt (X i ω) ∂μ) ≤ M) :
    μ.real S ≤ 6*exp 1*exp (-t)*M := by
  let g := fun i => D.indicator (fun ω => tilt (X i ω))
  have hg : ∀ i, Integrable (g i) μ := fun i => (hi i).indicator hd
  have ha := integrable_finsetSum univ fun i _ => (hg i).const_mul (p i)
  let C := 6*exp 1*exp (-t)
  have hc : 0 ≤ C := by unfold C; positivity
  rw [← integral_indicator_one (μ := μ) hs]
  apply (integral_mono ((integrable_const _).indicator hs) (ha.const_mul C) ?_).trans
  · rw [integral_const_mul,integral_finsetSum _ (fun i _ => (hg i).const_mul (p i))]
    apply mul_le_mul_of_nonneg_left _ hc
    apply le_trans _ (mul_le_of_le_one_left hM hm)
    rw [sum_mul]
    refine sum_le_sum fun i _ => ?_
    unfold g
    rw [integral_const_mul, integral_indicator hd]
    exact mul_le_mul_of_nonneg_left (h i) (hp i)
  · intro ω
    dsimp only
    by_cases hw' : ω ∈ S
    · simp only [g,Set.indicator_of_mem hw', Set.indicator_of_mem (hsd hw')]
      exact weighted_width p (fun i => X i ω) hp hm ht (hw ω hw')
    · rw [Set.indicator_of_notMem hw']
      apply mul_nonneg hc
      exact sum_nonneg fun i _ => mul_nonneg (hp i)
        (Set.indicator_nonneg (fun _ _ => add_nonneg (exp_pos _).le (exp_pos _).le) _)

theorem union_series {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {f : ℕ → ℝ} (hf : Summable f) (S : ℕ → Set Ω)
    (h : ∀ i, μ.real (S i) ≤ f i) : μ.real (⋃ i, S i) ≤ ∑' i, f i := by
  have h0 : ∀ i, 0 ≤ f i := fun i => measureReal_nonneg.trans (h i)
  apply ENNReal.toReal_le_of_le_ofReal (tsum_nonneg h0)
  rw [ENNReal.ofReal_tsum_of_nonneg h0 hf]
  apply (measure_iUnion_le S).trans
  exact ENNReal.tsum_le_tsum fun i =>
    (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (h0 i)).mpr (h i)

theorem width_summable (r : ℕ) :
    Summable (fun n : ℕ => (1+(n:ℝ)^r)*exp (-(n:ℝ))) := by
  have he : exp (-1) < 1 := exp_lt_one_iff.mpr (by norm_num)
  have hn : ‖exp (-1)‖ < 1 := by rw [Real.norm_of_nonneg (exp_pos _).le]; exact he
  have h := (summable_geometric_of_lt_one (exp_pos _).le he).add
    (summable_pow_mul_geometric_of_norm_lt_one r hn)
  exact h.congr (by intro n; simp only [← exp_nat_mul,mul_neg_one]; ring)

end TwoPoint
