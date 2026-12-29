import TwoPoint.HigherSteps

/-! Finite weighted sums of exceptional events. Their measurable
envelopes have the same probability, with no measurability hypothesis
on the initial events. -/
noncomputable section
open Real MeasureTheory Finset
namespace TwoPoint
variable {c v : ℝ}

theorem step_decay (hc : 0 < c) (hv : 0 < v) (h : 4/c ≤ v) (k : ℕ) :
    2^k * err c (stepHeight v k) ≤ err c v * (1/2:ℝ)^k := by
  have hh := (div_le_iff₀ hc).mp h
  have hl : 2*exp (-(c*v)) ≤ 1/2 := by
    rw [exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
    linarith [add_one_le_exp (c*v)]
  have he : err c (stepHeight v k) ≤ err c v * exp (-(c*v))^k := by
    have hu := dyadic_error (mul_pos hc hv) le_rfl k
    unfold stepHeight err
    unfold err at hu
    convert hu using 1 <;> ring_nf
  apply (mul_le_mul_of_nonneg_left he (by positivity : (0:ℝ) ≤ 2^k)).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) hl k) (err_pos c v).le)
  rw [mul_pow]
  exact le_of_eq (by ring)

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
  (E : ℕ → Set Ω) (J : ℕ)

def exceptionalMass (ω : Ω) :=
  ∑ k ∈ range (J+1), 2^k * (toMeasurable μ (E k)).indicator (1 : Ω → ℝ) ω

theorem exceptionalMass_nonneg (ω : Ω) : 0 ≤ exceptionalMass μ E J ω :=
  sum_nonneg fun _ _ => mul_nonneg (by positivity) (Set.indicator_nonneg (fun _ _ => zero_le_one) _)

theorem exceptionalMass_lower {k : ℕ} {ω : Ω} (hk : k ≤ J) (hw : ω ∈ E k) :
    2^k ≤ exceptionalMass μ E J ω := by
  unfold exceptionalMass
  apply le_trans _ (single_le_sum (f := fun l => (2:ℝ)^l *
    (toMeasurable μ (E l)).indicator (1 : Ω → ℝ) ω)
    (fun _ _ => mul_nonneg (by positivity) (Set.indicator_nonneg (fun _ _ => zero_le_one) _))
    (mem_range.mpr (Nat.lt_succ_of_le hk)))
  rw [Set.indicator_of_mem (subset_toMeasurable μ (E k) hw),Pi.one_apply,mul_one]

variable [IsProbabilityMeasure μ]

theorem exceptionalMass_integrable : Integrable (exceptionalMass μ E J) μ :=
  integrable_finsetSum _ fun k _ =>
    ((integrable_const (1:ℝ)).indicator (measurableSet_toMeasurable μ (E k))).const_mul _

theorem exceptionalMass_integral (hc : 0 < c) (hv : 0 < v) (h : 4/c ≤ v)
    (hp : ∀ k ≤ J, μ.real (E k) ≤ 6*err c (stepHeight v k)) :
    ∫ ω, exceptionalMass μ E J ω ∂μ ≤ 12*err c v := by
  unfold exceptionalMass
  have hi (k : ℕ) : Integrable (fun ω => (2:ℝ)^k *
      (toMeasurable μ (E k)).indicator (1 : Ω → ℝ) ω) μ :=
    ((integrable_const (1:ℝ)).indicator (measurableSet_toMeasurable μ (E k))).const_mul _
  rw [integral_finsetSum _ fun k _ => hi k]
  have hg : (∑ k ∈ range (J+1), (1/2:ℝ)^k) ≤ 2 := by
    simpa using (show (∑ k ∈ Ico 0 (J+1), (1/2:ℝ)^k) ≤ 2 by
      apply (geom_sum_Ico_le_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).trans
      norm_num)
  have he := err_pos c v
  apply le_trans (b := 6*err c v * ∑ k ∈ range (J+1), (1/2:ℝ)^k) _ (by nlinarith)
  rw [mul_sum]
  apply sum_le_sum
  intro k hk
  rw [integral_const_mul,integral_indicator_one (measurableSet_toMeasurable μ (E k)),
    Measure.real_def,measure_toMeasurable]
  apply (mul_le_mul_of_nonneg_left (hp k (Nat.le_of_lt_succ (mem_range.mp hk)))
    (by positivity : (0:ℝ) ≤ 2^k)).trans
  linarith [step_decay hc hv h k]
end TwoPoint
