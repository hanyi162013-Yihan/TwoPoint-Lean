import TwoPoint.ProductShells
import TwoPoint.Averaging

/-! Lemma 7.2 under (7.4) and the two marginal estimates. The loss Q is
P^A from (7.4), enlarged to dominate the polynomial marginal cost. -/
noncomputable section
open MeasureTheory Real
namespace TwoPoint.Truncation
variable {Ω : Type*} {D H : Ω → ℝ} {C Q m a c α : ℝ}

def reciprocal (D : Ω → ℝ) (ω : Ω) : ENNReal := max 1 (ENNReal.ofReal (D ω))⁻¹

theorem reciprocal_sub {u : ℝ} (hu : 1 ≤ u) :
    above (reciprocal D) u ⊆ {ω | D ω ≤ u⁻¹} := by
  have hp : 0 < u := by linarith
  have h₁ : 1 ≤ ENNReal.ofReal u := by simpa using ENNReal.ofReal_le_ofReal hu
  intro ω h
  change ENNReal.ofReal u < max 1 (ENNReal.ofReal (D ω))⁻¹ at h
  have hh := (lt_max_iff.mp h).resolve_left (not_lt.mpr h₁)
  have he : ENNReal.ofReal (D ω) < ENNReal.ofReal (u⁻¹) := by
    rw [ENNReal.ofReal_inv_of_pos hp,← ENNReal.inv_lt_inv,inv_inv]
    exact hh
  exact ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp he).le

theorem slice_sub {i : ℕ} (hi : i ≠ 0) :
    slice (reciprocal D) i ⊆ {ω | D ω ≤ err 1 i} := by
  intro ω h
  have hh : D ω ≤ (exp i)⁻¹ :=
    reciprocal_sub (one_le_exp (by positivity)) (h.resolve_left hi)
  simpa [err,exp_neg] using hh

variable [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

def marginal (μ : Measure Ω) (D : Ω → ℝ) (C m a c : ℝ) :=
  ∀ t : ℝ, 0 < t → t ≤ 1 → μ.real {ω | D ω ≤ t} ≤ C*(m^a*t+err c m)

def joint (μ : Measure Ω) (D H : Ω → ℝ) (C Q α E : ℝ) :=
  ∀ t u : ℝ, 0 < t → t ≤ 1 → 0 < u → u ≤ 1 →
    μ.real {ω | D ω ≤ t ∧ H ω ≤ u} ≤ C*(Q*(t*u)^α+E)

theorem marginal_coarse (h : marginal μ D C m a c) :
    coarse μ (reciprocal D) C m a 1 c := by
  intro u hu
  rw [rpow_neg_one]
  exact (measureReal_mono (reciprocal_sub hu) (measure_ne_top _ _)).trans
    (h _ (inv_pos.mpr (by linarith)) (inv_le_one_of_one_le₀ hu))

theorem slice_bound (h : marginal μ D C m a c) (hc : 1 ≤ C) (hq : m^a ≤ Q)
    (hm : 0 ≤ m) (ha : α ≤ 1) {i : ℕ} (hi : i ≠ 0) :
    μ.real (slice (reciprocal D) i) ≤ C*(Q*err α i+err c m) := by
  apply (measureReal_mono (slice_sub hi) (measure_ne_top _ _)).trans
  apply (h _ (err_pos _ _) (err_index hi).le).trans
  have hp := Real.rpow_nonneg hm a
  exact mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul hq (err_mono ha (by positivity)) (err_pos _ _).le (hp.trans hq))
    le_rfl) (by linarith)

theorem lemma72 (hc : 1 ≤ C) (hm : 0 ≤ m) (hQ : 1 ≤ Q) (hq : m^a ≤ Q)
    (ha : 0 < α) (ha' : α ≤ 1)
    (hD : marginal μ D C m a c) (hH : marginal μ H C m a c)
    (h : joint μ D H C Q α (err c m)) :
    logarithmic μ (reciprocal D * reciprocal H) (C*exp 2) Q α (err c m) ∧
    coarse μ (reciprocal D * reciprocal H) (2*C) m a (1/2) c := by
  refine ⟨product_log (by linarith) (by linarith) ha.le ha' (err_pos _ _).le ?_,
    coarse_product (marginal_coarse hD) (marginal_coarse hH)⟩
  intro i j
  by_cases hi : i = 0
  · subst i
    by_cases hj : j = 0
    · subst j
      simp only [Nat.cast_zero,zero_add,show err α 0 = 1 by simp [err],mul_one]
      exact measureReal_le_one.trans (one_le_mul_of_one_le_of_one_le hc
        (hQ.trans (le_add_of_nonneg_right (err_pos _ _).le)))
    rw [Nat.cast_zero,zero_add]
    exact (measureReal_mono Set.inter_subset_right (measure_ne_top _ _)).trans
      (slice_bound hH hc hq hm ha' hj)
  by_cases hj : j = 0
  · subst j
    rw [Nat.cast_zero,add_zero]
    exact (measureReal_mono Set.inter_subset_left (measure_ne_top _ _)).trans
      (slice_bound hD hc hq hm ha' hi)
  have he : (err 1 i*err 1 j)^α = err α (i+j : ℝ) := by
    unfold err
    rw [← exp_add,← exp_mul]
    congr 1
    ring
  have hh := h _ _ (err_pos _ _) (err_index hi).le (err_pos _ _) (err_index hj).le
  rw [he] at hh
  apply le_trans _ hh
  exact measureReal_mono (fun _ hw => ⟨slice_sub hi hw.1,slice_sub hj hw.2⟩)
    (measure_ne_top _ _)

end TwoPoint.Truncation
