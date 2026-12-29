import TwoPoint.TailPartition

/-! Sum the contributions of all bounded cells under (7.1). -/
noncomputable section
open MeasureTheory Real Filter Finset
namespace TwoPoint.Truncation
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {p A C P Q d α β δ E : ℝ} {W : Ω → ENNReal} {Z F : Ω → ℝ}

def logarithmic (μ : Measure Ω) (W : Ω → ENNReal) (C Q α E : ℝ) :=
  ∀ u : ℝ, 1 ≤ u → μ.real (above W u) ≤ C*(1+log u)*(Q*u^(-α)+E)

theorem cell_bound (hC : 1 ≤ C) (hQ : 1 ≤ Q) (hE : 0 ≤ E)
    (h : logarithmic μ W C Q α E) (i : ℕ) :
    μ.real (cell W i) ≤ C*(i+1 : ℝ)*(Q*err α i+E) := by
  by_cases hi : i = 0
  · subst i
    simp only [Nat.cast_zero,zero_add,mul_one,err,mul_zero,exp_zero]
    exact measureReal_le_one.trans (one_le_mul_of_one_le_of_one_le hC (by linarith))
  have hh := h (exp i) (one_le_exp (by positivity))
  rw [log_exp,← exp_mul,add_comm 1,mul_comm (i:ℝ) (-α)] at hh
  exact (measureReal_mono (fun _ hw => hw.1.resolve_left hi) (measure_ne_top _ _)).trans hh

theorem sum_bound (n : ℕ) (hp : 1 < p) (hz : ∀ ω, 0 ≤ Z ω)
    (hm : MemLp Z (ENNReal.ofReal p) μ) (hA : 1 ≤ A)
    (hnorm : (∫ ω, (Z ω)^p ∂μ)^(1/p) ≤ A) (hw : Measurable W)
    (hf : Integrable F μ) (hn : ∀ ω, 0 ≤ F ω) (hu : ∀ ω, F ω ≤ 1)
    (hd : 0 ≤ d) (hP : 1 ≤ P) (hQ : 1 ≤ Q) (hC : 1 ≤ C) (hE : 0 ≤ E)
    (hb : 0 < β) (hb' : β ≤ 1) (hδ : 0 < δ) (hgap : δ ≤ α*(1-p⁻¹)-7/8*β)
    (htail : logarithmic μ W C Q α E)
    (h : ∀ i : ℕ, ∀ ω ∈ cell W i, F ω ≤ d*P^6*exp (7/8*i)*Z ω) :
    (∫ ω, F ω ∂μ) ≤ μ.real (above W (exp n)) +
      (A*(2*C)*(Q*P^6*d^β)*(∑' i, lapCost δ i) + A*(2*C)*(n+1 : ℝ)^2*E) := by
  have hq : 0 < 1-p⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hp)
  have hq' : 1-p⁻¹ ≤ 1 := sub_le_self _ (inv_nonneg.mpr (by linarith))
  have hA0 : 0 < A := by linarith
  have hC0 : 0 < C := by linarith
  have hQ0 : 0 < Q := by linarith
  apply (split n hw hf hn hu).trans
  apply add_le_add le_rfl
  let M := A*(2*C)*(Q*P^6*d^β)
  let R := A*(2*C)*(n+1 : ℝ)*E
  have hh (i : ℕ) (hi : i ∈ range (n+1)) :
      (∫ ω in cell W i, F ω ∂μ) ≤ M*lapCost δ i + R := by
    apply (cell_integral hp hz hm hA hnorm hw hf hu hd i (h i)).trans
    have he := tail_cell measureReal_nonneg measureReal_le_one hP hQ hd hC hE
      (Nat.cast_nonneg i) hq hq' hb hb' hgap (cell_bound hC hQ hE htail i)
    apply (mul_le_mul_of_nonneg_left he hA0.le).trans
    rw [mul_add]
    apply add_le_add
    · unfold M lapCost err
      exact le_of_eq (by ring)
    · have hl : (i:ℝ) ≤ n := by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hi)
      unfold R
      rw [← mul_assoc,← mul_assoc]
      gcongr
  apply (sum_le_sum hh).trans
  rw [sum_add_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
  apply add_le_add
  · exact mul_le_mul_of_nonneg_left ((lap_summable hδ).sum_le_tsum _
      (fun i _ => by unfold lapCost; positivity)) (by unfold M; positivity)
  · unfold R
    exact le_of_eq (by ring)

end TwoPoint.Truncation
