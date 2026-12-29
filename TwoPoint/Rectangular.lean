import TwoPoint.Translation

/-! §11.3. Tensorize the row estimate, then pay for a deterministic
family of projection tests. The row spaces may be arbitrary probability
spaces. This formulation does not require the chosen test to be independent
of the random matrix. -/
noncomputable section
open MeasureTheory Real Finset Filter
namespace TwoPoint
variable {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

theorem row_product {l : ℕ} (f : Fin l → Ω → ℝ) (h : ∀ i x, 0 ≤ f i x)
    {b : ℝ} (hf : ∀ i, (∫ x, f i x ∂μ) ≤ b) :
    (∫ X : Fin l → Ω, ∏ i, f i (X i) ∂Measure.pi (fun _ => μ)) ≤ b^l := by
  rw [integral_fintype_prod_eq_prod f]
  apply (prod_le_prod₀ (s := univ) (f := fun i => ∫ x, f i x ∂μ) (g := fun _ => b)
    (fun i _ => integral_nonneg (h i)) (fun i _ => hf i)).trans
  simp

/-- Normalization W absorbs the row cost Cₚ tᵖ J. The net has
cardinality at most exp(c l k /4). The loss for a successful test
is no more than the same factor. -/
theorem rectangular {l : ℕ} {c k W : ℝ} (hW : 0 ≤ W) (N : Finset ι)
    (hN : (N.card:ℝ) ≤ exp (c*l*k/4)) (S : Set (Fin l → Ω))
    (R : Fin l → Ω → ℝ) (U : ι → Fin l → Ω → ℝ)
    (hU : ∀ j ∈ N, Integrable (fun X : Fin l → Ω =>
      ∏ i, exp (-(R i (X i))^2-(U j i (X i))^2)) (Measure.pi (fun _ => μ)))
    (detect : ∀ X ∈ S, ∃ j ∈ N, ∑ i, (U j i (X i))^2 ≤ c*l*k/4)
    (row : ∀ j ∈ N, ∀ i, (∫ x, exp (-(R i x)^2-(U j i x)^2) ∂μ) ≤ exp (-c*k)*W) :
    (∫ X, S.indicator (fun X => exp (-∑ i, (R i (X i))^2)) X
      ∂Measure.pi (fun _ => μ)) ≤ exp (-c*l*k/2)*W^l := by
  let f := fun j i x => exp (-(R i x)^2-(U j i x)^2)
  let g := fun j (X : Fin l → Ω) => ∏ i, f j i (X i)
  let m := Measure.pi (fun _ : Fin l => μ)
  have hg : ∀ j ∈ N, Integrable (g j) m := hU
  have gp : ∀ j X, 0 ≤ g j X := fun j X =>
    prod_nonneg fun _ _ => (exp_pos _).le
  have hm : ∀ j ∈ N, (∫ X, g j X ∂m) ≤ (exp (-c*k)*W)^l :=
    fun j hj => row_product μ (f j) (fun _ _ => (exp_pos _).le) (row j hj)
  let t := c*l*k/4
  have hi := (integrable_finsetSum N hg).const_mul (exp t)
  have hp : 0 ≤ᵐ[m] S.indicator (fun X => exp (-∑ i, (R i (X i))^2)) :=
    Eventually.of_forall fun X => Set.indicator_nonneg (fun _ _ => (exp_pos _).le) X
  apply (integral_mono_of_nonneg hp hi ?_).trans
  · rw [integral_const_mul,integral_finsetSum _ hg]
    apply (mul_le_mul_of_nonneg_left (sum_le_sum hm) (exp_pos _).le).trans
    rw [sum_const,nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hN (by positivity : 0 ≤ (exp (-c*k)*W)^l))
      (exp_pos _).le).trans ?_
    rw [mul_pow,← exp_nat_mul,← mul_assoc,← mul_assoc,← exp_add,← exp_add]
    unfold t
    exact le_of_eq (by congr 2; ring)
  · filter_upwards with X
    by_cases hx : X ∈ S
    · rw [Set.indicator_of_mem hx]
      obtain ⟨j,hj,hsmall⟩ := detect X hx
      apply le_trans _ (mul_le_mul_of_nonneg_left
        (single_le_sum (f := fun j => g j X) (fun i _ => gp i X) hj) (exp_pos t).le)
      unfold g f t
      rw [← Real.exp_sum,← exp_add, sum_sub_distrib,sum_neg_distrib]
      exact exp_le_exp.mpr (by linarith)
    · rw [Set.indicator_of_notMem hx]
      exact mul_nonneg (exp_pos _).le (sum_nonneg fun i _ => gp i X)

/-- Existence of a rounding with simultaneous control, from the two
failure-probability estimates in step 1. -/
theorem successful_rounding (A B : Set Ω)
    (hA : μ.real A ≤ 1/4) (hB : μ.real B ≤ 1/4) : ∃ ω, ω ∉ A ∧ ω ∉ B := by
  by_contra! h
  have hcov : Set.univ ⊆ A ∪ B := by
    intro ω _
    by_cases ha : ω ∈ A
    · exact Or.inl ha
    · exact Or.inr (h ω ha)
  have hh := (measureReal_mono hcov (measure_ne_top μ _)).trans (measureReal_union_le _ _)
  rw [probReal_univ] at hh
  linarith

end TwoPoint
