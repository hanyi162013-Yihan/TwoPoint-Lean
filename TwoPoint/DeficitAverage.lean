import TwoPoint.GaussianDeficit
import TwoPoint.RectangleBound

/-! Step 3 of Proposition 12.4. Average over the actual rectangle.
Domination by a finite sum avoids any selection of singular vectors. -/
noncomputable section
open MeasureTheory ProbabilityTheory Real Finset Filter
namespace TwoPoint
variable {B t M C s α N : ℝ} {l D p : ℕ}

def gaussianPenalty (r : ℕ) (N t : ℝ) (P : Fin l → Col D) :=
  ∫ Z, exp (-dualLoss P N t Z) ∂gaussianColumns r l

theorem gaussianPenalty_range (r : ℕ) (hN : 0 < N) (t : ℝ) (P : Fin l → Col D) :
    0 ≤ gaussianPenalty r N t P ∧ gaussianPenalty r N t P ≤ 1 := by
  refine ⟨integral_nonneg fun _ => (exp_pos _).le,?_⟩
  apply le_trans (b := ∫ _ : Fin r → Vec l, (1:ℝ) ∂gaussianColumns r l) _ (by simp)
  apply integral_mono_of_nonneg (Eventually.of_forall fun _ => (exp_pos _).le)
    (integrable_const _)
  filter_upwards with Z
  exact exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (by positivity)
    (sum_nonneg fun _ _ => sq_nonneg _)))

theorem rowLoss_nonneg (X : Fin D → Vec p) (Q : Fin l → Vec p) (t : ℝ) (P : Fin l → Col D) :
    0 ≤ rowLoss X Q t P := sum_nonneg fun _ _ => sq_nonneg _

set_option maxHeartbeats 700000 in
theorem RectangleControl.deficit_average (H : RectangleControl B C s α)
    (ν : EntryLaw B) (htall : (D:ℝ) ≤ α*l) (X : Fin D → Vec p) (Q : Fin l → Vec p)
    (hM : TorusBudget B X t M) (r : ℕ) (hN : 0 < N) (ht : 0 < t) (hl : N ≤ 2*l) :
    (∫ P, exp (-rowLoss X Q t P)*gaussianPenalty r N t P ∂LazyMatrix ν l D) ≤
      err 1 ((l:ℝ)*D) + ∑ k ∈ range (D+1),
        (√(1/s)*t)^(r*(D-k))*(exp (-(jointRate B)*l*k/2)*M^l) := by
  let μ := LazyMatrix ν l D
  let E := {P : Fin l → Col D | C*l*D < hsEnergy P}
  let f := fun P => exp (-rowLoss X Q t P)
  let a := fun k => (√(1/s)*t)^(r*(D-k))
  let g := fun k => (RectEvent C s l D k).indicator f
  have hf : Integrable f μ := rowLoss_integrable X Q t
  have hE : MeasurableSet E := measurableSet_lt measurable_const (hsEnergy_continuous _ _).measurable
  have hi : Integrable (E.indicator (1 : (Fin l → Col D) → ℝ)) μ :=
    (integrable_const _).indicator hE
  have hg (k : ℕ) : Integrable (fun P => a k * g k P) μ :=
    (hf.indicator (rectEvent_measurable _ _ _ _ _)).const_mul _
  have hp (k : ℕ) (P) : 0 ≤ a k * g k P :=
    mul_nonneg (by unfold a; positivity) (Set.indicator_nonneg (fun _ _ => (exp_pos _).le) _)
  apply (integral_mono_of_nonneg (Eventually.of_forall fun P =>
    mul_nonneg (exp_pos _).le (gaussianPenalty_range r hN t P).1)
    (hi.add (integrable_finsetSum (range (D+1)) fun k _ => hg k)) ?_).trans
  · simp only [Pi.add_apply]
    rw [integral_add hi (integrable_finsetSum _ fun k _ => hg k),
      integral_indicator_one hE,integral_finsetSum _ fun k _ => hg k]
    apply add_le_add (H.cutoff ν l D)
    refine sum_le_sum fun k hk => ?_
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (H.tested ν l D k p htall
      (Nat.le_of_lt_succ (mem_range.mp hk)) X Q t M hM) (by unfold a; positivity)
  · filter_upwards with P
    simp only [Pi.add_apply]
    by_cases he : P ∈ E
    · rw [Set.indicator_of_mem he,Pi.one_apply]
      apply le_trans _ (le_add_of_nonneg_right (sum_nonneg fun k _ => hp k P))
      exact (mul_le_of_le_one_right (exp_pos _).le (gaussianPenalty_range r hN t P).2).trans
        (exp_le_one_iff.mpr (neg_nonpos.mpr (rowLoss_nonneg _ _ _ _)))
    rw [Set.indicator_of_notMem he,zero_add]
    let k := (singularDeficit P s).card
    have hk : k ≤ D := (card_le_univ _).trans_eq (Fintype.card_fin _)
    have hm : P ∈ RectEvent C s l D k :=
      ⟨le_of_not_gt he,singular_frame P s le_rfl⟩
    apply le_trans _ (single_le_sum (fun j _ => hp j P) (mem_range.mpr (Nat.lt_succ_of_le hk)))
    unfold g
    rw [Set.indicator_of_mem hm,mul_comm]
    exact mul_le_mul_of_nonneg_right (gaussian_deficit P r H.positive.2.1 hN ht hl)
      (exp_pos _).le
end TwoPoint
