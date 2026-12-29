import TwoPoint.LinearTail

/-! Independent weighted squares. Only the fourth moment is used for
the lower tail, so no truncation is needed. -/
noncomputable section
open MeasureTheory Real Filter Finset
namespace TwoPoint

def squareRate (B : ℝ) := (1+128*B^4)⁻¹

theorem squareRate_pos (B : ℝ) : 0 < squareRate B := by unfold squareRate; positivity

theorem negative_exp_majorant {u : ℝ} (hu : 0 ≤ u) : exp (-u) ≤ 1-u+u^2 := by
  rw [Real.exp_neg]
  apply (one_div_le_one_div_of_le (by linarith : 0 < u+1) (add_one_le_exp u) |>.trans'
    (by simp : (exp u)⁻¹ ≤ 1/exp u)).trans
  rw [div_le_iff₀ (by linarith)]
  linarith [pow_nonneg hu 3]

variable {B : ℝ}

theorem EntryLaw.square_laplace (ν : EntryLaw B) {t : ℝ}
    (ht : 0 ≤ t) (ht' : t ≤ 2*squareRate B) :
    Integrable (fun x : ℝ => exp (-t*x^2)) ν.μ ∧
    (∫ x : ℝ, exp (-t*x^2) ∂ν.μ) ≤ exp (-(3/4)*t) := by
  have hi : Integrable (fun x : ℝ => exp (-t*x^2)) ν.μ := by
    apply (integrable_const (1:ℝ)).mono' (by fun_prop)
    exact Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (exp_pos _).le]
      exact exp_le_one_iff.mpr (by rw [neg_mul]; exact neg_nonpos.mpr (by positivity))
  obtain ⟨hi₄,h₄⟩ := ν.even_moment 2
  norm_num at hi₄ h₄
  have hi₂ : Integrable (fun x : ℝ => x^2) ν.μ := (ν.even_moment 1).1
  have htB : t*(2*B^2*2)^2 ≤ 1/4 := by
    unfold squareRate at ht'
    rw [← div_eq_mul_inv,le_div_iff₀ (by positivity)] at ht'
    linarith
  refine ⟨hi,?_⟩
  let F := fun x : ℝ => 1-t*x^2+t^2*x^4
  have hF : Integrable F ν.μ :=
    ((integrable_const _).sub (hi₂.const_mul t)).add (hi₄.const_mul _)
  have h : ∀ x : ℝ, exp (-t*x^2) ≤ F x := by
    intro x
    rw [neg_mul]
    apply (negative_exp_majorant (by positivity)).trans
    exact le_of_eq (by unfold F; ring)
  apply (integral_mono hi hF h).trans
  unfold F
  have hsub : Integrable (fun x : ℝ => 1-t*x^2) ν.μ :=
    (integrable_const _).sub (hi₂.const_mul t)
  rw [integral_add hsub (hi₄.const_mul _),
    integral_sub (integrable_const _) (hi₂.const_mul t),integral_const_mul,
    integral_const_mul,ν.variance,integral_const,probReal_univ,one_smul]
  apply le_trans _ (add_one_le_exp _)
  linarith [mul_le_mul_of_nonneg_left h₄ (sq_nonneg t),mul_le_mul_of_nonneg_left htB ht]

theorem square_lower {ι : Type*} [Fintype ι] (ν : EntryLaw B) (a : ι → ℝ)
    (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 2) :
    (iid ν ι).real {ω | ∑ i, a i*(ω i)^2 ≤ (∑ i, a i)/2} ≤
      err (squareRate B/4) (∑ i, a i) := by
  let t := squareRate B
  have ht : 0 < t := squareRate_pos B
  let f := fun i (x : ℝ) => exp (-(t*a i)*x^2)
  have h := fun i => ν.square_laplace (mul_nonneg ht.le (ha i).1)
    (show t*a i ≤ 2*squareRate B by rw [mul_comm]; exact mul_le_mul_of_nonneg_right (ha i).2 ht.le)
  let F := fun ω : ι → ℝ => exp (-t*∑ i, a i*(ω i)^2)
  have he : F = (fun ω => ∏ i, f i (ω i)) := by
    funext ω
    simp only [F,f,mul_sum,← mul_assoc,exp_sum,neg_mul]
  have hi : Integrable F (iid ν ι) := by
    rw [he]
    exact Integrable.fintype_prod fun i => (h i).1
  have hu : (∫ ω, F ω ∂iid ν ι) ≤ exp (-(3/4)*t*∑ i, a i) := by
    unfold iid
    rw [he,integral_fintype_prod_eq_prod f,mul_sum,exp_sum]
    refine prod_le_prod₀ (fun _ _ => integral_nonneg fun _ => (exp_pos _).le) ?_
    intro i _
    exact (h i).2.trans (by rw [mul_assoc])
  let S := ∑ i, a i
  have hm := mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun _ => (exp_pos _).le) hi (exp (-t*(S/2)))
  have heq : err (squareRate B/4) S = exp (-(3/4)*t*S)/exp (-t*(S/2)) := by
    unfold err
    rw [← exp_sub]
    congr 1
    unfold t
    ring
  rw [heq,le_div_iff₀ (exp_pos _),mul_comm]
  apply le_trans _ (hm.trans hu)
  refine mul_le_mul_of_nonneg_left (measureReal_mono ?_ (measure_ne_top _ _)) (exp_pos _).le
  intro ω hω
  exact exp_le_exp.mpr (mul_le_mul_of_nonpos_left hω (by linarith))

end TwoPoint
