import TwoPoint.JointDamping
import TwoPoint.Annulus
/-! An iid lower tail for the mismatch coordinates. -/
noncomputable section
open MeasureTheory Real Finset Filter
namespace TwoPoint.Uniform
variable {B : ℝ} {n : ℕ}

theorem iid_many {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    {S : Set X} (hs : MeasurableSet S) {a : ℝ} (h : 4*a ≤ μ.real S) (n : ℕ)
    [DecidablePred fun x => x ∈ S] :
    (Measure.pi (fun _ : Fin n => μ)).real
      {x | ((univ.filter fun i => x i ∈ S).card:ℝ) < a*n} ≤ err a n := by
  let f := fun x => if x ∈ S then exp (-1) else 1
  have hf : f = fun x => 1 - (1-exp (-1))*S.indicator (1 : X → ℝ) x := by
    ext x
    by_cases hx : x ∈ S <;> simp [f,hx]
  have hi : Integrable (S.indicator (1 : X → ℝ)) μ := (integrable_const _).indicator hs
  have hi' : Integrable f μ := hf.symm ▸
    (show Integrable (fun x => 1 - (1-exp (-1))*S.indicator (1 : X → ℝ) x) μ from
      (integrable_const _).sub (hi.const_mul _))
  have hp (x) : 0 ≤ f x := by unfold f; split <;> positivity
  have hb : (∫ x, f x ∂μ) ≤ exp (-2*a) := by
    rw [hf,integral_sub (integrable_const _) (hi.const_mul _),integral_const,probReal_univ,
      one_smul,integral_const_mul,integral_indicator_one hs]
    have he : exp (-1) ≤ 1/2 := by
      rw [exp_neg,← one_div]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith [add_one_le_exp 1])
    linarith [mul_le_mul_of_nonneg_right he (measureReal_nonneg (μ := μ) (s := S)),
      add_one_le_exp (-2*a)]
  let F := fun _ : Fin n => f
  have hiF := Integrable.fintype_prod (μ := fun _ : Fin n => μ) (f := F) (fun _ => hi')
  have ht := mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun _ => prod_nonneg fun _ _ => hp _) hiF (err a n)
  rw [integral_fintype_prod_eq_prod F] at ht
  have hm : (∏ i, ∫ x, F i x ∂μ) ≤ err a n * err a n := by
    simp only [F,prod_const,card_univ,Fintype.card_fin]
    apply (pow_le_pow_left₀ (integral_nonneg hp) hb n).trans
    rw [← exp_nat_mul,err,← exp_add]
    exact le_of_eq (congrArg exp (by ring))
  apply le_of_mul_le_mul_left _ (err_pos a n)
  apply le_trans _ (ht.trans hm)
  apply mul_le_mul_of_nonneg_left _ (err_pos _ _).le
  apply measureReal_mono _ (measure_ne_top _ _)
  intro x hx
  change exp (-a*n) ≤ ∏ i, if x i ∈ S then exp (-1) else 1
  rw [← prod_filter,prod_const,← exp_nat_mul,exp_le_exp]
  exact le_of_lt (by linarith [show ((univ.filter fun i => x i ∈ S).card:ℝ) < a*n from hx])

open scoped Classical

def active (B : ℝ) (z : Col n × Col n) :=
  univ.filter fun i => (z.1 i,z.2 i) ∈ dilationSet B

theorem active_weight (z : Col n × Col n) (i : Fin n) (hi : i ∈ active B z) :
    1 ≤ weight z i ∧ weight z i ≤ 4*upperScale B := by
  have h : 1/2 ≤ |mismatch z i| ∧ |mismatch z i| ≤ 2*upperScale B := (mem_filter.mp hi).2
  unfold weight
  constructor <;> linarith

theorem active_tail (ν : EntryLaw B) (n : ℕ) :
    (ν.twins n).real {z | ((active B z).card:ℝ) < smallConst B/8*n} ≤ err (smallConst B/8) n := by
  have he := (measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin n)
    (fun _ => ν.μ) (fun _ => ν.μ)).symm
  have hh := iid_many ν.copies (dilation_measurable B) (a := smallConst B/8)
    (by linarith [ν.dilation_mass]) n
  exact (preimage_prob he _ (measure_ne_top _ _)).trans hh
end TwoPoint.Uniform
