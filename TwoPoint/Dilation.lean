import TwoPoint.Characteristic

/-! The expectation version of (11.1). Multiply by the probability
of the conditioning event to avoid any division by zero. -/
noncomputable section
open MeasureTheory Real Finset Filter
namespace TwoPoint.EntryLaw
variable {B : ℝ} {ι : Type*} [Fintype ι] (ν : EntryLaw B)

theorem common_dilation (u : ι → ℝ) :
    ν.copies.real (dilationSet B)*(∏ i, ν.lazyChar (1/4) (u i)) ≤
      ∫ z in dilationSet B, exp (-smallConst B * torSq (fun i => |z.1-z.2| * u i)) ∂ν.copies := by
  let S := dilationSet B
  let p := ν.copies.real S
  let c := smallConst B
  let A := ∑ i, (1-‖ν.ψ (u i)‖^2)
  let F := fun z => ∑ i, loss (u i) z
  let T := fun z : ℝ × ℝ => torSq (fun i => |z.1-z.2| * u i)
  have hc : 0 < c := (smallConst_bounds B).1
  have hp : c/2 ≤ p := ν.dilation_mass
  have hp' : 0 < p := by linarith
  have hf : Integrable F ν.copies := integrable_finsetSum _ (fun i _ => ν.loss_integrable _)
  have h0 : ∀ z, 0 ≤ F z := fun z =>
    sum_nonneg fun _ _ => sub_nonneg.mpr (cos_le_one _)
  have hT : ∀ z, 8*T z ≤ F z := by
    intro z
    unfold T torSq
    rw [mul_sum]
    exact sum_le_sum fun _ _ => (tor_cos _).1
  have hi : (∫ z in S, F z ∂ν.copies) ≤ A := by
    apply (setIntegral_le_integral hf (Eventually.of_forall h0)).trans
    unfold F
    rw [integral_finsetSum _ (fun i _ => ν.loss_integrable _)]
    simp_rw [ν.loss_eq]
    exact le_rfl
  have hprod : (∏ i, ν.lazyChar (1/4) (u i)) ≤ exp (-(A/4)) := by
    apply (majorant_product (u := fun i => (1/4)*(1-‖ν.ψ (u i)‖^2))
      (fun i => (ν.lazy_bound (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num) (u i)).1)
      (fun i => by unfold lazyChar; linarith)).trans
    rw [← mul_sum]
    exact le_of_eq (by unfold A; congr 1; ring)
  let g := fun z => exp (-c*T z)
  have hg : Integrable g ν.copies := by
    have ht : Continuous tor := tor_lipschitz.continuous
    have hm : Continuous g := by
      unfold g T torSq
      exact Real.continuous_exp.comp ((continuous_const (y := -c)).mul (continuous_finsetSum _ fun i _ =>
        (ht.comp (by fun_prop : Continuous (fun z : ℝ × ℝ => |z.1-z.2| * u i))).pow 2))
    apply (integrable_const (1:ℝ)).mono' hm.aestronglyMeasurable
    filter_upwards with z
    unfold g
    rw [Real.norm_of_nonneg (exp_pos _).le]
    exact exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith)
      (sum_nonneg fun _ _ => sq_nonneg _))
  have hj : ∀ z, exp (-(A/4)) * ((1+A/4) - (p/4)*F z) ≤ g z := by
    intro z
    have ht0 : 0 ≤ T z := sum_nonneg fun _ _ => sq_nonneg _
    have ht : c*T z ≤ p/4*F z := by
      linarith [mul_le_mul_of_nonneg_right hp ht0,
        mul_le_mul_of_nonneg_left (hT z) hp'.le]
    unfold g
    rw [show -c*T z = -(A/4)+(A/4-c*T z) by ring,exp_add]
    exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (A/4-c*T z)]) (exp_pos _).le
  have hfi : IntegrableOn (fun z => (1+A/4) - (p/4)*F z) S ν.copies :=
    ((integrable_const _).sub (hf.const_mul _)).integrableOn
  have hcomp := integral_mono (hfi.const_mul (exp (-(A/4)))) (hg.integrableOn (s := S)) hj
  rw [integral_const_mul,integral_sub (integrable_const _) (hf.integrableOn.const_mul _),
    integral_const_mul,setIntegral_const,smul_eq_mul] at hcomp
  apply (mul_le_mul_of_nonneg_left hprod hp'.le).trans
  apply le_trans _ hcomp
  rw [mul_comm]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  change p ≤ p*(1+A/4) - p/4*(∫ z in S, F z ∂ν.copies)
  linarith [mul_le_mul_of_nonneg_left hi hp'.le]

end TwoPoint.EntryLaw
