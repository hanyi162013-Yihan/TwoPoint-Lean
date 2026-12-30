import TwoPoint.JointFamily
/-! Uniform Gaussian damping for a translated vector sum. The proof
also covers a deterministic shift after fixing the second column. -/
noncomputable section
open MeasureTheory Real Filter Finset
open scoped RealInnerProductSpace
namespace TwoPoint.Uniform
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {μ : Measure ℝ} [IsProbabilityMeasure μ] {d c : ℝ} {n : ℕ}

theorem split_translated (w : Fin (n+1) → E) (d : ℝ) (u : E) :
    (∫ x, exp (-d*‖synthesis w x+u‖^2) ∂productLaw μ (Fin (n+1))) =
      ∫ z : ℝ × Col n, exp (-d*‖z.1 • w 0 + (synthesis (fun i : Fin n => w i.succ) z.2+u)‖^2)
        ∂μ.prod (productLaw μ (Fin n)) := by
  let f := fun z : ℝ × Col n => exp (-d*‖z.1 • w 0 + (synthesis (fun i : Fin n => w i.succ) z.2+u)‖^2)
  have h := measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => μ) 0
  apply Eq.trans _ (h.integral_comp' f)
  apply integral_congr_ae
  apply Eventually.of_forall
  intro x
  dsimp only [synthesis,f]
  rw [Fin.sum_univ_succ,add_assoc]
  change _ = exp (-d*‖x 0 • w 0 + ((∑ i : Fin n, x (Fin.succAbove 0 i) • w i.succ)+u)‖^2)
  rw [Fin.succAbove_zero]

theorem translated_bessel (h : DampingLaw μ d c) (w : Fin n → E) (hw : BesselFamily w) (shift : E) :
    (∫ x, exp (-d*‖synthesis w x+shift‖^2) ∂productLaw μ (Fin n)) ≤ exp (-(c/3)*energy w) := by
  induction n generalizing shift with
  | zero =>
    simp only [synthesis,energy,Finset.univ_eq_empty,sum_empty,zero_add,mul_zero,integral_const,
      probReal_univ,one_smul,exp_zero]
    exact exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr h.positive.le) (sq_nonneg _))
  | succ n ih =>
    let u := w 0
    let y := fun i : Fin n => w i.succ
    let v := fun i => removeDir u (y i)
    let ν := productLaw μ (Fin n)
    let F := fun z : ℝ × Col n => exp (-d*‖z.1 • u + (synthesis y z.2+shift)‖^2)
    have hm : Continuous (fun z : ℝ × Col n => z.1 • u + (synthesis y z.2+shift)) :=
      (continuous_fst.smul continuous_const).add (((synthesis_continuous y).comp continuous_snd).add continuous_const)
    have hi : Integrable F (μ.prod ν) := damping_integrable hm h.positive.le
    have hv : Integrable (fun z => exp (-d*‖synthesis v z+removeDir u shift‖^2)) ν :=
      damping_integrable ((synthesis_continuous v).add continuous_const) h.positive.le
    rw [split_translated,integral_prod_symm F hi]
    have hstep : ∀ z : Col n, (∫ x, F (x,z) ∂μ) ≤ exp (-c*‖u‖^2)*exp (-d*‖synthesis v z+removeDir u shift‖^2) := by
      intro z
      have ht := h.step (hw.unit 0) (synthesis y z+shift)
      have he : removeDir u (synthesis y z+shift) = synthesis v z+removeDir u shift := by
        simp only [synthesis,map_sum,map_smul,map_add,v]
      change _ ≤ exp (-c*‖u‖^2)*exp (-d*‖removeDir u (synthesis y z+shift)‖^2) at ht
      rw [he] at ht
      exact ht
    apply (integral_mono hi.integral_prod_right (hv.const_mul _) hstep).trans
    rw [integral_const_mul]
    obtain ⟨hv',hl⟩ := hw.step
    apply (mul_le_mul_of_nonneg_left (ih v hv' (removeDir u shift)) (exp_pos _).le).trans
    rw [← exp_add,exp_le_exp]
    unfold v y u
    linarith [mul_le_mul_of_nonneg_left hl h.decay.le]
end TwoPoint.Uniform
