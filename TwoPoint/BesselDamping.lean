import TwoPoint.DampingStep

/-! Induction over all independent coordinates. The estimate is in
terms of the trace, with no loss depending on the ambient dimension. -/
noncomputable section
open MeasureTheory Real Filter Finset
open scoped RealInnerProductSpace
namespace TwoPoint
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {μ : Measure ℝ} [IsProbabilityMeasure μ] {d c : ℝ} {n : ℕ}

def synthesis (w : Fin n → E) (x : Col n) := ∑ i, x i • w i

theorem synthesis_continuous (w : Fin n → E) : Continuous (synthesis w) := by
  unfold synthesis
  fun_prop

omit [InnerProductSpace ℝ E] in
theorem damping_integrable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] {ν : Measure X} [IsFiniteMeasure ν] {f : X → E} (hf : Continuous f)
    (hd : 0 ≤ d) : Integrable (fun x => exp (-d*‖f x‖^2)) ν := by
  apply bounded_integrable (Continuous.stronglyMeasurable (by fun_prop))
  exact fun x => ⟨(exp_pos _).le,exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hd) (sq_nonneg _))⟩

theorem split_synthesis (w : Fin (n+1) → E) (d : ℝ) :
    (∫ x, exp (-d*‖synthesis w x‖^2) ∂productLaw μ (Fin (n+1))) =
      ∫ z : ℝ × Col n, exp (-d*‖z.1 • w 0 + synthesis (fun i : Fin n => w i.succ) z.2‖^2)
        ∂μ.prod (productLaw μ (Fin n)) := by
  let f := fun z : ℝ × Col n => exp (-d*‖z.1 • w 0 + synthesis (fun i : Fin n => w i.succ) z.2‖^2)
  have h := measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => μ) 0
  apply Eq.trans _ (h.integral_comp' f)
  apply integral_congr_ae
  apply Eventually.of_forall
  intro x
  dsimp only [synthesis,f]
  rw [Fin.sum_univ_succ]
  change _ = exp (-d*‖x 0 • w 0 + ∑ i : Fin n, x (Fin.succAbove 0 i) • w i.succ‖^2)
  rw [Fin.succAbove_zero]

theorem DampingLaw.bessel (h : DampingLaw μ d c) (w : Fin n → E) (hw : BesselFamily w) :
    (∫ x, exp (-d*‖synthesis w x‖^2) ∂productLaw μ (Fin n)) ≤ exp (-(c/3)*energy w) := by
  induction n with
  | zero => simp [synthesis,energy]
  | succ n ih =>
    let u := w 0
    let y := fun i : Fin n => w i.succ
    let v := fun i => removeDir u (y i)
    let ν := productLaw μ (Fin n)
    let F := fun z : ℝ × Col n => exp (-d*‖z.1 • u + synthesis y z.2‖^2)
    have hm : Continuous (fun z : ℝ × Col n => z.1 • u + synthesis y z.2) :=
      (continuous_fst.smul continuous_const).add ((synthesis_continuous y).comp continuous_snd)
    have hi : Integrable F (μ.prod ν) := damping_integrable hm h.positive.le
    have hv : Integrable (fun z => exp (-d*‖synthesis v z‖^2)) ν :=
      damping_integrable (synthesis_continuous v) h.positive.le
    rw [split_synthesis,integral_prod_symm F hi]
    have hstep : ∀ z : Col n, (∫ x, F (x,z) ∂μ) ≤ exp (-c*‖u‖^2)*exp (-d*‖synthesis v z‖^2) := by
      intro z
      have ht := h.step (hw.unit 0) (synthesis y z)
      have he : removeDir u (synthesis y z) = synthesis v z := by
        simp only [synthesis,map_sum,map_smul,v]
      change _ ≤ exp (-c*‖u‖^2)*exp (-d*‖removeDir u (synthesis y z)‖^2) at ht
      rw [he] at ht
      exact ht
    apply (integral_mono hi.integral_prod_right (hv.const_mul _) hstep).trans
    rw [integral_const_mul]
    obtain ⟨hv',hl⟩ := hw.step
    apply (mul_le_mul_of_nonneg_left (ih v hv') (exp_pos _).le).trans
    rw [← exp_add,exp_le_exp]
    unfold v y u
    linarith [mul_le_mul_of_nonneg_left hl h.decay.le]
end TwoPoint
