import TwoPoint.Frequency

/-! (5.12) for two locations. The two affine forms can coincide.
Only one nonzero slope is needed in each of the two coordinates. -/
noncomputable section
open MeasureTheory Real Filter Set
namespace TwoPoint

def factor (x : ℝ) := (1+|x|)^(-1/8:ℝ)

theorem factor_nonneg (x : ℝ) : 0 ≤ factor x := by unfold factor; positivity
theorem factor_bound (x : ℝ) : factor x ≤ 1 := by
  simpa only [factor,Real.one_rpow] using Real.rpow_le_rpow_of_nonpos zero_lt_one
    (le_add_of_nonneg_right (abs_nonneg x) : 1 ≤ 1+|x|) (by norm_num : (-1/8:ℝ) ≤ 0)

theorem factor_sq (x : ℝ) : factor x ^ 2 = (1+|x|)^(-(1/4):ℝ) := by
  unfold factor
  rw [← Real.rpow_mul_natCast (by positivity)]
  norm_num

theorem factor_L2 {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {F : Ω → ℝ} (h : Measurable F) : MemLp (fun ω => factor (F ω)) 2 μ := by
  refine MemLp.of_bound ?_ 1 (Eventually.of_forall fun ω => ?_)
  · have hcont : Continuous factor :=
      Continuous.rpow_const (by fun_prop) (fun _ => Or.inl (ne_of_gt (by positivity)))
    exact (hcont.measurable.comp h).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (factor_nonneg _)]
    exact factor_bound _

theorem box_slice {U a : ℝ} (hU : 1 ≤ U) (ha : a ≠ 0) (b : ℝ) :
    (∫ x in Ioc (-U) U, factor (a*x+b)^2) ≤
      4/(1-1/4)*U*(max 1 |a|)^(-(1/4):ℝ) := by
  simp_rw [factor_sq]
  rw [← intervalIntegral.integral_of_le (by linarith : -U ≤ U)]
  exact frequency_slice (by norm_num) (by norm_num) hU a b ha

abbrev boxAxis (U : ℝ) := (volume : Measure ℝ).restrict (Ioc (-U) U)

theorem axis_volume {U : ℝ} (hU : 1 ≤ U) : (boxAxis U).real univ = 2*U := by
  unfold boxAxis Measure.real
  rw [Measure.restrict_apply_univ,Real.volume_Ioc,ENNReal.toReal_ofReal (by linarith)]
  ring

theorem box_hilbert {U a : ℝ} (hU : 1 ≤ U) (ha : a ≠ 0)
    (b : ℝ → ℝ) (hb : Measurable b) (flip : Bool) :
    let μ := boxAxis U
    let f := fun z : ℝ × ℝ => if flip then a*z.2+b z.1 else a*z.1+b z.2
    (∫ z, factor (f z)^2 ∂μ.prod μ) ≤
      2*U*(4/(1-1/4)*U*(max 1 |a|)^(-(1/4):ℝ)) := by
  intro μ f
  have hf : Measurable f := by unfold f; split <;> fun_prop
  have hi : Integrable (fun z => factor (f z)^2) (μ.prod μ) := by
    have h := (factor_L2 (μ.prod μ) hf).integrable_norm_rpow (by norm_num) (by norm_num)
    simpa [Real.norm_of_nonneg (factor_nonneg _)] using h
  let M := 4/(1-1/4)*U*(max 1 |a|)^(-(1/4):ℝ)
  have he : (∫ _ : ℝ, M ∂μ) = 2*U*M := by
    rw [integral_const,smul_eq_mul,axis_volume hU]
  change _ ≤ 2*U*M
  rw [← he]
  cases flip
  · rw [integral_prod_symm _ hi]
    exact integral_mono hi.integral_prod_right (integrable_const _)
      (fun y => box_slice hU ha (b y))
  · rw [integral_prod _ hi]
    exact integral_mono hi.integral_prod_left (integrable_const _)
      (fun x => box_slice hU ha (b x))

theorem frequency_box {U a c : ℝ} (hU : 1 ≤ U) (ha : a ≠ 0) (hc : c ≠ 0)
    (b d : ℝ → ℝ) (hb : Measurable b) (hd : Measurable d) :
    (∫ z, factor (a*z.1+b z.2)*factor (c*z.2+d z.1) ∂(boxAxis U).prod (boxAxis U)) ≤
      (32/3)*U^2*(max 1 |a| * max 1 |c|)^(-1/8:ℝ) := by
  let μ := (boxAxis U).prod (boxAxis U)
  let f := fun z : ℝ × ℝ => a*z.1+b z.2
  let g := fun z : ℝ × ℝ => c*z.2+d z.1
  have hf := factor_L2 μ (F := f) (by unfold f; fun_prop)
  have hg := factor_L2 μ (F := g) (by unfold g; fun_prop)
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) Real.HolderConjugate.two_two
    (f := fun z => factor (f z)) (g := fun z => factor (g z))
    (Eventually.of_forall fun _ => factor_nonneg _)
    (Eventually.of_forall fun _ => factor_nonneg _) (by simpa) (by simpa)
  simp only [Real.rpow_two, ← Real.sqrt_eq_rpow] at h
  apply h.trans
  refine (mul_le_mul (Real.sqrt_le_sqrt (box_hilbert hU ha b hb false))
    (Real.sqrt_le_sqrt (box_hilbert hU hc d hd true)) (sqrt_nonneg _) (sqrt_nonneg _)).trans ?_
  let C := 2*U*(4/(1-1/4)*U)
  have hU' : 0 < U := by linarith
  have hC : 0 ≤ C := by unfold C; positivity
  have he : ∀ x : ℝ, √(2*U*(4/(1-1/4)*U*(max 1 |x|)^(-(1/4):ℝ))) =
      √C*(max 1 |x|)^(-1/8:ℝ) := by
    intro x
    rw [← mul_assoc (2*U),Real.sqrt_mul hC,Real.sqrt_eq_rpow ((max 1 |x|)^(_ : ℝ)),
      ← Real.rpow_mul (by positivity)]
    norm_num
  rw [he,he,mul_mul_mul_comm,Real.mul_self_sqrt hC,
    Real.mul_rpow (by positivity : 0 ≤ max 1 |a|) (by positivity)]
  unfold C
  exact le_of_eq (by ring)
end TwoPoint
