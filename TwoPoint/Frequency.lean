import TwoPoint.Model

/-! §5.3, (5.11). A translated affine factor can be integrated in
its own variable. We use a convenient constant 4/(1-p). No bound
on the intercept or separation of the two roots is needed. -/
noncomputable section
open MeasureTheory Real Filter Set intervalIntegral
namespace TwoPoint

def poleWeight (p a x : ℝ) := (1 + |a| * |x|)^(-p)

theorem weight_cont (p a : ℝ) : Continuous (poleWeight p a) := by
  unfold poleWeight
  exact Continuous.rpow_const (by fun_prop) (fun _ => Or.inl (ne_of_gt (by positivity)))

theorem weight_le {p : ℝ} (hp : 0 ≤ p) (a : ℝ) {x y : ℝ} (h : |x| ≤ |y|) :
    poleWeight p a y ≤ poleWeight p a x :=
  rpow_le_rpow_of_nonpos (by positivity) (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left h (abs_nonneg _))) (by linarith)

theorem translated_weight {p U : ℝ} (hp : 0 ≤ p) (hu : 0 ≤ U) (a z : ℝ) :
    (∫ x in -U..U, poleWeight p a (x-z)) ≤
      2*(∫ x in (0:ℝ)..2*U, poleWeight p a x) := by
  let c := max (-U) (min U z)
  have hc : -U ≤ c := le_max_left _ _
  have hc' : c ≤ U := max_le (by linarith) (min_le_left _ _)
  have hproj : ∀ x ∈ Icc (-U) U, |x-c| ≤ |x-z| := by
    intro x hx
    obtain ⟨hx,hx'⟩ := hx
    unfold c
    rcases le_total z (-U) with hz|hz
    · rw [max_eq_left ((min_le_right _ _).trans hz),
        abs_of_nonneg (by linarith : 0 ≤ x- -U),abs_of_nonneg (by linarith : 0 ≤ x-z)]
      linarith
    rcases le_total z U with hz'|hz'
    · rw [min_eq_right hz',max_eq_right hz]
    · rw [min_eq_left hz',max_eq_right (by linarith : -U ≤ U),
        abs_of_nonpos (by linarith : x-U ≤ 0),abs_of_nonpos (by linarith : x-z ≤ 0)]
      linarith
  let f := poleWeight p a
  have hfc : Continuous f := weight_cont p a
  have hcont : ∀ d, Continuous (fun x => f (x-d)) := fun d => hfc.comp (continuous_id.sub
    (continuous_const (y := d)))
  refine (integral_mono_on (by linarith : -U ≤ U) ((hcont z).intervalIntegrable _ _)
    ((hcont c).intervalIntegrable _ _) (fun x hx => weight_le hp a (hproj x hx))).trans ?_
  rw [← integral_add_adjacent_intervals ((hcont c).intervalIntegrable (-U) c)
    ((hcont c).intervalIntegrable c U),two_mul]
  have hpart : ∀ v : ℝ, 0 ≤ v → v ≤ 2*U →
      (∫ x in (0:ℝ)..v, f x) ≤ ∫ x in (0:ℝ)..2*U, f x := by
    intro v hv hv'
    exact integral_mono_interval le_rfl hv hv'
      (Eventually.of_forall fun x => Real.rpow_nonneg (by positivity) _)
      (hfc.intervalIntegrable _ _)
  apply add_le_add
  · have hsym : (fun x => f (x-c)) = (fun x => f (c-x)) := by
      funext x
      unfold f poleWeight
      rw [abs_sub_comm]
    rw [hsym,integral_comp_sub_left f,sub_self]
    exact hpart _ (by linarith) (by linarith)
  · rw [integral_comp_sub_right f,sub_self]
    exact hpart _ (by linarith) (by linarith)

theorem unshifted_weight {p R : ℝ} (hp : 0 < p) (hp' : p < 1) (hR : 1 ≤ R) (a : ℝ) :
    (∫ x in (0:ℝ)..R, poleWeight p a x) ≤ R/(1-p)*(max 1 |a|)^(-p) := by
  have hr : 0 < R := by linarith
  have h1 : 0 < 1-p := by linarith
  rcases le_total |a| 1 with ha|ha
  · rw [max_eq_left ha,Real.one_rpow,mul_one]
    apply (integral_mono_on hr.le ((weight_cont p a).intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _ : IntervalIntegrable (fun _ => (1:ℝ))
        volume 0 R) ?_).trans
    · rw [intervalIntegral.integral_const,smul_eq_mul,mul_one,sub_zero,le_div_iff₀ h1]
      nlinarith
    · intro x _
      simpa [poleWeight] using weight_le hp.le a (x := 0) (y := x) (by simp)
  rw [max_eq_right ha]
  have hpp : -1 < -p := by linarith
  have ha' : 0 < |a| := by linarith
  apply (integral_mono_on_of_le_Ioo hr.le ((weight_cont p a).intervalIntegrable _ _)
    ((intervalIntegrable_rpow' hpp).const_mul (|a|^(-p))) ?_).trans
  · rw [intervalIntegral.integral_const_mul,integral_rpow (Or.inl hpp),
      Real.zero_rpow (by linarith : -p+1 ≠ 0), sub_zero,show -p+1=1-p by ring,mul_comm]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (Real.rpow_le_self_of_one_le hR (by linarith)) h1.le) (by positivity)
  · intro x hx
    have hx' := hx.1
    rw [← Real.mul_rpow ha'.le hx'.le]
    unfold poleWeight
    rw [abs_of_pos hx']
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)

theorem frequency_slice {p U : ℝ} (hp : 0 < p) (hp' : p < 1) (hu : 1 ≤ U)
    (a b : ℝ) (ha : a ≠ 0) :
    (∫ x in -U..U, (1+|a*x+b|)^(-p)) ≤
      4/(1-p)*U*(max 1 |a|)^(-p) := by
  have he : ∀ x : ℝ, (1+|a*x+b|)^(-p) = poleWeight p a (x-(-b/a)) := by
    intro x
    unfold poleWeight
    rw [← abs_mul,show a*(x- -b/a) = a*x+b by field_simp; ring]
  simp_rw [he]
  refine (translated_weight hp.le (by linarith : 0 ≤ U) a (-b/a)).trans ?_
  refine (mul_le_mul_of_nonneg_left (unshifted_weight hp hp'
    (by linarith : 1 ≤ 2*U) a) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  exact le_of_eq (by ring)

end TwoPoint
