import TwoPoint.RegularDecay
import TwoPoint.Box

/-! A squared Fourier kernel for the interval and rectangle
concentration inequalities in §3.1. Only finite measures are needed. -/
noncomputable section
open MeasureTheory Real Filter
open scoped ComplexConjugate
namespace TwoPoint
variable {X T : Type*} [MeasurableSpace X] [MeasurableSpace T]

theorem cos_integrable {f : X → ℝ} (hf : Measurable f) (μ : Measure X)
    [IsFiniteMeasure μ] : Integrable (fun x => cos (f x)) μ := by
  apply (integrable_const (1:ℝ)).mono' (by fun_prop)
  exact Eventually.of_forall fun _ => by rw [Real.norm_eq_abs]; exact abs_cos_le_one _

theorem cos_average {f : X → ℝ} (hf : Measurable f) (μ : Measure X) [IsFiniteMeasure μ] :
    (∫ x, cos (f x) ∂μ) = (∫ x, wave (f x) ∂μ).re := by
  have h := integral_re (wave_integrable (μ := μ) hf)
  have hw : ∀ t : ℝ, RCLike.re (wave t) = cos t := fun t => Complex.exp_ofReal_mul_I_re _
  simp only [hw] at h
  exact h

theorem cos_half {x : ℝ} (h : |2*π*x| ≤ 1) : 1/2 ≤ cos (2*π*x) := by
  have ht : tor x ≤ |x| := by simpa using tor_nearest x 0
  have hs := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs] at hs
  have hz := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (tor_nonneg x) ht 2) (sq_nonneg π)
  rw [sq_abs] at hz
  linarith [(tor_cos x).2]

theorem kernel_sq (ν : Measure T) [IsFiniteMeasure ν]
    {f : T → ℝ} (hf : Measurable f) :
    (∫ z, cos (2*π*(f z.1-f z.2)) ∂ν.prod ν) =
    ‖∫ t, wave (2*π*f t) ∂ν‖^2 := by
  have hw := copy_identity ν (fun t => wave (2*π*f t))
  simp_rw [wave_sub,← mul_sub] at hw
  rw [cos_average (by fun_prop),← hw,Complex.ofReal_re]

theorem esseen (μ : Measure X) [IsFiniteMeasure μ] (ν : Measure T) [IsFiniteMeasure ν]
    (f : X → T → ℝ) (hf : Measurable (Function.uncurry f)) {S : Set X} (hs : MeasurableSet S)
    (hclose : ∀ x ∈ S, ∀ᵐ t ∂ν, |2*π*f x t| ≤ 1) {M : ℝ}
    (hupper : ∀ᵐ t ∂ν, (∫ r, ∫ x, cos (2*π*(f x t-f x r)) ∂μ ∂ν) ≤ M) :
    μ.real S * (ν.real Set.univ/2)^2 ≤ ν.real Set.univ*M := by
  let G := fun x (z : T × T) => cos (2*π*(f x z.1-f x z.2))
  have hi : Integrable (Function.uncurry G) (μ.prod (ν.prod ν)) := by
    have ha : Measurable (fun p : X × T × T => f p.1 p.2.1) :=
      hf.comp (measurable_fst.prodMk measurable_snd.fst)
    have hb : Measurable (fun p : X × T × T => f p.1 p.2.2) :=
      hf.comp (measurable_fst.prodMk measurable_snd.snd)
    exact cos_integrable (measurable_const.mul (ha.sub hb)) _
  let A := (ν.real Set.univ/2)^2
  have hl : ∀ x, S.indicator (fun _ => A) x ≤ ∫ z, G x z ∂ν.prod ν := by
    intro x
    have hm : Measurable (f x) := hf.comp measurable_prodMk_left
    unfold G
    rw [kernel_sq ν hm]
    by_cases hx : x ∈ S
    · rw [Set.indicator_of_mem hx]
      apply pow_le_pow_left₀ (by positivity)
      apply le_trans _ (Complex.re_le_norm _)
      rw [← cos_average (by fun_prop)]
      have ht := integral_mono_ae (integrable_const (1/2:ℝ))
        (cos_integrable (f := fun t => 2*π*f x t) (by fun_prop) ν)
        ((hclose x hx).mono fun _ h => cos_half h)
      rw [integral_const,smul_eq_mul] at ht
      linarith
    · rw [Set.indicator_of_notMem hx]; positivity
  have hh := integral_mono ((integrable_const A).indicator hs) hi.integral_prod_left hl
  rw [integral_indicator_const _ hs,smul_eq_mul] at hh
  apply hh.trans
  change (∫ x, ∫ z, G x z ∂ν.prod ν ∂μ) ≤ _
  have hi' : Integrable (fun z => ∫ x, G x z ∂μ) (ν.prod ν) := hi.integral_prod_right
  rw [integral_integral_swap hi,integral_prod _ hi']
  have ht := integral_mono_ae hi'.integral_prod_left (integrable_const M) hupper
  rwa [integral_const,smul_eq_mul] at ht

end TwoPoint
