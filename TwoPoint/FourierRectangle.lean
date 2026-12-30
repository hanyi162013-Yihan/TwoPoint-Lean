import TwoPoint.DecayShells
import TwoPoint.WeightedTests
/-! The end of §5. The measure can include a smooth cutoff in the
Gram matrix. The error is integrated only over the averaging box. -/
noncomputable section
open MeasureTheory Real Set
namespace TwoPoint.Uniform
variable {X : Type*} [MeasurableSpace X] {t C e : ℝ}

def char2 (μ : Measure X) (Q P : X → ℝ) (θ : ℝ × ℝ) :=
  ‖∫ x, wave (2*π*(θ.1*Q x+θ.2*P x)) ∂μ‖

def window (Q P : X → ℝ) (a b t : ℝ) := {x | |Q x-a| ≤ t ∧ |P x-b| ≤ t}

theorem rectangle_smoothing (μ : Measure X) [IsFiniteMeasure μ]
    {Q P : X → ℝ} (hQ : Measurable Q) (hP : Measurable P) (ht : 0 < t)
    (S : DecayShells volume (phaseBand t ×ˢ phaseBand t) (char2 μ Q P) C e)
    (a b : ℝ) :
    μ.real (window Q P a b t) ≤ 512*C*t^2+8*e := by
  let D := bandBox t ×ˢ bandBox t
  let f := fun x (θ : ℝ × ℝ) => θ.1*(Q x-a)+θ.2*(P x-b)
  obtain ⟨G,hi,hp,hg,hb⟩ := S.majorant
  have hd : MeasurableSet D := measurableSet_Ioc.prod measurableSet_Ioc
  have hf : volume D ≠ ⊤ := by
    unfold D
    rw [Measure.volume_eq_prod,Measure.prod_prod]
    exact ENNReal.mul_ne_top (band_finite _) (band_finite _)
  have hv : volume.real D = 1/(8*t)*(1/(8*t)) := by
    unfold D
    rw [Measure.volume_eq_prod,measureReal_prod_prod,band_volume ht]
  have hm : Measurable (Function.uncurry f) := by
    unfold f Function.uncurry
    fun_prop
  have hs : MeasurableSet (window Q P a b t) :=
    (measurableSet_le (hQ.sub measurable_const).abs measurable_const).inter
      (measurableSet_le (hP.sub measurable_const).abs measurable_const)
  have hc : ∀ x ∈ window Q P a b t, ∀ θ ∈ D, |2*π*f x θ| ≤ 1 := by
    intro x hx θ hθ
    unfold f
    rw [mul_add]
    exact (abs_add_le _ _).trans ((add_le_add (phase_close ht hθ.1 hx.1)
      (phase_close ht hθ.2 hx.2)).trans (by norm_num))
  have hu : ∀ θ ∈ D, ∀ r ∈ D,
      (∫ x, cos (2*π*(f x θ-f x r)) ∂μ) ≤ G (θ-r)+2*e := by
    intro θ hθ r hr
    apply le_trans _ (hb (θ-r) ⟨phaseBand_sub ht hθ.1 hr.1,phaseBand_sub ht hθ.2 hr.2⟩)
    rw [cos_average (by unfold f; fun_prop)]
    apply (Complex.re_le_norm _).trans
    have he (x) : 2*π*(f x θ-f x r) =
        2*π*((θ-r).1*Q x+(θ-r).2*P x)+(-(2*π*((θ-r).1*a+(θ-r).2*b))) := by
      simp only [f,Prod.fst_sub,Prod.snd_sub]
      ring
    simp_rw [he,wave_add]
    rw [integral_mul_const,norm_mul,wave_norm,mul_one]
    exact le_rfl
  apply (smoothing μ volume _ hd hf (by rw [hv]; positivity) f hm hs hc hi hp hu).trans
  rw [hv]
  apply (mul_le_mul_of_nonneg_left (add_le_add (div_le_div_of_nonneg_right hg
    (by positivity : 0 ≤ 1/(8*t)*(1/(8*t)))) le_rfl) (by norm_num : (0:ℝ) ≤ 4)).trans
  exact le_of_eq (by field_simp; ring)
end TwoPoint.Uniform
