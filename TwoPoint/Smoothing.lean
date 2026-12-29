import TwoPoint.Esseen

/-! Integrate the frequency majorant over the whole frequency space,
and the additive error only on the finite averaging box. -/
noncomputable section
open MeasureTheory Real Filter Set
namespace TwoPoint
variable {X T : Type*} [MeasurableSpace X] [MeasurableSpace T] [AddCommGroup T]
  [MeasurableAdd T] [MeasurableNeg T]

theorem smoothing (μ : Measure X) [IsFiniteMeasure μ] (ν : Measure T)
    [ν.IsNegInvariant] [ν.IsAddLeftInvariant] (D : Set T) (hd : MeasurableSet D)
    (hfin : ν D ≠ ⊤) (hpos : 0 < ν.real D)
    (f : X → T → ℝ) (hf : Measurable (Function.uncurry f)) {S : Set X} (hs : MeasurableSet S)
    (hclose : ∀ x ∈ S, ∀ t ∈ D, |2*π*f x t| ≤ 1)
    {G : T → ℝ} (hg : Integrable G ν) (h0 : ∀ t, 0 ≤ G t)
    {e : ℝ} (hupper : ∀ t ∈ D, ∀ r ∈ D,
      (∫ x, cos (2*π*(f x t-f x r)) ∂μ) ≤ G (t-r)+e) :
    μ.real S ≤ 4*((∫ t, G t ∂ν)/ν.real D + e) := by
  let m := ν.restrict D
  have hm : IsFiniteMeasure m := ⟨by unfold m; rw [Measure.restrict_apply_univ]; exact hfin.lt_top⟩
  have hd' : m.real univ = ν.real D := by unfold m Measure.real; rw [Measure.restrict_apply_univ]
  let M := (∫ t, G t ∂ν) + ν.real D*e
  have hu : ∀ᵐ t ∂m, (∫ r, ∫ x, cos (2*π*(f x t-f x r)) ∂μ ∂m) ≤ M := by
    filter_upwards [ae_restrict_mem (μ := ν) hd] with t ht
    have h₁ : Measurable (fun p : T × X => f p.2 t) :=
      hf.comp (measurable_snd.prodMk measurable_const)
    have h₂ : Measurable (fun p : T × X => f p.2 p.1) := hf.comp measurable_swap
    have hi : Integrable (fun r => ∫ x, cos (2*π*(f x t-f x r)) ∂μ) m :=
      (cos_integrable (measurable_const.mul (h₁.sub h₂)) (m.prod μ)).integral_prod_left
    have hj := (integrable_comp_sub_left G t).mpr hg
    have hj' : Integrable (fun r => G (t-r)) m := hj.integrableOn
    have hc : Integrable (fun _ => e) m := integrable_const _
    have ha : (∫ r, G (t-r) ∂m) ≤ ∫ t, G t ∂ν := by
      apply (setIntegral_le_integral hj (Eventually.of_forall fun _ => h0 _)).trans
      rw [integral_sub_left_eq_self]
    have hcomp := integral_mono_ae hi
      (show Integrable (fun r => G (t-r)+e) m from hj'.add hc)
      ((ae_restrict_mem (μ := ν) hd).mono fun r hr => hupper t ht r hr)
    rw [integral_add hj' hc,integral_const,smul_eq_mul,hd'] at hcomp
    exact hcomp.trans (add_le_add ha le_rfl)
  have h := esseen μ m f hf hs (fun x hx => (ae_restrict_mem hd).mono (hclose x hx)) hu
  rw [hd'] at h
  unfold M at h
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hpos)
  field_simp
  apply le_of_mul_le_mul_right _ hpos
  linarith

theorem shifted_cos {n : ℕ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {L : Submodule ℝ (Vec n)} {B c : ℝ} {p : Tolerances}
    (h : TorusBound μ B c) (hc : 0 < c) (hr : Regular p L)
    {z : Vec n} (hz : z ∈ L) (ht : 2*upperScale B*‖z‖ ≤ exp (p.b*n)) (a : ℝ) :
    (∫ ω, cos (2*π*(rowForm z ω-a)) ∂productLaw μ (Fin n)) ≤
      exp (-gaussRate p c*‖z‖^2)+err (flatRate p c) n := by
  rw [cos_average (by unfold rowForm; fun_prop)]
  apply (Complex.re_le_norm _).trans
  simp_rw [mul_sub]
  apply le_trans _ (regular_decay h hc hr hz ht)
  simp_rw [sub_eq_add_neg,wave_add]
  rw [integral_mul_const,norm_mul,wave_norm,mul_one]

end TwoPoint
