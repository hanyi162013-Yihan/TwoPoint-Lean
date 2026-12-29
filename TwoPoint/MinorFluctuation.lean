import TwoPoint.GreenBorel

/-! Conditional Hanson–Wright estimate, pulled back to the original
sample by the deleted-column law. -/
noncomputable section
open Real MeasureTheory
namespace TwoPoint.Sample
variable {B v C a : ℝ} (s : Sample B) (L x : ℝ)

def minorDeviation (C a v : ℝ) : Set (s.Ω × Col s.n) :=
  {p | (transform (s.levels p.1 L x) v).im ≤ C ∧
    a ≤ ‖resolventForm (s.basis p.1) (s.levels p.1 L x) v (column p.2) -
        transform (s.levels p.1 L x) v‖}

theorem minorDeviation_measurable (C a : ℝ) (hv : 0 < v) :
    MeasurableSet (s.minorDeviation L x C a v) := by
  have hp : Measurable (fun p : s.Ω × Col s.n => (p.1,column p.2)) :=
    measurable_fst.prodMk (column_continuous.measurable.comp measurable_snd)
  have hq := (s.form_measurable L x hv).comp hp
  have ht : Measurable (fun p : s.Ω × Col s.n => transform (s.levels p.1 L x) v) :=
    (s.transform_measurable L x hv).comp measurable_fst
  simp only [Function.comp_def] at hq
  exact (measurableSet_le (Complex.measurable_im.comp ht) measurable_const).inter
    (measurableSet_le measurable_const (hq.sub ht).norm)

theorem minorDeviation_bound (hC : 0 < C) (ha : 0 < a) (hv : 0 < v) :
    (s.μ.prod (iid s.law (Fin s.n))).real (s.minorDeviation L x C a v) ≤
      4*err (hwRate B C (a/2)) v := by
  have hp := err_pos (hwRate B C (a/2)) v
  apply product_probability (s.minorDeviation_measurable L x C a hv) (by positivity)
  intro W
  by_cases h : (transform (s.levels W L x) v).im ≤ C
  · apply le_trans _ (green_fluctuation s.law (s.basis W) _ hv hC ha h)
    exact measureReal_mono (fun _ hx => hx.2) (measure_ne_top _ _)
  · have he : Prod.mk W ⁻¹' s.minorDeviation L x C a v = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ hx => h hx.1
    rw [he,measureReal_empty]
    positivity

theorem minor_fluctuation (j : Fin s.n) (hj : 0 < (keep j).card)
    (hC : 0 < C) (ha : 0 < a) (hv : 0 < v) :
    s.μ.real {ω | (s.minorS ω x j hj v).im ≤ C ∧
      a ≤ ‖s.minorQ ω x j hj v - s.minorS ω x j hj v‖} ≤
      4*err (hwRate B C (a/2)) v := by
  let m := s.keptSample j hj
  exact (preimage_prob (s.deletion_law j hj) (m.minorDeviation √s.N x C a v)
    (measure_ne_top _ _)).trans (m.minorDeviation_bound √s.N x hC ha hv)
end TwoPoint.Sample
