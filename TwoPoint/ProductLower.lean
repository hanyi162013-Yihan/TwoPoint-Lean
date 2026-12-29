import TwoPoint.RawFrame

/-! Lower bounds on finite product measures from coordinatewise domination.
We use the defining outer measure so the comparison applies to every set. -/
noncomputable section
open MeasureTheory Set Real Finset
open scoped ENNReal
namespace TwoPoint
variable {X Y ι : Type*} [MeasurableSpace X] [MeasurableSpace Y] [Fintype ι]

theorem pi_lower {μ ν : ι → Measure X} [∀ i, IsFiniteMeasure (μ i)] {c : ι → ℝ}
    (hc : ∀ i, 0 ≤ c i) (h : ∀ i, ENNReal.ofReal (c i) • μ i ≤ ν i) :
    ENNReal.ofReal (∏ i, c i) • Measure.pi μ ≤ Measure.pi ν := by
  let F := ENNReal.ofReal (∏ i, c i) • Measure.pi μ
  have he : F.toOuterMeasure ≤ OuterMeasure.pi (fun i => (ν i).toOuterMeasure) := by
    apply OuterMeasure.le_pi.mpr
    intro s _
    simp only [Measure.toOuterMeasure_apply,F,Measure.smul_apply,smul_eq_mul,Measure.pi_pi]
    rw [ENNReal.ofReal_prod_of_nonneg (fun i _ => hc i),← Finset.prod_mul_distrib]
    exact prod_le_prod fun i _ => (h i) (s i)
  refine Measure.le_iff.mpr fun s hs => ?_
  change F s ≤ Measure.pi ν s
  rw [Measure.pi,toMeasure_apply _ _ hs]
  exact he s

theorem prod_lower {μ ν : Measure X} {μ' ν' : Measure Y} [IsFiniteMeasure μ']
    [SFinite ν'] {c d : ℝ} (hc : 0 ≤ c) (h : ENNReal.ofReal c • μ ≤ ν)
    (h' : ENNReal.ofReal d • μ' ≤ ν') :
    ENNReal.ofReal (c*d) • (μ.prod μ') ≤ ν.prod ν' := by
  have hh := Measure.prod_mono h h'
  rw [Measure.prod_smul_right,Measure.prod_smul_left,smul_smul,mul_comm,
    ← ENNReal.ofReal_mul hc] at hh
  exact hh

theorem map_lower {μ ν : Measure X} {c : ℝ} (h : ENNReal.ofReal c • μ ≤ ν)
    {f : X → Y} (hf : Measurable f) :
    ENNReal.ofReal c • μ.map f ≤ ν.map f := by
  rw [← Measure.map_smul _ hf.aemeasurable]
  exact Measure.map_mono h hf

theorem real_lower {μ ν : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν] {c : ℝ}
    (hc : 0 ≤ c) (h : ENNReal.ofReal c • μ ≤ ν) (s : Set X) :
    c*μ.real s ≤ ν.real s := by
  have hh := ENNReal.toReal_mono (measure_ne_top ν s) (h s)
  rw [Measure.smul_apply,smul_eq_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal hc] at hh
  exact hh
end TwoPoint
