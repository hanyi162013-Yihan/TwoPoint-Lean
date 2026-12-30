import TwoPoint.Factorial
/-! Geometry of coordinate projections and intervals in the max metric. -/
noncomputable section
open MeasureTheory Metric Set Real
namespace TwoPoint.Uniform
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y] {r t u : ℝ}

theorem thick_prod (A : Set X) (B : Set Y) (hr : 0 ≤ r) :
    cthickening r (A ×ˢ B) ⊆ cthickening r A ×ˢ cthickening r B := by
  simp only [cthickening_eq_iInter_thickening hr]
  intro p h
  simp only [mem_iInter,mem_thickening_iff,Prod.dist_eq,max_lt_iff] at h
  constructor
  · apply mem_iInter₂.mpr
    intro ε hε
    obtain ⟨q,hq,hx,_⟩ := h ε hε
    exact mem_thickening_iff.mpr ⟨_,hq.1,hx⟩
  · apply mem_iInter₂.mpr
    intro ε hε
    obtain ⟨q,hq,_,hy⟩ := h ε hε
    exact mem_thickening_iff.mpr ⟨_,hq.2,hy⟩

theorem thick_ball (x : X) (t : ℝ) (hr : 0 ≤ r) :
    cthickening r (closedBall x t) ⊆ closedBall x (t+r) := by
  intro y h
  rw [mem_closedBall]
  by_contra! hd
  rw [cthickening_eq_iInter_thickening hr] at h
  obtain ⟨z,hz,h'⟩ := mem_thickening_iff.mp
    (mem_iInter₂.mp h (dist y x-t) (by linarith))
  rw [mem_closedBall] at hz
  linarith [dist_triangle y z x]

theorem thick_volume (x : ℝ) (t : ℝ) (hr : 0 ≤ r) :
    volume (cthickening r (closedBall x t)) ≤ ENNReal.ofReal (2*(t+r)) :=
  (measure_mono (thick_ball x t hr)).trans_eq (Real.volume_closedBall _ _)

theorem prod_volume {U V : Set ℝ} {a b : ℝ} (hr : 0 ≤ r) (ha : 0 ≤ a)
    (hU : volume (cthickening r U) ≤ ENNReal.ofReal a)
    (hV : volume (cthickening r V) ≤ ENNReal.ofReal b) :
    volume (cthickening r (U ×ˢ V)) ≤ ENNReal.ofReal (a*b) := by
  apply (measure_mono (thick_prod U V hr)).trans
  rw [Measure.volume_eq_prod,Measure.prod_prod,ENNReal.ofReal_mul ha]
  exact mul_le_mul' hU hV

theorem square_volume (hr : 0 ≤ r) (z : ℝ × ℝ) :
    volume (closedBall z r) = ENNReal.ofReal ((2*r)^2) := by
  have h : closedBall z r = closedBall z.1 r ×ˢ closedBall z.2 r := by
    ext p
    simp [Prod.dist_eq]
  rw [h,Measure.volume_eq_prod,Measure.prod_prod,Real.volume_closedBall,
    Real.volume_closedBall,pow_two,ENNReal.ofReal_mul (by positivity : 0 ≤ 2*r)]
end TwoPoint.Uniform
