import TwoPoint.Thickening

/-! Affine strips can be truncated only in the second coordinate. This
keeps the area estimate uniform even for zero slope or a large offset. -/
noncomputable section
open MeasureTheory Set Metric Real
namespace TwoPoint.Uniform
variable {b A r : ℝ}

def strip (b D R w : ℝ) : Set (ℝ × ℝ) :=
  {p | |p.2| ≤ R ∧ |p.1+b*p.2-D| ≤ w}

theorem measurable_strip (b D R w : ℝ) : MeasurableSet (strip b D R w) :=
  (measurableSet_le measurable_snd.abs measurable_const).inter
    (measurableSet_le ((measurable_fst.add (measurable_const.mul measurable_snd)).sub
      measurable_const).abs measurable_const)

theorem strip_volume (b D R w : ℝ) (hw : 0 ≤ w) :
    volume (strip b D R w) = ENNReal.ofReal (4*R*w) := by
  have h : (fun y : ℝ => volume ((fun x => (x,y)) ⁻¹' strip b D R w)) =
      (closedBall (0:ℝ) R).indicator (fun _ => ENNReal.ofReal (2*w)) := by
    ext1 y
    by_cases hy : |y| ≤ R
    · have he : (fun x => (x,y)) ⁻¹' strip b D R w = closedBall (D-b*y) w := by
        ext x
        simp [strip,hy,Real.dist_eq]
      rw [he,Real.volume_closedBall,indicator_of_mem (by simpa [Real.dist_eq] using hy)]
    · have he : (fun x => (x,y)) ⁻¹' strip b D R w = ∅ := by
        ext x
        simp [strip,hy]
      rw [he,measure_empty,indicator_of_notMem (by simpa [Real.dist_eq] using hy)]
  rw [Measure.volume_eq_prod,Measure.prod_apply_symm (measurable_strip b D R w),h,
    lintegral_indicator_const measurableSet_closedBall,Real.volume_closedBall,
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ 2*w)]
  congr 1
  ring

theorem thick_strip (D R w : ℝ) (hb : |b| ≤ A) (hr : 0 < r) :
    cthickening r (strip b D R w) ⊆ strip b D (R+2*r) (w+(1+A)*(2*r)) := by
  intro p hp
  have h := cthickening_subset_thickening (δ₁ := ⟨r,hr.le⟩) (δ₂ := 2*r)
    (by change r < 2*r; linarith) _ hp
  obtain ⟨q,⟨hy,hw⟩,hd⟩ := mem_thickening_iff.mp h
  simp only [Prod.dist_eq,Real.dist_eq,max_lt_iff] at hd
  have ha := (abs_nonneg _).trans hb
  have hmul : |b*(p.2-q.2)| ≤ A*(2*r) := by
    rw [abs_mul]
    exact mul_le_mul hb hd.2.le (abs_nonneg _) ha
  rw [abs_le] at hy hw hmul
  obtain ⟨h₁,h₂⟩ := abs_lt.mp hd.1
  obtain ⟨h₃,h₄⟩ := abs_lt.mp hd.2
  exact ⟨abs_le.mpr (by constructor <;> linarith),abs_le.mpr (by constructor <;> linarith)⟩

theorem strip_area {K n ε : ℝ} (D : ℝ) (hK : 0 ≤ K) (hn : 1 ≤ n)
    (hb : |b| ≤ A) (hε : 0 ≤ ε) (hr : 0 < r) (hr' : r ≤ 1) :
    volume (cthickening r (strip b D (K*n) (ε/n))) ≤
      ENNReal.ofReal (8*(K+2)*(1+A)*(ε+n*r)) := by
  have ha := (abs_nonneg b).trans hb
  have hn' : 0 < n := by linarith
  apply (measure_mono (thick_strip _ _ _ hb hr)).trans
  rw [strip_volume _ _ _ _ (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  apply (mul_le_mul_of_nonneg_right
    (show 4*(K*n+2*r) ≤ 4*((K+2)*n) by linarith)
    (show 0 ≤ ε/n+(1+A)*(2*r) by positivity)).trans
  field_simp
  linarith [show 0 ≤ K*ε by positivity,show 0 ≤ K*A*ε by positivity,
    show 0 ≤ A*ε by positivity]
end TwoPoint.Uniform
