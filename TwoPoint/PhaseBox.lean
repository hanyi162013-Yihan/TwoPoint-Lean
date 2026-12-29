import TwoPoint.ResponseRange

/-! A common smoothing argument for one or two fixed widths. The larger
integration box is the one used in (3.7). The smaller box is used only
to build the nonnegative Fourier majorant. -/
noncomputable section
open MeasureTheory Real Set Filter
open scoped RealInnerProductSpace
namespace TwoPoint
variable {B K q C c d : ℝ} {n : ℕ} {p : Tolerances}
variable {T : Type*} [MeasurableSpace T]

theorem kernel_integrable (ν : EntryLaw B) (hq : 0 ≤ q) (hq' : q ≤ 1) (hd : 0 ≤ d)
    {R : T → Operator n}
    (hm : Measurable (fun z : T × Col n => R z.1 (column z.2)))
    {mT : Measure T} {D : Set T} (hf : mT D ≠ ⊤) :
    IntegrableOn (fun t => (kernelF ν q d (R t))^(3/8:ℝ)) D mT := by
  let := ν.lazy_probability hq hq'
  let μ := productLaw (ν.lazyLaw q) (Fin n)
  let f := fun t (x : Col n) => damping d (R t) (column x)
  have hfm : StronglyMeasurable (Function.uncurry f) :=
    (measurable_const.mul (hm.norm.pow_const 2)).exp.stronglyMeasurable
  have hm' : Measurable (fun t => kernelF ν q d (R t)) :=
    (hfm.integral_prod_right (ν := μ)).measurable
  have hle : ∀ t, kernelF ν q d (R t) ≤ 1 := by
    intro t
    have hi : Integrable (f t) μ := bounded_integrable hfm.of_uncurry_left
      (fun _ => damping_bounds hd _ _)
    apply (integral_mono hi (integrable_const (1:ℝ)) (fun _ => (damping_bounds hd _ _).2)).trans
    simp
  let : IsFiniteMeasure (mT.restrict D) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hf.lt_top⟩
  apply bounded_integrable (hm'.pow_const _).stronglyMeasurable
  intro t
  exact ⟨rpow_nonneg (kernel_nonneg _ _ _ _) _,
    Real.rpow_le_one (kernel_nonneg _ _ _ _) (hle t) (by norm_num)⟩

variable [AddCommGroup T] [MeasurableAdd T] [MeasurableNeg T]
namespace Sample
variable (s : Sample B) (ω : s.Ω)
theorem weighted_box (hg : s.goodMinor p K q C c ω)
    (hq : 0 < q) (hq' : q ≤ 1) (hμ : q ≤ p.μ) (hC : 0 ≤ C)
    {v : Vec s.n} (hv : ‖v‖ ≤ 1) (mT : Measure T)
    [mT.IsNegInvariant] [mT.IsAddLeftInvariant]
    (D W : Set T) (hd : MeasurableSet D) (hf : mT D ≠ ⊤) (hp : 0 < mT.real D)
    (hw : MeasurableSet W) (hw' : mT W ≠ ⊤) (hdw : ∀ a ∈ D, ∀ b ∈ D, a-b ∈ W)
    (R : T → Operator s.n) (hR : Measurable (fun z : T × Col s.n => R z.1 (column z.2)))
    (hresp : ∀ t ∈ W, s.admissiblePhase ω p K q (R t) ∧
      ∀ x y, ⟪x,R t y⟫ = ⟪R t x,y⟫)
    (f : Col s.n → T → ℝ) (hm : Measurable (Function.uncurry f))
    {S : Set (Col s.n)} (hs : MeasurableSet S)
    (hclose : ∀ x ∈ S, ∀ t ∈ D, |2*π*f x t| ≤ 1)
    (hphase : ∀ t r, ∃ a, ∀ x, f x t-f x r = phase (R (t-r)) (column x)-a) :
    (∫ x in S, weight v x ∂s.law.cols s.n) ≤
      4*(tiltBound B*(∫ t in W, (kernelF s.law q (columnRate B p) (R t))^(3/8:ℝ) ∂mT) /
        mT.real D + phaseCost B C*err (phaseRate B c p) s.N) := by
  let G := fun t => tiltBound B*(kernelF s.law q (columnRate B p) (R t))^(3/8:ℝ)
  have hi : Integrable (W.indicator G) mT := (integrable_indicator_iff hw).mpr
    ((kernel_integrable s.law hq.le hq' (columnRate_pos _ _).le hR hw').const_mul _)
  have h₀ : ∀ t, 0 ≤ W.indicator G t := fun t => Set.indicator_nonneg
    (fun _ _ => mul_nonneg (tiltBound_pos _).le (rpow_nonneg (kernel_nonneg _ _ _ _) _)) t
  have hb : ∀ t ∈ D, ∀ r ∈ D,
      (∫ x, cos (2*π*(f x t-f x r)) ∂s.law.weightedLaw v) ≤
        W.indicator G (t-r)+phaseCost B C*err (phaseRate B c p) s.N := by
    intro t ht r hr
    have htr := hdw t ht r hr
    obtain ⟨ha,hsym⟩ := hresp _ htr
    obtain ⟨a,he⟩ := hphase t r
    simp_rw [he,indicator_of_mem htr]
    exact (s.law.weighted_cos v _ a).trans (s.phase_estimate ω hg hq hq' hμ hC ha hsym hv)
  have h := smoothing (s.law.weightedLaw v) mT D hd hf hp f hm hs hclose hi h₀ hb
  rw [s.law.weighted_event v hs,integral_indicator hw] at h
  unfold G at h
  rw [integral_const_mul] at h
  exact h
end Sample
end TwoPoint
