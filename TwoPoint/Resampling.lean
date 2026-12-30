import TwoPoint.ShortSpan
/-! Resample an arbitrary fixed subset of iid entries. A simultaneous
hit costs at most a square in probability, up to absolute constants.
The extra condition can depend on both the new and the original sample. -/
noncomputable section
open MeasureTheory Real Set
namespace TwoPoint.Uniform
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {R : X × X → X} {E : Set X} {r : ℝ}

theorem fibers {F : Set (X × X)} (hF : MeasurableSet F) (μ : Measure X)
    [IsProbabilityMeasure μ] :
    Integrable (fun x => μ.real (Prod.mk x ⁻¹' F)) μ ∧
    (μ.prod μ).real F = ∫ x, μ.real (Prod.mk x ⁻¹' F) ∂μ := by
  let f := F.indicator (1 : X × X → ℝ)
  have hi : Integrable f (μ.prod μ) := (integrable_const (1:ℝ)).indicator hF
  have he : (fun x => μ.real (Prod.mk x ⁻¹' F)) = fun x => ∫ y, f (x,y) ∂μ := by
    funext x
    exact (integral_indicator_one (hF.preimage (measurable_const.prodMk measurable_id))).symm
  rw [he]
  refine ⟨hi.integral_prod_left,?_⟩
  rw [← integral_prod f hi,integral_indicator_one hF]

theorem overlap_lower (hp : MeasurePreserving R (μ.prod μ) μ)
    (hi : ∀ x y z, R (R (x,y),z) = R (x,z))
    (hE : MeasurableSet E) (hr : 0 < r) (he : r < μ.real E) :
    r^2/4 ≤ (μ.prod μ).real (Prod.fst ⁻¹' E ∩ R ⁻¹' E) := by
  let P := fun x => μ.real (Prod.mk x ⁻¹' (R ⁻¹' E))
  let L := {x | P x ≤ r/2}
  have hm := hE.preimage hp.measurable
  have hL : MeasurableSet L :=
    measurableSet_le (measurable_measure_prodMk_left hm).ennreal_toReal measurable_const
  have hl : μ.real (E ∩ L) ≤ r/2 := by
    rw [← hp.measureReal_preimage (hE.inter hL).nullMeasurableSet]
    apply product_probability ((hE.inter hL).preimage hp.measurable) (by positivity)
    intro x
    by_cases hx : x ∈ L
    · apply le_trans _ (show P x ≤ r/2 from hx)
      exact measureReal_mono (fun _ h => h.1) (measure_ne_top _ _)
    have hh : Prod.mk x ⁻¹' (R ⁻¹' (E ∩ L)) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro y hy
      have heq : P (R (x,y)) = P x := by
        unfold P
        congr 1
        ext z
        simp only [mem_preimage,hi]
      exact hx (show P x ≤ r/2 by rw [← heq]; exact hy.2)
    rw [hh,measureReal_empty]
    positivity
  have hb : r/2 ≤ μ.real (E \ L) := by
    have hs : E ⊆ (E ∩ L) ∪ (E \ L) := by grind
    linarith [(measureReal_mono hs (measure_ne_top μ _)).trans (measureReal_union_le _ _)]
  obtain ⟨hf,heq⟩ := fibers ((hE.preimage measurable_fst).inter hm) μ
  rw [heq]
  have hS := hE.diff hL
  let f := (E \ L).indicator (fun _ => r/2)
  have hF : Integrable f μ := (integrable_const _).indicator hS
  apply le_trans _ (integral_mono hF hf (by
    intro x
    by_cases hx : x ∈ E \ L
    · rw [show f x = r/2 from indicator_of_mem hx _]
      have hh : Prod.mk x ⁻¹' (Prod.fst ⁻¹' E ∩ R ⁻¹' E) = Prod.mk x ⁻¹' (R ⁻¹' E) := by
        ext y
        simp [hx.1]
      dsimp only
      rw [hh]
      exact (lt_of_not_ge hx.2).le
    rw [show f x = 0 from indicator_of_notMem hx _]
    exact measureReal_nonneg))
  unfold f
  rw [integral_indicator_const _ hS,smul_eq_mul]
  nlinarith

theorem choose_refresh (hp : MeasurePreserving R (μ.prod μ) μ)
    (hi : ∀ x y z, R (R (x,y),z) = R (x,z))
    (hE : MeasurableSet E) (hr : 0 < r) (he : r < μ.real E)
    {G : Set (X × X)} (hg : MeasurableSet G)
    (hs : ∀ x ∈ E, μ.real (Prod.mk x ⁻¹' G) ≤ r^2/16) :
    ∃ y, r^2/16 < μ.real {x | x ∈ E ∧ R (x,y) ∈ E ∧ (x,y) ∉ G} := by
  let A := Prod.fst ⁻¹' E ∩ R ⁻¹' E
  let D := Prod.fst ⁻¹' E ∩ G
  have hA : MeasurableSet A := (hE.preimage measurable_fst).inter (hE.preimage hp.measurable)
  have hD : MeasurableSet D := (hE.preimage measurable_fst).inter hg
  have h : (μ.prod μ).real D ≤ r^2/16 := by
    apply product_probability hD (by positivity)
    intro x
    by_cases hx : x ∈ E
    · exact (measureReal_mono (fun _ h => h.2) (measure_ne_top _ _)).trans (hs x hx)
    have he : Prod.mk x ⁻¹' D = ∅ := eq_empty_of_forall_notMem fun _ h => hx h.1
    rw [he,measureReal_empty]
    positivity
  by_contra! hn
  have hu : (μ.prod μ).real (A \ G) ≤ r^2/16 := by
    have hp : MeasurePreserving Prod.swap (μ.prod μ) (μ.prod μ) := ⟨measurable_swap,Measure.prod_swap⟩
    rw [← hp.measureReal_preimage (hA.diff hg).nullMeasurableSet]
    apply product_probability ((hA.diff hg).preimage measurable_swap) (by positivity)
    intro y
    apply le_trans _ (hn y)
    exact measureReal_mono (fun _ hh => ⟨hh.1.1,hh.1.2,hh.2⟩) (measure_ne_top _ _)
  have hsub : A ⊆ D ∪ (A \ G) := by unfold D A; grind
  have hv := (measureReal_mono hsub (measure_ne_top (μ.prod μ) _)).trans (measureReal_union_le _ _)
  have ht : r^2/4 ≤ (μ.prod μ).real A := overlap_lower hp hi hE hr he
  nlinarith
end TwoPoint.Uniform
