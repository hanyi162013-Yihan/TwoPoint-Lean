import TwoPoint.Factorial

/-! Integrate against translated boxes instead of summing a lattice
partition. On the good event the boxes belonging to different labels
are disjoint. The complement is paid for only once, with multiplicity. -/
noncomputable section
open MeasureTheory Set Metric Finset
open scoped ENNReal
namespace TwoPoint.Uniform
variable {Ω X ι : Type*} [MeasurableSpace Ω] [MetricSpace X] [MeasureSpace X]
  [BorelSpace X] [SecondCountableTopology X] [Fintype ι]
  (μ : Measure Ω) [IsProbabilityMeasure μ] (f : ι → Ω → X)
  {G : Set Ω} {U : Set X} {r w V C : ℝ}

theorem smooth_mass (hf : ∀ i, Measurable (f i)) (hU : MeasurableSet U)
    (hG : MeasurableSet G) (hw : 0 < w) (hC : 0 ≤ C) (hV : 0 ≤ V)
    (hvol : volume (cthickening r U) ≤ ENNReal.ofReal V)
    (hball : ∀ x : X, volume (closedBall x r) = ENNReal.ofReal w)
    (hsep : ∀ ω ∈ G, ∀ i j, i ≠ j → 2*r < dist (f i ω) (f j ω))
    (hloc : ∀ z : X, μ.real {ω | ω ∈ G ∧ ∃ i, f i ω ∈ U ∧ dist (f i ω) z ≤ r} ≤ C*w) :
    mass μ f U ≤ C*V + Fintype.card ι * μ.real Gᶜ := by
  classical
  let T := cthickening r U
  let ν := (volume : Measure X).restrict T
  have hv : ν univ ≤ ENNReal.ofReal V := by
    rw [show ν = volume.restrict T from rfl,Measure.restrict_apply_univ]
    exact hvol
  have : IsFiniteMeasure ν := ⟨hv.trans_lt ENNReal.ofReal_lt_top⟩
  let A := fun i => G ∩ (f i ⁻¹' U)
  let D := fun i => {p : Ω × X | p.1 ∈ A i ∧ dist (f i p.1) p.2 ≤ r}
  have ha (i) : MeasurableSet (A i) := hG.inter (hU.preimage (hf i))
  have hd (i) : MeasurableSet (D i) :=
    ((ha i).preimage measurable_fst).inter
      (measurableSet_le (((hf i).comp measurable_fst).dist measurable_snd) measurable_const)
  have hdis : (↑(univ : Finset ι) : Set ι).PairwiseDisjoint D := by
    intro i _ j _ hij
    refine Set.disjoint_left.mpr ?_
    rintro ⟨ω,z⟩ ⟨⟨hg,_⟩,hi⟩ ⟨_,hj⟩
    apply (hsep ω hg i j hij).not_ge
    apply (dist_triangle _ z _).trans
    rw [dist_comm z]
    exact (add_le_add hi hj).trans (by linarith)
  have he (i) : (μ.prod ν).real (D i) = w * μ.real (A i) := by
    have hs : (fun ω => ν (Prod.mk ω ⁻¹' D i)) =
        (A i).indicator (fun _ => ENNReal.ofReal w) := by
      funext ω
      by_cases h : ω ∈ A i
      · rw [indicator_of_mem h]
        have hx : Prod.mk ω ⁻¹' D i = closedBall (f i ω) r := by
          ext z
          simp [D,h,dist_comm z]
        rw [hx,show ν = volume.restrict T from rfl, Measure.restrict_apply measurableSet_closedBall,
          inter_eq_left.mpr (closedBall_subset_cthickening (show f i ω ∈ U from h.2) _),hball]
      · simp [D,Set.preimage,h]
    rw [measureReal_def,Measure.prod_apply (hd i),hs,lintegral_indicator_const (ha i),
      ENNReal.toReal_mul,ENNReal.toReal_ofReal hw.le,measureReal_def]
  let E := ⋃ i ∈ (univ : Finset ι), D i
  have hm : MeasurableSet E := MeasurableSet.biUnion (Finset.finite_toSet _).countable (fun i _ => hd i)
  have hE : (μ.prod ν) E ≤ ENNReal.ofReal (C*w*V) := by
    rw [Measure.prod_apply_symm hm,ENNReal.ofReal_mul (by positivity)]
    apply le_trans _ (mul_le_mul_right hv (ENNReal.ofReal (C*w)))
    rw [← lintegral_const]
    apply lintegral_mono
    intro z
    apply (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (by positivity)).mpr
    apply le_trans _ (hloc z)
    apply measureReal_mono _ (measure_ne_top _ _)
    intro ω h
    obtain ⟨i,_,⟨hg,hu⟩,hi⟩ := mem_iUnion₂.mp (show (ω,z) ∈ E from h)
    exact ⟨hg,i,hu,hi⟩
  have hE' : (μ.prod ν).real E ≤ C*w*V :=
    (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (by positivity)).mp hE
  unfold E at hE'
  rw [measureReal_biUnion_finset hdis (fun i _ => hd i)] at hE'
  simp_rw [he,← Finset.mul_sum] at hE'
  have hc : ∑ i, μ.real (A i) ≤ C*V := by
    apply (mul_le_mul_iff_right₀ hw).mp
    exact hE'.trans (le_of_eq (by ring))
  apply le_trans (b := ∑ i, (μ.real (A i)+μ.real Gᶜ))
  · refine Finset.sum_le_sum fun i _ => le_trans ?_ (measureReal_union_le _ _)
    apply measureReal_mono _ (measure_ne_top _ _)
    exact fun ω h => if hg : ω ∈ G then Or.inl ⟨hg,h⟩ else Or.inr hg
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul]
  exact add_le_add_left hc _
end TwoPoint.Uniform
