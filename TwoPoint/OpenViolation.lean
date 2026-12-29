import TwoPoint.ArithmeticLike

/-! Measurability for Lemma 3.2. A strict violation of the restricted
lattice inequalities is open in the candidate direction. Projection of
a locally closed witness set is Borel in these finite-dimensional spaces. -/
noncomputable section
open MeasureTheory Real Set Topology Filter
namespace TwoPoint
variable {n : ℕ}

theorem measurable_projection {X Y : Type*} [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [TopologicalSpace Y]
    [LocallyCompactSpace Y] [SecondCountableTopology Y] {S : Set Y}
    (hs : IsLocallyClosed S) {f : Y → X} (hf : Continuous f) :
    MeasurableSet (f '' S) := by
  have h : IsSigmaCompact S := by
    let : LocallyCompactSpace S := hs.locallyCompactSpace
    exact isSigmaCompact_iff_sigmaCompactSpace.mpr inferInstance
  obtain ⟨K,hk,he⟩ := h.image hf
  rw [← he]
  exact MeasurableSet.iUnion fun i => (hk i).isClosed.measurableSet

def goodDirection (p : Tolerances) (v : Vec n) :=
  ∀ I : Finset (Fin n), ((Iᶜ).card : ℝ) ≤ 2*p.μ*n →
    p.ρ ≤ partNorm I v ∧ ∀ u : ℝ, 0 < u → u ≤ exp (p.b*n) →
      min (p.γ*u) (p.α*√(n:ℝ)) ≤ √(∑ i ∈ I, tor (u*v i/partNorm I v)^2)

theorem continuous_partNorm (I : Finset (Fin n)) : Continuous (partNorm I) := by
  simp_rw [show partNorm I = (fun v => ‖cut I v‖) from funext (partNorm_eq I)]
  exact (cut I).continuous_of_finiteDimensional.norm

theorem violation_open (p : Tolerances) :
    IsOpen {v : Vec n | ¬ goodDirection p v} := by
  apply isOpen_iff_mem_nhds.mpr
  intro v hv
  change ¬ goodDirection p v at hv
  unfold goodDirection at hv
  push Not at hv
  obtain ⟨I,hI,h⟩ := hv
  by_cases hm : p.ρ ≤ partNorm I v
  · obtain ⟨u,hu,hu',hf⟩ := h hm
    have hp := p.positive.2.1.trans_le hm
    let g := fun w : Vec n => √(∑ i ∈ I, tor (u*w i/partNorm I w)^2)
    have hc : ContinuousAt g v := by
      apply ContinuousAt.sqrt
      apply tendsto_finsetSum
      intro i _
      have hi : Continuous (fun w : Vec n => u*w i) :=
        continuous_const.mul (PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) i)
      exact (tor_lipschitz.continuous.continuousAt.comp
        (hi.continuousAt.div (continuous_partNorm I).continuousAt hp.ne')).pow 2
    filter_upwards [hc.eventually (gt_mem_nhds hf)] with w hw
    exact fun h' => (not_le.mpr hw) ((h' I hI).2 u hu hu')
  · filter_upwards [(continuous_partNorm I).continuousAt.eventually
      (gt_mem_nhds (lt_of_not_ge hm))] with w hw
    exact fun h' => (not_le.mpr hw) (h' I hI).1
end TwoPoint
