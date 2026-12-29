import TwoPoint.GoodFrame
import TwoPoint.FrameMoment

/-! The two Gaussian blocks for (12.5), in unscaled coordinates. The
first block is indexed by rows and the second block by columns. -/
noncomputable section
open Real MeasureTheory ProbabilityTheory Finset Filter
namespace TwoPoint
variable {d l r : ℕ} {B N K m M t : ℝ}

abbrev RawFrame (d l r : ℕ) := (Fin d → Vec r) × (Fin r → Vec l)
abbrev frameLaw (d l r : ℕ) := (gaussianColumns d r).prod (gaussianColumns r l)
def rawWeight (ν : EntryLaw B) (N t : ℝ) (Z : RawFrame d l r) :=
  frameWeight ν (scaleFrame N Z.1) Z.2 N t

theorem rawWeight_measurable (ν : EntryLaw B) (N t : ℝ) :
    Measurable (rawWeight (d := d) (l := l) (r := r) ν N t) := by
  have h : Continuous (fun z : RawFrame d l r × (Fin l → Col d) =>
      frameIntegrand (scaleFrame N z.1.1) z.1.2 N t z.2) :=
    frameIntegrand_continuous N t (by unfold scaleFrame; fun_prop) (by fun_prop) continuous_snd
  exact (h.stronglyMeasurable.integral_prod_right (ν := LazyMatrix ν l d)).measurable

theorem rawWeight_range (ν : EntryLaw B) (hN : 0 < N) (t : ℝ) (Z : RawFrame d l r) :
    0 ≤ rawWeight ν N t Z ∧ rawWeight ν N t Z ≤ 1 := by
  have h := frameIntegrand_range (scaleFrame N Z.1) Z.2 hN t
  refine ⟨integral_nonneg (fun P => (h P).1),?_⟩
  have hh := integral_mono (frameIntegrand_integrable (scaleFrame N Z.1) Z.2 hN t
    (μ := LazyMatrix ν l d)) (integrable_const (1:ℝ)) (fun P => (h P).2)
  simpa [rawWeight,frameWeight] using hh

theorem rawWeight_square (ν : EntryLaw B) (hN : 0 < N) (t : ℝ)
    {μ : Measure (RawFrame d l r)} [IsFiniteMeasure μ] :
    Integrable (fun Z => rawWeight ν N t Z ^ 2) μ := by
  apply bounded_integrable ((rawWeight_measurable ν N t).pow_const 2).stronglyMeasurable
  intro Z
  have h := rawWeight_range ν hN t Z
  exact ⟨sq_nonneg _,pow_le_one₀ h.1 h.2⟩

def goodRegion (l : ℕ) (N K m : ℝ) (E : Set (Fin d → Vec r)) : Set (RawFrame d l r) :=
  {Z | Z.1 ∉ E ∧ FrameRegular N K m Z.1}

theorem goodRegion_measurable {E : Set (Fin d → Vec r)} (hE : MeasurableSet E) :
    MeasurableSet (goodRegion l N K m E) :=
  (hE.compl.inter (frameRegular_closed N K m).measurableSet).preimage measurable_fst

theorem integrated_moment (ν : EntryLaw B) (hN : 0 < N) {E : Set (Fin d → Vec r)}
    (hE : MeasurableSet E) (hM : 0 ≤ M)
    (h : ∀ G ∉ E, FrameRegular N K m G →
      (∫ Y, frameWeight ν (scaleFrame N G) Y N t ^ 2 ∂gaussianColumns r l) ≤ M) :
    (∫ Z in goodRegion l N K m E, rawWeight ν N t Z ^ 2 ∂frameLaw d l r) ≤ M := by
  rw [← integral_indicator (goodRegion_measurable hE)]
  have hi := (rawWeight_square ν hN t (μ := frameLaw d l r)).indicator
    (goodRegion_measurable (l := l) (N := N) (K := K) (m := m) hE)
  rw [integral_prod _ hi]
  apply le_trans (b := ∫ _ : Fin d → Vec r, M ∂gaussianColumns d r)
  · apply integral_mono hi.integral_prod_left (integrable_const _)
    intro G
    by_cases hx : G ∉ E ∧ FrameRegular N K m G
    · have hy (Y : Fin r → Vec l) : (G,Y) ∈ goodRegion l N K m E := hx
      simp_rw [Set.indicator_of_mem (hy _)]
      exact h G hx.1 hx.2
    · have hy (Y : Fin r → Vec l) : (G,Y) ∉ goodRegion l N K m E := hx
      simp_rw [Set.indicator_of_notMem (hy _)]
      simpa using hM
  · simp
end TwoPoint
