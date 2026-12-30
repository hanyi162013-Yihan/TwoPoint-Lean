import TwoPoint.SpectralBorel
import TwoPoint.BulkWidth

/-! Ordered factorial measures in spacing units for k = 1 and k = 2.
The two coordinates use the product metric (maximum norm). Labels are
different even when some sampled eigenvalues are equal. -/
noncomputable section
open MeasureTheory Set Metric Real
namespace TwoPoint.Uniform
variable {B : ℝ} (s : Sample B)

abbrev PairLabel := {ij : Fin s.n × Fin s.n // ij.1 ≠ ij.2}
def levels (i : Fin s.n) (ω : s.Ω) := s.eig ω i
def orderedPair (ij : PairLabel s) (ω : s.Ω) :=
  (s.eig ω ij.val.1, s.eig ω ij.val.2)

theorem measurable_levels (i : Fin s.n) : Measurable (levels s i) :=
  measurable_const.mul (Paper.measurable_eigen s i)

theorem measurable_orderedPair (i : PairLabel s) : Measurable (orderedPair s i) :=
  (measurable_levels s _).prodMk (measurable_levels s _)

theorem pair_card : (Fintype.card (PairLabel s) : ℝ) ≤ s.N^2 := by
  have h := Fintype.card_subtype_le (fun ij : Fin s.n × Fin s.n => ij.1 ≠ ij.2)
  rw [Fintype.card_prod,Fintype.card_fin,← pow_two] at h
  exact_mod_cast h

section
variable {Ω X ι : Type*} [MeasurableSpace Ω]
  [Fintype ι] (μ : Measure Ω) [IsProbabilityMeasure μ] (f : ι → Ω → X)

def mass (U : Set X) := ∑ i, μ.real (f i ⁻¹' U)
def count (U : Set X) (ω : Ω) := ∑ i, U.indicator (fun _ => (1:ℝ)) (f i ω)
def occurs (U : Set X) : Set Ω := {ω | ∃ i, f i ω ∈ U}

theorem mass_eq_expectation [MeasurableSpace X] (hf : ∀ i, Measurable (f i)) {U : Set X}
    (hU : MeasurableSet U) : mass μ f U = ∫ ω, count f U ω ∂μ := by
  have h (i : ι) : (fun ω => U.indicator (fun _ => (1:ℝ)) (f i ω)) =
      (f i ⁻¹' U).indicator 1 := by
    ext ω
    by_cases hx : f i ω ∈ U <;> simp [hx]
  have hi (i : ι) : Integrable (fun ω => U.indicator (fun _ => (1:ℝ)) (f i ω)) μ := by
    rw [h]
    exact (integrable_const _).indicator (hU.preimage (hf i))
  unfold count mass
  rw [integral_finsetSum _ (fun i _ => hi i)]
  exact Finset.sum_congr rfl fun i _ => by rw [h,integral_indicator_one (hU.preimage (hf i))]

theorem occurs_le_mass (U : Set X) : μ.real (occurs f U) ≤ mass μ f U := by
  apply le_trans _ (measureReal_biUnion_finset_le Finset.univ (fun i => f i ⁻¹' U))
  exact measureReal_mono (fun _ ⟨i,h⟩ => mem_iUnion₂.mpr ⟨i,Finset.mem_univ _,h⟩)
    (measure_ne_top _ _)

theorem mass_le_card (U : Set X) : mass μ f U ≤ Fintype.card ι := by
  simpa [mass] using (Finset.sum_le_sum (s := Finset.univ) fun (i : ι) _ =>
    (measureReal_le_one (μ := μ) (s := f i ⁻¹' U)))

theorem mass_mono {U V : Set X} (h : U ⊆ V) : mass μ f U ≤ mass μ f V :=
  Finset.sum_le_sum fun _ _ => measureReal_mono (preimage_mono h) (measure_ne_top _ _)
end

def α₁ := mass s.μ (levels s)
def α₂ := mass s.μ (orderedPair s)

theorem expected_count (x t : ℝ) :
    α₁ s (closedBall x t) = ∫ ω, (pointCount (s.eig ω) x t : ℝ) ∂s.μ := by
  rw [α₁,mass_eq_expectation _ _ (measurable_levels s) measurableSet_closedBall]
  apply integral_congr_ae
  filter_upwards with ω
  simp [count,pointCount,levels,Set.indicator,Real.dist_eq,Finset.sum_boole]

theorem occurs_one (x t : ℝ) :
    occurs (levels s) (closedBall x t) = s.hit x t := by
  ext ω
  simp [occurs,levels,Sample.hit,Real.dist_eq]

def distinctHit (x y t u : ℝ) : Set s.Ω :=
  {ω | ∃ i j, i ≠ j ∧ |s.eig ω i-x| ≤ t ∧ |s.eig ω j-y| ≤ u}

theorem occurs_two (x y t u : ℝ) :
    occurs (orderedPair s) (closedBall x t ×ˢ closedBall y u) =
      distinctHit s x y t u := by
  ext ω
  simp only [occurs,mem_ofPred_eq,orderedPair,mem_prod,mem_closedBall,Real.dist_eq,distinctHit]
  constructor
  · rintro ⟨⟨⟨i,j⟩,h⟩,h'⟩
    exact ⟨i,j,h,h'⟩
  · rintro ⟨i,j,h,h'⟩
    exact ⟨⟨(i,j),h⟩,h'⟩

/-- Testing against every real upper bound on the volume includes sets
of infinite volume, for which the desired inequality holds automatically. -/
def VolumeBound {X : Type*} [MetricSpace X] [MeasureSpace X]
    (α : Set X → ℝ) (C r e : ℝ) :=
  ∀ (U : Set X), MeasurableSet U → ∀ V : ℝ, 0 ≤ V →
    volume (cthickening r U) ≤ ENNReal.ofReal V → α U ≤ C*(V+e)

structure FactorialBound (B : ℝ) where
  C : ℝ
  a : ℝ
  c : ℝ
  one : 1 ≤ C
  radius : 0 < a
  rate : 0 < c
  first : ∀ s : Sample B, VolumeBound (α₁ s) C (err a s.N) (err c s.N)
  second : ∀ s : Sample B, VolumeBound (α₂ s) C (err a s.N) (err c s.N)
end TwoPoint.Uniform
