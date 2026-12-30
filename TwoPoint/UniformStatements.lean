import TwoPoint.OriginalWindows

/-! Section 1 of the December 30 paper in the original coordinates.
The closed windows include their endpoints. The factorial measures
are written as expectations of counts of ordered tuples. -/
noncomputable section
open MeasureTheory Real Metric Set
namespace TwoPoint.Uniform
open Paper

structure Statements (B : ℝ) : Prop where
  one :
    ∃ C c : ℝ, 1 ≤ C ∧ 0 < c ∧ ∀ (s : Sample B) (a t : ℝ), 0 ≤ t →
    s.μ.real {ω | d s ω a ≤ t} ≤ (∫ ω, (intervalCount s ω a t : ℝ) ∂s.μ) ∧
    (∫ ω, (intervalCount s ω a t : ℝ) ∂s.μ) ≤ C*t+C*exp (-c*s.N)
  two :
    ∃ C c : ℝ, 1 ≤ C ∧ 0 < c ∧ ∀ (s : Sample B) (a b t u : ℝ), 0 ≤ t → 0 ≤ u →
    (s.μ.real {ω | ∃ i j, i ≠ j ∧ eigen s ω i ∈ interval s a t ∧ eigen s ω j ∈ interval s b u} ≤ C*t*u+C*exp (-c*s.N)) ∧
    (s.μ.real {ω | 1 ≤ intervalCount s ω a t ∧ 1 ≤ intervalCount s ω b u} =
      s.μ.real {ω | least s ω a ≤ t/√s.N ∧ least s ω b ≤ u/√s.N}) ∧
    (s.μ.real {ω | d s ω a ≤ t ∧ d s ω b ≤ u} ≤
      C*(t*u+√s.N*volume.real (interval s a t ∩ interval s b u))+C*exp (-c*s.N)) ∧
    (a ≠ b → s.μ.real {ω | d s ω a ≤ t ∧ d s ω b ≤ u} ≤
      C*(min 1 (√s.N*|a-b|))⁻¹*t*u+C*exp (-c*s.N))
  separated :
    ∃ C c : ℝ, 1 ≤ C ∧ 0 < c ∧ ∀ (s : Sample B) (Δ σ a b t u : ℝ),
    0 < Δ → 0 ≤ σ → σ ≤ 1 → Δ*s.N^(σ-1/2:ℝ) ≤ |a-b| → 0 ≤ t → 0 ≤ u →
    s.μ.real {ω | d s ω a ≤ t ∧ d s ω b ≤ u} ≤
      C*max 1 Δ⁻¹*t*u+C*exp (-c*s.N)
  factorial :
    ∃ C a c : ℝ, 1 ≤ C ∧ 0 < a ∧ 0 < c ∧ ∀ s : Sample B,
    (∀ U : Set ℝ, MeasurableSet U →
      ENNReal.ofReal (∫ ω, count (levels s) U ω ∂s.μ) ≤ ENNReal.ofReal C * volume (cthickening (err a s.N) U) +
        ENNReal.ofReal (C*err c s.N)) ∧
    (∀ U : Set (ℝ × ℝ), MeasurableSet U →
      ENNReal.ofReal (∫ ω, count (orderedPair s) U ω ∂s.μ) ≤ ENNReal.ofReal C * volume (cthickening (err a s.N) U) +
        ENNReal.ofReal (C*err c s.N))
  gap :
    ∃ C c : ℝ, 1 ≤ C ∧ 0 < c ∧ ∀ (s : Sample B) (ε : ℝ), 0 ≤ ε →
      s.μ.real {ω | gapMin s ω univ ≤ ↑(ε*s.N^(-3/2:ℝ))} ≤
        C*ε+C*exp (-c*s.N)
  simple :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ c : ℝ, 0 < c ∧ ∀ s : Sample B,
    s.μ.real {ω | ∃ i j : s.Index, i ≠ j ∧ singular s ω i = singular s ω j} ≤
      C*exp (-c*s.N)
  affine :
    ∃ c : ℝ, 0 < c ∧ ∀ A : ℝ, 0 ≤ A → ∃ C : ℝ, 1 ≤ C ∧
    ∀ (s : Sample B) (b D ε : ℝ), |b| ≤ A → 0 ≤ ε →
    s.μ.real {ω | ∃ i j, i ≠ j ∧ |eigen s ω i+b*eigen s ω j-D| ≤ ε*s.N^(-3/2:ℝ)} ≤
      C*ε+C*exp (-c*s.N)
  lower :
    ∃ t₀ c : ℝ, 0 < t₀ ∧ 0 < c ∧ ∀ (s : Sample B) (t : ℝ), 1/s.N ≤ t → t ≤ t₀ →
    (∃ a : ℝ, |a| ≤ √s.N ∧ c*t ≤ s.μ.real {ω | d s ω a ≤ t}) ∧
    (∃ a b : ℝ, |a| ≤ √s.N ∧ |b| ≤ √s.N ∧ 1/√s.N ≤ |a-b| ∧
      c*t^2 ≤ s.μ.real {ω | d s ω a ≤ t ∧ d s ω b ≤ t}) ∧
    (∃ a b : ℝ, |a| ≤ √s.N ∧ |b| ≤ √s.N ∧ |a-b| = t/√s.N ∧
      c*t ≤ s.μ.real {ω | d s ω a ≤ t ∧ d s ω b ≤ t})

theorem statements (B : ℝ) : Statements B where
  one := by simpa only [intervalCount_eq] using proposition11 B
  two := by
    obtain ⟨C,c,hC,hc,h⟩ := theorem12 B
    refine ⟨C,c,hC,hc,?_⟩
    intro s a b t u ht hu
    obtain ⟨hf,hg⟩ := h s a b t u ht hu
    rw [labelled_eq,hit_two]
    exact ⟨hf,rfl,hg⟩
  separated := corollary13 B
  factorial := by
    obtain ⟨C,a,c,hC,ha,hc,h⟩ := theorem14 B
    refine ⟨C,a,c,hC,ha,hc,fun s => ⟨?_,?_⟩⟩
    · intro U hU
      rw [← mass_eq_expectation _ _ (measurable_levels s) hU]
      exact (h s).1 U hU
    intro U hU
    rw [← mass_eq_expectation _ _ (measurable_orderedPair s) hU]
    exact (h s).2 U hU
  gap := corollary15 B
  simple := corollary15_simple B
  affine := corollary16 B
  lower := proposition17 B

end TwoPoint.Uniform
