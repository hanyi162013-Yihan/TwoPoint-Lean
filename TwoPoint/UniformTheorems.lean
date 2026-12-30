import TwoPoint.UniformInput
import TwoPoint.RevisedResults
import TwoPoint.DirectSimplicity

/-! The uniform statements of the December 30 revision.
All estimates hold for every admissible entry law. -/
noncomputable section
open MeasureTheory Real Metric Set
namespace TwoPoint.Uniform
open Paper

theorem proposition11 (B : ℝ) :
    ∃ C c : ℝ, 1 ≤ C ∧ 0 < c ∧ ∀ (s : Sample B) (a t : ℝ), 0 ≤ t →
    s.μ.real {ω | d s ω a ≤ t} ≤ (∫ ω, (pointCount (s.eig ω) (√s.N*a) t : ℝ) ∂s.μ) ∧
    (∫ ω, (pointCount (s.eig ω) (√s.N*a) t : ℝ) ∂s.μ) ≤ C*t+C*exp (-c*s.N) :=
  proposition11_of_windows (disjoint_windows B)

theorem theorem12 (B : ℝ) :
    ∃ C c : ℝ, 1 ≤ C ∧ 0 < c ∧ ∀ (s : Sample B) (a b t u : ℝ), 0 ≤ t → 0 ≤ u →
    (s.μ.real (distinctHit s (√s.N*a) (√s.N*b) t u) ≤ C*t*u+C*exp (-c*s.N)) ∧
    (s.μ.real {ω | d s ω a ≤ t ∧ d s ω b ≤ u} ≤
      C*(t*u+√s.N*volume.real (interval s a t ∩ interval s b u))+C*exp (-c*s.N)) ∧
    (a ≠ b → s.μ.real {ω | d s ω a ≤ t ∧ d s ω b ≤ u} ≤
      C*(min 1 (√s.N*|a-b|))⁻¹*t*u+C*exp (-c*s.N)) :=
  theorem12_of_windows (disjoint_windows B)

theorem corollary13 (B : ℝ) :
    ∃ C c : ℝ, 1 ≤ C ∧ 0 < c ∧ ∀ (s : Sample B) (Δ σ a b t u : ℝ),
    0 < Δ → 0 ≤ σ → σ ≤ 1 → Δ*s.N^(σ-1/2:ℝ) ≤ |a-b| → 0 ≤ t → 0 ≤ u →
    s.μ.real {ω | d s ω a ≤ t ∧ d s ω b ≤ u} ≤
      C*max 1 Δ⁻¹*t*u+C*exp (-c*s.N) :=
  corollary13_of_windows (disjoint_windows B)

theorem theorem14 (B : ℝ) :
    ∃ C a c : ℝ, 1 ≤ C ∧ 0 < a ∧ 0 < c ∧ ∀ s : Sample B,
    (∀ U : Set ℝ, MeasurableSet U →
      ENNReal.ofReal (α₁ s U) ≤ ENNReal.ofReal C * volume (cthickening (err a s.N) U) +
        ENNReal.ofReal (C*err c s.N)) ∧
    (∀ U : Set (ℝ × ℝ), MeasurableSet U →
      ENNReal.ofReal (α₂ s U) ≤ ENNReal.ofReal C * volume (cthickening (err a s.N) U) +
        ENNReal.ofReal (C*err c s.N)) :=
  theorem14_of_windows (disjoint_windows B)

theorem corollary15 (B : ℝ) :
    ∃ C c : ℝ, 1 ≤ C ∧ 0 < c ∧ ∀ (s : Sample B) (ε : ℝ), 0 ≤ ε →
      s.μ.real {ω | gapMin s ω univ ≤ ↑(ε*s.N^(-3/2:ℝ))} ≤
        C*ε+C*exp (-c*s.N) :=
  corollary15_of_windows (disjoint_windows B)

theorem corollary16 (B : ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∀ A : ℝ, 0 ≤ A → ∃ C : ℝ, 1 ≤ C ∧
    ∀ (s : Sample B) (b D ε : ℝ), |b| ≤ A → 0 ≤ ε →
    s.μ.real {ω | ∃ i j, i ≠ j ∧ |eigen s ω i+b*eigen s ω j-D| ≤ ε*s.N^(-3/2:ℝ)} ≤
      C*ε+C*exp (-c*s.N) :=
  corollary16_of_windows (disjoint_windows B)

theorem corollary15_simple (B : ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ c : ℝ, 0 < c ∧ ∀ s : Sample B,
    s.μ.real {ω | ∃ i j : s.Index, i ≠ j ∧ singular s ω i = singular s ω j} ≤
      C*exp (-c*s.N) :=
  Paper.direct_simple B

end TwoPoint.Uniform
