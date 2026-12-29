import TwoPoint.Consequences
import TwoPoint.Rademacher

/-! Instantiations with an arbitrary probability space. The sign law has
mean zero, second moment one and moment constant B = 1. -/
noncomputable section
open Real ProbabilityTheory MeasureTheory
namespace TwoPoint.Paper
variable {Ω : Type*} [MeasurableSpace Ω]

omit [MeasurableSpace Ω] in
theorem draw_entry {B : ℝ} (s : Sample B) (X : s.Upper → Ω → ℝ) (ω : Ω)
    (i j : Fin s.n) (hij : i ≤ j) :
    s.matrix (draw X ω) i j = X ⟨(i,j),hij⟩ ω := by
  simp [Sample.matrix,draw,Sample.mirror,min_eq_left hij,max_eq_right hij]

/-- The two-location estimate for an arbitrary iid upper triangle. -/
theorem iid_pair (B : ℝ) {κ Δ : ℝ} (hκ : 0 < κ) (hk : κ < 2) (hΔ : 0 < Δ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ c : ℝ, 0 < c ∧ ∀ (s : Sample B)
    (P : Measure Ω) (X : s.Upper → Ω → ℝ), iIndepFun X P →
    (∀ i, HasLaw (X i) s.law.μ P) → ∀ a b t u : ℝ,
    |a| ≤ (2-κ)*√s.N → |b| ≤ (2-κ)*√s.N → Δ/√s.N ≤ |a-b| → 0 ≤ t → 0 ≤ u →
    P.real {ω | d s (draw X ω) a ≤ t ∧ d s (draw X ω) b ≤ u} ≤
      C*t*u + C*exp (-c*s.N) := by
  obtain ⟨C,hC,c,hc,h⟩ := separated_pair B hκ hk hΔ
  refine ⟨C,hC,c,hc,?_⟩
  intro s P X hX hl a b t u ha hb hd ht hu
  rw [transfer_pair hX hl]
  exact h s a b t u ha hb hd ht hu

def signs (n : ℕ) (hn : 0 < n) : Sample 1 := ⟨n,hn,signLaw⟩

/-- For independent fair signs, the probability of *any* repeated
singular value is exponentially small, uniformly in dimension. -/
theorem bernoulli_simple :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ) (hn : 0 < n)
    (P : Measure Ω) (X : (signs n hn).Upper → Ω → ℝ), iIndepFun X P →
    (∀ i, HasLaw (X i) signMeasure P) →
    P.real {ω | ∃ i j : (signs n hn).Index, i ≠ j ∧
      singular (signs n hn) (draw X ω) i = singular (signs n hn) (draw X ω) j} ≤
      C*exp (-c*n) := by
  obtain ⟨C,hC,c,hc,h⟩ := corollary15_simple 1
  refine ⟨C,hC,c,hc,?_⟩
  intro n hn P X hX hl
  let s := signs n hn
  have he := transfer_simple (s := s) hX hl
  rw [repeated_eq] at he
  exact le_trans (le_of_eq he) (h s)

end TwoPoint.Paper
