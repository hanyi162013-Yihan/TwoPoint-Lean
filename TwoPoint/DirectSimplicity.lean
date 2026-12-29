import TwoPoint.GapMinimum

/-! A shorter route to (1.7) and simplicity. This entry point uses
Theorem 3.1 at a single shift bound. It bypasses the bulk local law and
the iteration of the two-point estimate. -/
noncomputable section
open Real MeasureTheory Set
namespace TwoPoint.Paper

theorem direct_full (B : ℝ) : fullGaps B ∧ Simplicity B :=
  full_from_arithmetic (TwoPoint.theorem31 B (2*threshold B+2) (by unfold threshold; positivity))

theorem direct_gap (B : ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ c : ℝ, 0 < c ∧ ∀ (s : Sample B) (ε : ℝ), 0 ≤ ε →
    s.μ.real {ω | gapMin s ω (Ici 0) ≤ ↑(ε*s.N^(-3/2 : ℝ))} ≤
      C*s.N^(18/5 : ℝ)*ε^(4/285 : ℝ) + C*exp (-c*s.N) := by
  obtain ⟨C,hC,c,hc,h⟩ := (direct_full B).1
  refine ⟨C,hC,c,hc,?_⟩
  intro s ε hε
  rw [← gapEvent_eq_min,mul_assoc,← mul_add]
  apply le_trans _ (h s _ _ ⟨ε,hε,rfl,rfl⟩)
  apply measureReal_mono _ (measure_ne_top _ _)
  rintro ω ⟨i,j,he,_,_,hd⟩
  exact ⟨i,j,he,trivial,trivial,hd⟩

theorem direct_simple (B : ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ c : ℝ, 0 < c ∧ ∀ s : Sample B,
    s.μ.real {ω | ∃ i j : s.Index, i ≠ j ∧ singular s ω i = singular s ω j} ≤
      C*exp (-c*s.N) := by
  obtain ⟨C,hC,c,hc,h⟩ := (direct_full B).2
  refine ⟨C,hC,c,hc,?_⟩
  intro s
  rw [← repeated_eq]
  simpa only [zero_add,err] using h s _ _ ⟨rfl,rfl⟩

end TwoPoint.Paper
