import TwoPoint.SpanWitness
import TwoPoint.FromArithmetic

/-! Theorem 3.1. All constants are chosen before the matrix dimension
and forcing vector. The only stochastic assumptions are those of EntryLaw. -/
noncomputable section
open Real MeasureTheory Filter
namespace TwoPoint

theorem theorem31 (B K : ℝ) (hK : 0 ≤ K) : Theorem31 B K := by
  let R := 2*threshold B
  have hR : 0 < R := by unfold R threshold; positivity
  obtain ⟨δ,η,A,M,hδ,hη,_,hM,U,hU,c,hc,hsp⟩ := lemma102 B K hK
  obtain ⟨P⟩ := counting_plan B hδ hη hR hM
  let D := CountingPlan.totalCost δ η M
  have hD : 0 < D := by
    have := gridFactor_pos (spreadScale_pos hδ hη)
    unfold D CountingPlan.totalCost
    positivity
  let q := min 1 c
  have hq : 0 < q := by unfold q; positivity
  refine ⟨P.tolerances,bound_large (C := 2+U+2*D) (by linarith) hq ?_ ?_⟩
  · rintro s _ _ ⟨w,hw,rfl,rfl⟩
    exact ⟨measureReal_le_one,le_rfl⟩
  filter_upwards [P.ready_eventually] with n hn
  rintro s he _ _ ⟨w,hw,rfl,rfl⟩
  have hs := hn s he
  let E := {ω | R*√s.N < ‖s.op ω‖}
  let F := {ω | ¬ (Spread (s.normalized ω) w K δ η ∧ SpansBounded (s.normalized ω) w K A M)}
  let G := {ω | ‖s.op ω‖ ≤ R*√s.N ∧ Spread (s.normalized ω) w K δ η ∧
    SpansBounded (s.normalized ω) w K A M ∧ ¬ GoodSpans P.tolerances (s.normalized ω) w K}
  have hsub : {ω | ¬ GoodSpans P.tolerances (s.normalized ω) w K} ⊆ E ∪ (F ∪ G) := by
    intro ω hω
    by_cases ho : ω ∈ E
    · exact Or.inl ho
    by_cases hf : ω ∈ F
    · exact Or.inr (Or.inl hf)
    have hh : Spread (s.normalized ω) w K δ η ∧ SpansBounded (s.normalized ω) w K A M :=
      not_not.mp hf
    exact Or.inr (Or.inr ⟨le_of_not_gt ho,hh.1,hh.2,hω⟩)
  have h₁ : s.μ.real E ≤ 2*err q s.N :=
    (op_tail s).trans (mul_le_mul_of_nonneg_left (err_mono
      ((min_le_left _ _).trans (by norm_num)) s.positive.le) (by norm_num))
  have h₂ : s.μ.real F ≤ U*err q s.N := by
    have hh := hsp s _ 0 ⟨w,hw,rfl,rfl⟩
    rw [zero_add] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left (err_mono (min_le_right _ _) s.positive.le)
      (by linarith))
  have h₃ : s.μ.real G ≤ 2*D*err q s.N :=
    (P.count_spans s hs hw K A).trans (mul_le_mul_of_nonneg_left
      (err_mono ((min_le_left _ _).trans (by norm_num)) s.positive.le) (by positivity))
  apply (measureReal_mono hsub (measure_ne_top _ _)).trans
  apply (measureReal_union_le E (F ∪ G)).trans
  rw [← he]
  linarith [measureReal_union_le (μ := s.μ) F G]

theorem arithmetic_input (B : ℝ) : ArithmeticInput B := by
  intro K hK
  exact theorem31 B K (le_trans (by unfold threshold; positivity) hK)

theorem results (B : ℝ) : Results B := from_arithmetic (arithmetic_input B)

theorem Paper.statements (B : ℝ) : Paper.Statements B :=
  Paper.from_arithmetic (arithmetic_input B)

end TwoPoint
