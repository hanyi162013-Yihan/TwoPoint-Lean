import TwoPoint.FiberResidual

/-! Uniform constants for the bounded window. Lemmas 2.1 and 3.2
are the only probabilistic inputs to the choice of parameters. -/
noncomputable section
open MeasureTheory Real Filter
namespace TwoPoint

variable {B K : ℝ}

def ColumnParameters.first (P : ColumnParameters) (B K : ℝ) :=
  macroRateOne B P.q P.p (2*threshold B) K
def ColumnParameters.second (P : ColumnParameters) (B K : ℝ) :=
  macroRateTwo B P.q P.p (2*threshold B) K

def Sample.goodBounded (s : Sample B) (P : ColumnParameters) (K : ℝ) (ω : s.Ω) :=
  s.ready ω P K ∧ s.Macro (2*threshold B) ω

structure ColumnSetup (B K : ℝ) where
  P : ColumnParameters
  C : ℝ
  c : ℝ
  hK : 0 < K
  hC : 1 ≤ C
  hc : 0 < c
  rows : ∀ s : Sample B, s.μ.real {ω | ¬ Delocalized (s.normalized ω) P.b} ≤ C*err c s.N
  minor : ∀ m : Sample B, frequencyRoom B P.p m.N →
    m.μ.real {ω | ¬ m.goodBounded P K ω} ≤ C*err c m.N
  hlin : P.linCost B ≤ C
  hpair : P.pairCost B ≤ C
  hone : P.cost B (P.first B K) 1 ≤ C
  htwo : P.cost B (P.second B K) 2 ≤ C
  rlin : c ≤ P.linRate B
  rone : c ≤ P.rate B (P.first B K)
  rtwo : c ≤ P.rate B (P.second B K)
  cut : c ≤ P.p.b/2

theorem column_setup (hK : 2*threshold B ≤ K) (D : Lemma21 B) (H : Theorem31 B K) :
    Nonempty (ColumnSetup B K) := by
  obtain ⟨b,hb,W,hW,u,hu,hD⟩ := D
  obtain ⟨p,q,M,d,hq,hμ,hq',hM,hd,hm⟩ := lemma32 hK H
  let P : ColumnParameters := ⟨p,q,M,d,b,hq,by linarith,hμ,by linarith,hd,hb⟩
  have ha : 0 < 2*threshold B := by unfold threshold; positivity
  have hk := ha.trans_le hK
  have hp : 0 < P.p.b := P.p.positive.2.2.2.2
  have h₁ : 0 < P.rate B (P.first B K) := P.rate_pos B (macroRateOne_pos P B ha hk)
  have h₂ : 0 < P.rate B (P.second B K) := P.rate_pos B (macroRateTwo_pos P B ha hk)
  let C := max (max W (M+5)) (max (max (P.linCost B) (P.pairCost B))
    (max (P.cost B (P.first B K) 1) (P.cost B (P.second B K) 2)))
  let c := min (min (min u d) (min (macroRate B) (P.p.b/2)))
    (min (P.linRate B) (min (P.rate B (P.first B K)) (P.rate B (P.second B K))))
  have hc : 0 < c := by
    have := P.linRate_pos B
    have := macroRate_pos B
    unfold c
    positivity
  have hCW : W ≤ C := by unfold C; simp
  refine ⟨⟨P,C,c,hk,hW.trans hCW,hc,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · intro s
    have h := hD s _ 0 ⟨rfl,rfl⟩
    rw [zero_add] at h
    exact h.trans (mul_le_mul hCW (err_mono (by unfold c; simp) s.positive.le)
      (err_pos _ _).le (zero_le_one.trans (hW.trans hCW)))
  · intro m hroom
    let E := {ω | ¬ m.goodMinor p K q M d ω}
    let F := {ω | ¬ m.Macro (2*threshold B) ω}
    have hsub : {ω | ¬ m.goodBounded P K ω} ⊆ E ∪ F := by
      intro ω hω
      by_cases h : ω ∈ E
      · exact Or.inl h
      exact Or.inr fun hf => hω ⟨⟨not_not.mp h,hroom⟩,hf⟩
    apply (measureReal_mono hsub (measure_ne_top _ _)).trans
    apply (measureReal_union_le E F).trans
    have hCM : M+5 ≤ C := by unfold C; simp
    apply le_trans _ (mul_le_mul_of_nonneg_right hCM (err_pos c m.N).le)
    rw [add_mul]
    exact add_le_add ((hm m).trans (mul_le_mul_of_nonneg_left
      (err_mono (by unfold c; simp) m.positive.le) (by linarith)))
      ((macro_tail m).trans (mul_le_mul_of_nonneg_left
      (err_mono (by unfold c; simp) m.positive.le) (by norm_num)))
  all_goals first | (unfold C; simp) | (unfold c; simp)
end TwoPoint
