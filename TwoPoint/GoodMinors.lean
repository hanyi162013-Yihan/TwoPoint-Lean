import TwoPoint.AuxiliaryEvent

/-! Lemma 3.2 from Theorem 3.1, uniform over entry laws. The auxiliary
event is simultaneous for every eligible pair of inverse images. -/
noncomputable section
open MeasureTheory Real Submodule
namespace TwoPoint
variable {B K : ℝ} {n : ℕ}

def RegularEigenvectors (p : Tolerances) (H : Vec n →ₗ[ℝ] Vec n) :=
  ∀ u v : Vec n, ‖u‖ = 1 → ‖v‖ = 1 → ∀ a b : ℝ, H u = a • u → H v = b • v →
    Regular p (span ℝ ({u,v} : Set (Vec n)))

theorem regular_eigenvectors {p : Tolerances} {H : Vec n →ₗ[ℝ] Vec n} {w : Vec n}
    (h : GoodSpans p H w K) (ho : ∀ x, ‖H x‖ ≤ K*‖x‖) : RegularEigenvectors p H := by
  intro u v hu hv a b h₁ h₂
  have ha := ho u
  have hb := ho v
  rw [h₁,norm_smul,Real.norm_eq_abs,hu,mul_one,mul_one] at ha
  rw [h₂,norm_smul,Real.norm_eq_abs,hv,mul_one,mul_one] at hb
  exact eigen_regular h hu hv ha hb h₁ h₂

def Sample.goodMinor (s : Sample B) (p : Tolerances) (K q C c : ℝ) (ω : s.Ω) :=
  RegularEigenvectors p (s.normalized ω) ∧
    (s.law.auxiliary q s.n).real {y | ¬ s.auxGood ω p K q y} ≤ C*err c s.N

theorem lemma32 (hK : 2*threshold B ≤ K) (h : Theorem31 B K) :
    ∃ p : Tolerances, ∃ q C c : ℝ, 0 < q ∧ q ≤ p.μ ∧ q < 1/4 ∧ 1 ≤ C ∧ 0 < c ∧
      ∀ s : Sample B, s.μ.real {ω | ¬ s.goodMinor p K q C c ω} ≤ C*err c s.N := by
  obtain ⟨p,U,d,hU,hd,hh⟩ := exchange_spans h
  let q := min (1/8) p.μ
  have hμ := p.positive.1
  have hq : 0 < q := by unfold q; positivity
  have hq' : q < 1/4 := (min_le_left _ _).trans_lt (by norm_num)
  have hq1 : q ≤ 1 := by linarith
  let c := min (min 4 d) (min (maskRate q) (q*smallConst B))
  have hc : 0 < c := by
    have := maskRate_pos hq
    have := (smallConst_bounds B).1
    unfold c
    positivity
  refine ⟨p,q,U+7,c,hq,min_le_right _ _,hq',by linarith,hc,?_⟩
  intro s
  let := mask_probability hq.le hq1
  let μ := s.law.auxiliary q s.n
  let A := {ω | 2*threshold B*√s.N < ‖s.op ω‖}
  let F := {ω | ¬ GoodSpans p (s.normalized ω) s.probe K ∨
    err d s.N ≤ μ.real {y | s.badForcing p K ω (forcing y)}}
  have hA : s.μ.real A ≤ 2*err 4 s.N := op_tail s
  have hF : s.μ.real F ≤ U*err d s.N := hh s μ forcing (forcing_measurable _)
  have hr := err_pos c s.N
  have h₁ : err 4 s.N ≤ err c s.N := err_mono (by unfold c; simp) s.positive.le
  have h₂ : err d s.N ≤ err c s.N := err_mono (by unfold c; simp) s.positive.le
  have h₃ : err (maskRate q) s.N ≤ err c s.N := err_mono (by unfold c; simp) s.positive.le
  have h₄ : err (q*smallConst B) s.N ≤ err c s.N := err_mono (by unfold c; simp) s.positive.le
  have hs : {ω | ¬ s.goodMinor p K q (U+7) c ω} ⊆ A ∪ F := by
    intro ω hω
    by_contra hbad
    have hn : ‖s.op ω‖ ≤ K*√s.N :=
      (le_of_not_gt (fun h' => hbad (Or.inl h'))).trans
        (mul_le_mul_of_nonneg_right hK (sqrt_nonneg _))
    have hg : GoodSpans p (s.normalized ω) s.probe K :=
      not_not.mp fun h' => hbad (Or.inr (Or.inl h'))
    have he : μ.real {y | s.badForcing p K ω (forcing y)} < err d s.N :=
      lt_of_not_ge fun h' => hbad (Or.inr (Or.inr h'))
    apply hω
    refine ⟨regular_eigenvectors hg (normalized_upper s ω hn),?_⟩
    apply (auxiliary_bound s ω p K hq hq1).trans
    unfold μ at he
    linarith [mul_pos (show 0 < U by linarith) hr]
  apply (measureReal_mono hs (measure_ne_top _ _)).trans
  apply ((measureReal_union_le _ _).trans (add_le_add hA hF)).trans
  linarith [mul_le_mul_of_nonneg_left h₂ (show 0 ≤ U by linarith)]
end TwoPoint
