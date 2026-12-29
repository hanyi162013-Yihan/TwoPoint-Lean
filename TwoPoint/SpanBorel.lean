import TwoPoint.OpenViolation

/-! Joint Borel measurability of the exceptional event in Theorem 3.1,
including coincident shifts, zero forcing and dependent generators. -/
noncomputable section
open MeasureTheory Real Set Submodule
namespace TwoPoint
abbrev Trial (n : ℕ) := Vec n × ℝ × ℝ × ℝ
def weighted {n : ℕ} (q : Trial n) := q.2.2.2 • q.1
namespace Sample
variable {B : ℝ} (s : Sample B)

def feasible (K : ℝ) (ω : s.Ω) (w : Vec s.n) (q : Trial s.n) :=
  ‖q.1‖ = 1 ∧ |q.2.1| ≤ K ∧
    s.normalized ω q.1 = q.2.1 • q.1 + q.2.2.1 • w

theorem feasible_closed {X : Type*} [TopologicalSpace X] {f : X → s.Ω} {w : X → Vec s.n}
    {q : X → Trial s.n} (K : ℝ) (hf : Continuous f) (hw : Continuous w)
    (hq : Continuous q) : IsClosed {x | s.feasible K (f x) (w x) (q x)} := by
  have hv := hq.fst
  have ht := hq.snd.snd.fst
  have ha := hq.snd.fst
  have hh : Continuous (fun x => s.normalized (f x) (q x).1) :=
    (s.continuous_op_apply hf hv).const_smul (√s.N)⁻¹
  exact (isClosed_eq hv.norm continuous_const).inter
    ((isClosed_le ha.abs continuous_const).inter
      (isClosed_eq hh ((ha.smul hv).add (ht.smul hw))))

def trialDirection {n : ℕ} (q : Trial n × Trial n) := weighted q.1 + weighted q.2

theorem span_bad_iff (p : Tolerances) (K : ℝ) (ω : s.Ω) (w : Vec s.n) :
    ¬ GoodSpans p (s.normalized ω) w K ↔ ∃ q : Trial s.n × Trial s.n,
    (s.feasible K ω w q.1 ∧ s.feasible K ω w q.2 ∧ ‖trialDirection q‖ = 1) ∧
    ¬ goodDirection p (trialDirection q) := by
  constructor
  · intro h
    unfold GoodSpans at h
    push Not at h
    obtain ⟨x,y,⟨hx,a,b,ha,he⟩,⟨hy,c,d,hc,hf⟩,hg⟩ := h
    change ¬ ∀ v ∈ span ℝ ({x,y} : Set (Vec s.n)), ‖v‖ = 1 → goodDirection p v at hg
    push Not at hg
    obtain ⟨v,hv,hu,hb⟩ := hg
    obtain ⟨r,t,rfl⟩ := mem_span_pair.mp hv
    exact ⟨((x,a,b,r),(y,c,d,t)),⟨⟨hx,ha,he⟩,⟨hy,hc,hf⟩,hu⟩,hb⟩
  · rintro ⟨⟨⟨x,a,b,r⟩,⟨y,c,d,t⟩⟩,⟨⟨hx,ha,he⟩,⟨hy,hc,hf⟩,hu⟩,hb⟩ hg
    exact hb (hg x y ⟨hx,a,b,ha,he⟩ ⟨hy,c,d,hc,hf⟩ _
      (mem_span_pair.mpr ⟨r,t,rfl⟩) hu)

theorem span_bad_measurable (p : Tolerances) (K : ℝ) :
    MeasurableSet {z : s.Ω × Vec s.n | ¬ GoodSpans p (s.normalized z.1) z.2 K} := by
  let X := (s.Ω × Vec s.n) × Trial s.n × Trial s.n
  let T := fun u : X => trialDirection u.2
  let C := {u : X | s.feasible K u.1.1 u.1.2 u.2.1 ∧ s.feasible K u.1.1 u.1.2 u.2.2 ∧
    ‖T u‖ = 1}
  let U := {u : X | ¬ goodDirection p (T u)}
  have hT : Continuous T := by unfold T trialDirection weighted X; fun_prop
  have hC : IsClosed C := by
    have hf : Continuous (fun u : X => u.1.1) := continuous_fst.comp continuous_fst
    have hw : Continuous (fun u : X => u.1.2) := continuous_snd.comp continuous_fst
    exact (s.feasible_closed K hf hw (continuous_fst.comp continuous_snd)).inter
      ((s.feasible_closed K hf hw (continuous_snd.comp continuous_snd)).inter
        (isClosed_eq hT.norm continuous_const))
  have hU : IsOpen U := (violation_open p).preimage hT
  have he : {z : s.Ω × Vec s.n | ¬ GoodSpans p (s.normalized z.1) z.2 K} =
      Prod.fst '' (C ∩ U) := by
    ext z
    constructor
    · intro h
      obtain ⟨q,hq⟩ := (s.span_bad_iff p K z.1 z.2).mp h
      exact ⟨(z,q),hq,rfl⟩
    · rintro ⟨⟨z,q⟩,hq,rfl⟩
      exact (s.span_bad_iff p K z.1 z.2).mpr ⟨q,hq⟩
  rw [he]
  exact measurable_projection (hC.isLocallyClosed.inter hU.isLocallyClosed) continuous_fst
end Sample
end TwoPoint
