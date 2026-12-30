import TwoPoint.ShiftEstimate
/-! Simultaneity in all bounded linear perturbations. -/
noncomputable section
open MeasureTheory Real Set
open scoped RealInnerProductSpace
namespace TwoPoint.Uniform
variable {B K b c a C : ℝ} {q : ℕ} (m : Sample B) (W : m.Ω)

def RobustJoint (K : ℝ) (q : ℕ) (b c a : ℝ) :=
  ∀ (T : Operator m.n) (v : Vec m.n), (∀ u w, ⟪u,T w⟫ = ⟪T u,w⟫) → T v = 0 →
    Accessible m W K q b T v →
    ∀ (u : Vec m.n) (R : ℝ), ‖u‖ ≤ R → jointChar m.law T (v+u) ≤
      √(penalty B R)*(exp (-(c/2)*‖v‖^2)*√(sumDamping m.law T c) + 3*err a m.N)

theorem fixed_robust (hc : 0 < c)
    (hh : (m.law.twins m.n).real {z | failed m K q b c W z} ≤ err a m.N) :
    RobustJoint m W K q b (c/2) (min (c/2) (min a (min (smallConst B/8) 4))/2) := by
  intro T v hs ho hu u R hR
  let F := {z | failed m K q b c W z}
  let L := {z : Pairs m.n | ((active B z).card:ℝ) < smallConst B/8*m.N}
  let D := {z : Pairs m.n | 4*threshold B*√m.N < ‖diffSum z‖}
  let E := (F ∪ L) ∪ D
  have hE : (m.law.twins m.n).real E ≤ err a m.N + err (smallConst B/8) m.N + 4*err 4 m.N :=
    (measureReal_union_le (F ∪ L) D).trans (add_le_add
      ((measureReal_union_le F L).trans (add_le_add hh (active_tail _ _))) (sum_tail _ m.pos))
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (root_error measureReal_nonneg m.positive.le hE)) (sqrt_nonneg _))
  apply shift_estimate m.law T v hR hc hs ho E
  intro z hz
  have hn : ‖diffSum z‖ ≤ 4*threshold B*√m.N :=
    le_of_not_gt fun h => hz (Or.inr h)
  have hl : smallConst B/8*m.N ≤ (active B z).card :=
    le_of_not_gt fun h => hz (Or.inl (Or.inr h))
  have hg : Restrictions (m.normalized W) (diffSum z) K q (active B z) (weight z) b c :=
    Classical.byContradiction fun h => hz (Or.inl (Or.inl ⟨hl,h⟩))
  obtain ⟨hm,ht⟩ := hu _ hn
  exact hg.limit hm ht

theorem uniform_robust (H : WeightedRestriction B K (smallConst B/8) 1 (4*upperScale B) q) :
    ∃ b c C d : ℝ, 0 < b ∧ 0 < c ∧ 1 ≤ C ∧ 0 < d ∧
    ∀ s : Sample B, ∃ E : Set s.Ω, s.μ.real E ≤ C*err d s.N ∧
      ∀ ω ∉ E, RobustJoint s ω K q b c d := by
  obtain ⟨b,c,C,a,hb,hc,hC,ha,h⟩ := exchange_active H
  let d := min (c/2) (min a (min (smallConst B/8) 4))/2
  have h0 := (smallConst_bounds B).1
  have hd : 0 < d := by unfold d; positivity
  have hda : d ≤ a := by
    have he : min (c/2) (min a (min (smallConst B/8) 4)) ≤ a :=
      (min_le_right _ _).trans (min_le_left _ _)
    unfold d
    linarith
  refine ⟨b,c/2,C,d,hb,half_pos hc,hC,hd,fun s => ⟨_,(h s).trans (mul_le_mul_of_nonneg_left
    (err_mono hda s.positive.le) (zero_le_one.trans hC)),?_⟩⟩
  intro ω hω
  exact fixed_robust s ω hc (le_of_not_ge hω)
end TwoPoint.Uniform
