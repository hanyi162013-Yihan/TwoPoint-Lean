import TwoPoint.PairRestrictions
import TwoPoint.SumTail
/-! A simultaneous form of Proposition 3.2. The only arithmetic input
is the prescribed-data assertion (2.2), applied before frequency choice. -/
noncomputable section
open MeasureTheory Real Set
open scoped RealInnerProductSpace
namespace TwoPoint.Uniform
variable {B K b c a : ℝ} {q : ℕ} (m : Sample B) (W : m.Ω)

def Accessible (K : ℝ) (q : ℕ) (b : ℝ) (T : Operator m.n) (v : Vec m.n) :=
  ∀ w : Vec m.n, ‖w‖ ≤ 4*threshold B*√m.N →
    T w+v ∈ closure (generated (m.normalized W) w K q) ∧ ‖T w+v‖ < exp (b*m.N)

def JointBound (K : ℝ) (q : ℕ) (b c a : ℝ) :=
  ∀ (T : Operator m.n) (v : Vec m.n), (∀ u w, ⟪u,T w⟫ = ⟪T u,w⟫) → T v = 0 →
    Accessible m W K q b T v →
    jointChar m.law T v ≤ exp (-(c/2)*‖v‖^2)*√(sumDamping m.law T c) + 3*err a m.N

theorem fixed_joint (hc : 0 < c)
    (hh : (m.law.twins m.n).real {z | failed m K q b c W z} ≤ err a m.N) :
    JointBound m W K q b c (min c (min a (min (smallConst B/8) 4))/2) := by
  intro T v hs ho hu
  let F := {z | failed m K q b c W z}
  let L := {z : Pairs m.n | ((active B z).card:ℝ) < smallConst B/8*m.N}
  let D := {z : Pairs m.n | 4*threshold B*√m.N < ‖diffSum z‖}
  let E := (F ∪ L) ∪ D
  have hE : (m.law.twins m.n).real E ≤ err a m.N + err (smallConst B/8) m.N + 4*err 4 m.N :=
    (measureReal_union_le (F ∪ L) D).trans (add_le_add
      ((measureReal_union_le F L).trans (add_le_add hh (active_tail _ _))) (sum_tail _ m.pos))
  apply le_trans _ (add_le_add le_rfl (root_error measureReal_nonneg m.positive.le hE))
  apply joint_estimate m.law T v hc.le hs ho E
  intro z hz
  have hn : ‖diffSum z‖ ≤ 4*threshold B*√m.N :=
    le_of_not_gt fun h => hz (Or.inr h)
  have hl : smallConst B/8*m.N ≤ (active B z).card :=
    le_of_not_gt fun h => hz (Or.inl (Or.inr h))
  have hg : Restrictions (m.normalized W) (diffSum z) K q (active B z) (weight z) b c :=
    Classical.byContradiction fun h => hz (Or.inl (Or.inl ⟨hl,h⟩))
  obtain ⟨hm,ht⟩ := hu _ hn
  exact ⟨_,hg.limit hm ht⟩

theorem uniform_joint (H : WeightedRestriction B K (smallConst B/8) 1 (4*upperScale B) q) :
    ∃ b c C d : ℝ, 0 < b ∧ 0 < c ∧ 1 ≤ C ∧ 0 < d ∧
    ∀ s : Sample B, ∃ E : Set s.Ω, s.μ.real E ≤ C*err d s.N ∧
      ∀ ω ∉ E, JointBound s ω K q b c d := by
  obtain ⟨b,c,C,a,hb,hc,hC,ha,h⟩ := exchange_active H
  let d := min c (min a (min (smallConst B/8) 4))/2
  have h0 := (smallConst_bounds B).1
  have hd : 0 < d := by unfold d; positivity
  have hda : d ≤ a := by
    have he : min c (min a (min (smallConst B/8) 4)) ≤ a :=
      (min_le_right _ _).trans (min_le_left _ _)
    unfold d
    linarith
  refine ⟨b,c,C,d,hb,hc,hC,hd,fun s => ⟨_,(h s).trans (mul_le_mul_of_nonneg_left
    (err_mono hda s.positive.le) (zero_le_one.trans hC)),?_⟩⟩
  intro ω hω
  exact fixed_joint s ω hc (le_of_not_ge hω)
end TwoPoint.Uniform
