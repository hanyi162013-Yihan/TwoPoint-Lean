import TwoPoint.JointRange
/-! Proposition 3.2 deduced from the restriction part of Theorem 2.1.
All centers and labels use a common exceptional event. -/
noncomputable section
open MeasureTheory Real Filter Finset
open scoped RealInnerProductSpace
namespace TwoPoint.Uniform
variable {B K N x y b c d : ℝ} {q : ℕ}

def spanRange (B K : ℝ) := 2*threshold B+3*K

theorem shift_room (m : Sample B) (hK : 1 ≤ K) (hN : m.N+1 = N) (hx : |x| ≤ K*N) :
    |x| < spanRange B K*(√m.N*√N) := by
  subst N
  have hm := m.one
  have hp := m.positive
  have he : m.N ≤ √m.N * √(m.N+1) := by
    simpa [mul_self_sqrt hp.le] using mul_le_mul_of_nonneg_left
      (sqrt_le_sqrt (show m.N ≤ m.N+1 by linarith)) (sqrt_nonneg m.N)
  have h : 0 < threshold B := by unfold threshold; positivity
  have hk : 0 < spanRange B K := by unfold spanRange; linarith
  apply hx.trans_lt
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left he hk.le)
  unfold spanRange
  nlinarith

def JointAt (m : Sample B) (W : m.Ω) (K : ℝ) (q : ℕ) (β c d : ℝ) :=
  ∀ (N x y : ℝ), m.N+1 = N → |x| ≤ K*N → |y| ≤ K*N →
    away m W N x (err β N) → away m W N y (err β N) →
  ∀ (A : Finset (Fin m.n)) (p : Dual) (v : Vec m.n),
    A.card ≤ q → p.box (exp (β*N)) → Supported m W A v → ‖v‖ ≤ exp (β*N) →
    jointChar m.law (complementOp m W N x y p A) v ≤
      exp (-(c/2)*‖v‖^2)*√(sumDamping m.law (complementOp m W N x y p A) c)+3*err d m.N

theorem joint_at (m : Sample B) (W : m.Ω) (hK : 1 ≤ K) (hb : 0 < b)
    (hr : 5*exp (b/12*(m.N+1))^3*(4*threshold B*√m.N)+exp (b/12*(m.N+1)) < exp (b*m.N))
    (ho : ‖m.op W‖ ≤ 2*threshold B*√m.N)
    (h : JointBound m W (spanRange B K) (4+q) b c d) :
    JointAt m W K q (b/12) c d := by
  rintro N x y rfl hx hy h₁ h₂ A p v hA hp hv hn
  have ht : 0 < threshold B := by unfold threshold; positivity
  have hk : 0 < spanRange B K := by unfold spanRange; linarith
  have ho' : ‖m.op W‖ ≤ spanRange B K*√m.N :=
    ho.trans (mul_le_mul_of_nonneg_right (by unfold spanRange; linarith) (sqrt_nonneg _))
  have hm := m.positive
  have hD : 1 ≤ exp (b/12*(m.N+1)) := one_le_exp_iff.mpr (by positivity)
  apply h _ _ (multiplier_symmetric _ _) (complement_zero m W hv p)
  intro w hw
  constructor
  · apply closure_mono (short_mono hk.le (Nat.add_le_add_left hA 4))
    exact complement_closure m W (by positivity) (away_clear m W (err_pos _ _) h₁)
      (away_clear m W (err_pos _ _) h₂) (shift_room m hK rfl hx)
      (shift_room m hK rfl hy) ho' hv p w
  exact lt_of_le_of_lt ((norm_add_le _ _).trans (add_le_add
    ((complement_bound m W h₁ h₂ hD hp A w).trans
      (mul_le_mul_of_nonneg_left hw (by positivity))) hn)) hr

def Proposition32 (B K : ℝ) (q : ℕ) :=
  ∃ β c C d : ℝ, 0 < β ∧ 0 < c ∧ 1 ≤ C ∧ 0 < d ∧
    ∀ᶠ t : ℝ in atTop, ∀ m : Sample B, m.N = t → ∃ E : Set m.Ω,
      m.μ.real E ≤ C*err d t ∧ ∀ W ∉ E, JointAt m W K q β c d

theorem proposition32_of_restriction (hK : 1 ≤ K)
    (H : WeightedRestriction B (spanRange B K) (smallConst B/8) 1 (4*upperScale B) (4+q)) :
    Proposition32 B K q := by
  obtain ⟨b,c,C,d,hb,hc,hC,hd,h⟩ := uniform_joint H
  let a := min d 4
  have ha : 0 < a := by unfold a; positivity
  refine ⟨b/12,c,C+2,a,by positivity,hc,by linarith,ha,?_⟩
  filter_upwards [joint_room B hb] with t ht
  rintro m rfl
  obtain ⟨E,hE,hF⟩ := h m
  refine ⟨E ∪ {W | 2*threshold B*√m.N < ‖m.op W‖},?_,?_⟩
  · apply (measureReal_union_le _ _).trans
    rw [add_mul]
    exact add_le_add (hE.trans (mul_le_mul_of_nonneg_left
      (err_mono (min_le_left _ _) m.positive.le) (by linarith)))
      ((op_tail m).trans (mul_le_mul_of_nonneg_left
        (err_mono (min_le_right _ _) m.positive.le) (by norm_num)))
  intro W hW
  have hj := joint_at m W hK hb ht (le_of_not_gt fun h => hW (Or.inr h))
    (hF W fun h => hW (Or.inl h))
  intro N x y hN hx hy h₁ h₂ A p v hA hp hv hn
  exact (hj N x y hN hx hy h₁ h₂ A p v hA hp hv hn).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (err_mono (min_le_left _ _) m.positive.le) (by norm_num)))
end TwoPoint.Uniform
