import TwoPoint.DoublePole
import TwoPoint.JointInput
/-! The two linear frequencies and the three independent coefficients
of the quadratic form in the reciprocal vector. The mixed coefficient
includes the factor two from a symmetric off-diagonal entry. -/
noncomputable section
open Real Finset Filter
open scoped RealInnerProductSpace
namespace TwoPoint.Uniform
variable {B K N x y : ℝ} (m : Sample B) (W : m.Ω)

structure Dual where
  t : ℝ
  u : ℝ
  a : ℝ
  b : ℝ
  d : ℝ

def Dual.eval (p : Dual) (r s : ℝ) :=
  p.t*r+p.u*s+p.a*r*r+p.b*s*s+p.d*r*s

def symbol (N x y : ℝ) (p : Dual) (i : Fin m.n) :=
  p.eval (coeff m W N x i) (coeff m W N y i)

theorem split_symbol (hx : clear m W N x) (hy : clear m W N y) (p : Dual) :
    ∃ t a u b : ℝ, ∀ i, symbol m W N x y p i =
      doubleAt m W N x t a x i+doubleAt m W N y u b y i := by
  by_cases h : x = y
  · subst y
    exact ⟨p.t,p.a+p.d,p.u,p.b,fun i => by unfold symbol Dual.eval doubleAt; ring⟩
  refine ⟨p.t+p.d/(y-x),p.a,p.u-p.d/(y-x),p.b,fun i => ?_⟩
  have hi := hx i
  have hj := hy i
  have hd := sub_ne_zero.mpr (Ne.symm h)
  have he : coeff m W N x i * coeff m W N y i =
      (coeff m W N x i - coeff m W N y i)/(y-x) := by
    unfold coeff
    field_simp
    ring
  unfold symbol Dual.eval doubleAt
  linear_combination p.d * he

theorem symbol_closure (hN : 0 < N) (hx : clear m W N x) (hy : clear m W N y)
    (hk : |x| < K*(√m.N*√N)) (hl : |y| < K*(√m.N*√N)) (p : Dual) (w : Vec m.n) :
    multiplier (m.basis W) (symbol m W N x y p) w ∈
      closure (generated (m.normalized W) w K 4) := by
  obtain ⟨t,a,u,b,he⟩ := split_symbol m W hx hy p
  have hf : multiplier (m.basis W) (symbol m W N x y p) w =
      multiplier (m.basis W) (doubleAt m W N x t a x) w +
      multiplier (m.basis W) (doubleAt m W N y u b y) w := by
    apply basis_ext (m.basis W)
    intro i
    rw [inner_add_right,multiplier_inner,multiplier_inner,multiplier_inner,he,add_mul]
  rw [hf]
  exact closed_add (double_in_closure m W hN hx hk t a w)
    (double_in_closure m W hN hy hl u b w)

def Supported (A : Finset (Fin m.n)) (v : Vec m.n) :=
  ∀ i ∉ A, ⟪m.basis W i,v⟫ = 0

theorem support_span {v : Vec m.n} {A : Finset (Fin m.n)} (ho : ‖m.op W‖ ≤ K*√m.N)
    (hv : Supported m W A v) (w : Vec m.n) :
    v ∈ generated (m.normalized W) w K A.card := by
  have h : (∑ i ∈ A, ⟪m.basis W i,v⟫ • m.basis W i) = v := by
    rw [sum_subset (subset_univ A) (fun i _ hi => by rw [hv i hi,zero_smul])]
    simpa only [OrthonormalBasis.repr_apply_apply] using (m.basis W).sum_repr v
  exact h ▸ sum_generated A (fun i => ⟪m.basis W i,v⟫ • m.basis W i)
    (fun i _ => (basis_summand m W ho w i).smul _)

def outside (A : Finset (Fin m.n)) (f : Fin m.n → ℝ) (i : Fin m.n) :=
  if i ∈ A then 0 else f i

def complementOp (N x y : ℝ) (p : Dual) (A : Finset (Fin m.n)) :=
  multiplier (m.basis W) (outside m A (symbol m W N x y p))

theorem complement_zero {A : Finset (Fin m.n)} {v : Vec m.n} (hv : Supported m W A v)
    (p : Dual) : complementOp m W N x y p A v = 0 := by
  apply basis_ext (m.basis W)
  intro i
  rw [complementOp,multiplier_inner,inner_zero_right,outside]
  split
  · exact zero_mul _
  next hi => rw [hv i hi,mul_zero]

theorem complement_closure {A : Finset (Fin m.n)} {v : Vec m.n}
    (hN : 0 < N) (hx : clear m W N x) (hy : clear m W N y)
    (hk : |x| < K*(√m.N*√N)) (hl : |y| < K*(√m.N*√N)) (ho : ‖m.op W‖ ≤ K*√m.N)
    (hv : Supported m W A v) (p : Dual) (w : Vec m.n) :
    complementOp m W N x y p A w + v ∈
      closure (generated (m.normalized W) w K (4+A.card)) := by
  let u := multiplier (m.basis W) (symbol m W N x y p) w
  let z := complementOp m W N x y p A w + v
  have hz : Supported m W A (z-u) := by
    intro i hi
    unfold z u
    rw [inner_sub_right,inner_add_right,hv i hi,add_zero,complementOp,multiplier_inner,
      multiplier_inner,outside,ite_eq_right hi,sub_self]
  have hh := closed_add (symbol_closure m W hN hx hy hk hl p w)
    (subset_closure (support_span m W ho hz w))
  change u+(z-u) ∈ _ at hh
  rwa [add_comm u,sub_add_cancel] at hh
end TwoPoint.Uniform
