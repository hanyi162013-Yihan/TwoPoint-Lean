import TwoPoint.SpectralSpan
/-! Difference quotients at repeated shifts. The coefficient of each
generator may be unbounded. Only the limit vector is norm constrained. -/
noncomputable section
open Real Finset Filter
open scoped RealInnerProductSpace Topology
namespace TwoPoint.Uniform
variable {B N K x y : ℝ} (m : Sample B) (W : m.Ω)

theorem nearby_clear (hx : clear m W N x) (hk : |x| < K*(√m.N*√N)) :
    ∀ᶠ y in 𝓝[≠] x, clear m W N y ∧ |y| ≤ K*(√m.N*√N) ∧ x ≠ y := by
  have hc : ∀ᶠ y in 𝓝 x, clear m W N y := by
    apply eventually_all.mpr
    intro i
    exact ((continuousAt_id.sub continuousAt_const).eventually_ne (hx i))
  have h := continuous_abs.continuousAt.eventually (gt_mem_nhds hk)
  filter_upwards [hc.filter_mono nhdsWithin_le_nhds,h.filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with y hy hl hn
  exact ⟨hy,le_of_lt hl,Ne.symm hn⟩

def doubleAt (N x a b y : ℝ) (i : Fin m.n) :=
  a*coeff m W N x i + b*coeff m W N x i*coeff m W N y i

theorem double_tends (hx : clear m W N x) (a b : ℝ) (w : Vec m.n) :
    Tendsto (fun y => multiplier (m.basis W) (doubleAt m W N x a b y) w)
      (𝓝[≠] x) (𝓝 (multiplier (m.basis W) (doubleAt m W N x a b x) w)) := by
  let f := fun y i => doubleAt m W N x a b y i * ⟪m.basis W i,w⟫
  have h : Tendsto f (𝓝 x) (𝓝 (f x)) := by
    apply tendsto_pi_nhds.mpr
    intro i
    have ht : ContinuousAt (fun y => coeff m W N y i) x :=
      (continuousAt_id.sub continuousAt_const).inv₀ (hx i)
    exact (continuousAt_const.add (continuousAt_const.mul ht)).mul continuousAt_const
  exact (((m.basis W).repr.symm.continuous.comp column_continuous).continuousAt.tendsto.comp
    h).mono_left nhdsWithin_le_nhds

theorem double_identity (hx : clear m W N x) (hy : clear m W N y) (hne : x ≠ y)
    (a b : ℝ) (w : Vec m.n) :
    multiplier (m.basis W) (doubleAt m W N x a b y) w =
      (a+b/(y-x)) • inverseAt m W N x w + (-b/(y-x)) • inverseAt m W N y w := by
  apply basis_ext (m.basis W)
  intro i
  rw [inner_add_right,real_inner_smul_right,real_inner_smul_right,inverseAt,inverseAt,
    multiplier_inner,multiplier_inner,multiplier_inner]
  unfold doubleAt coeff
  have hi := hx i
  have hj := hy i
  have hd := sub_ne_zero.mpr hne.symm
  field_simp
  ring

theorem double_in_closure (hN : 0 < N) (hx : clear m W N x)
    (hk : |x| < K*(√m.N*√N)) (a b : ℝ) (w : Vec m.n) :
    multiplier (m.basis W) (doubleAt m W N x a b x) w ∈
      closure (generated (m.normalized W) w K 2) := by
  apply mem_closure_of_tendsto (double_tends m W hx a b w)
  filter_upwards [nearby_clear m W hx hk] with y hy
  rw [double_identity m W hx hy.1 hy.2.2]
  exact short_add ((resolvent_summand m W hN hx hk.le w).smul _).single
    ((resolvent_summand m W hN hy.1 hy.2.1 w).smul _).single
end TwoPoint.Uniform
