import TwoPoint.PoleEstimate
/-! All auxiliary constants are fixed before specifying the exponential
scale. In particular there is a single exceptional set for the minor. -/
noncomputable section
open Real MeasureTheory Filter Finset
open scoped RealInnerProductSpace
namespace TwoPoint.Uniform
open Plane
variable {B D c a b h U δ C ε R N x y α : ℝ} {m : Sample B} {W : m.Ω}
  {θ : ℝ × ℝ} {i : Fin m.n}

theorem uniform_input (B K R : ℝ) (hk : 1 ≤ K) :
    ∃ α C : ℝ, 0 < α ∧ 1 ≤ C ∧
    ∀ᶠ N : ℝ in atTop, ∀ m : Sample B, m.N+1 = N → ∃ E : Set m.Ω,
      m.μ.real E ≤ C*(err (4*α) N)^2 ∧
      ∀ W ∉ E, ∀ x y : ℝ, |x| ≤ K*N → |y| ≤ K*N →
      FourierAt m W N R x y (err α N) (err (4*α) N) C := by
  obtain ⟨b,c,C,a,hb,hc,hC,ha,h⟩ := Fresnel.family B 44 hk
  obtain ⟨δ,D,hD⟩ := Fresnel.ready B hb hc ha
  have hd := hD.1
  let α := min (b/4) (min (δ/1000000) (a/16))
  have hp : 0 < α := by unfold α; positivity
  have h₁ : 4*α ≤ b := by linarith [show α ≤ b/4 from min_le_left _ _]
  have h₂ : 1000000*α ≤ δ := by
    linarith [show α ≤ δ/1000000 from (min_le_right _ _).trans (min_le_left _ _)]
  have h₃ : 16*α ≤ a := by
    linarith [show α ≤ a/16 from (min_le_right _ _).trans (min_le_right _ _)]
  let M := max C (max (gramFactor R*tailCost B D) (shellCost R D δ))
  have hm : C ≤ M := le_max_left _ _
  obtain ⟨T,hT⟩ := eventually_atTop.1 h
  refine ⟨α,M,hp,hC.trans hm,?_⟩
  filter_upwards [ample_eventually hp,eventually_ge_atTop (T+1)] with N hn ht
  intro m hN
  obtain ⟨E,hE,hj⟩ := hT m.N (by linarith) m rfl
  refine ⟨E,hE.trans (mul_le_mul hm ?_ (err_pos _ _).le (by linarith)),?_⟩
  · have he := tiny_error (k := 0) (by linarith [hn.1] : 2 ≤ N) hp (d := a) (by norm_num; linarith)
    rwa [pow_zero,mul_one,show N-1 = m.N by linarith] at he
  intro W hW x y hx hy
  exact fourier_at hc hD (hj W hW) hN hx hy hn hp h₁ h₂ (hC.trans hm)
    ((le_max_left _ _).trans (le_max_right _ _)) ((le_max_right _ _).trans (le_max_right _ _))

theorem fourier_input (B : ℝ) : FourierInput B := fun K R hk _ => uniform_input B K R hk

theorem regular_values (B : ℝ) : RegularValues B :=
  regular_values_of_fourier (fourier_input B)

theorem disjoint_windows (B : ℝ) : DisjointWindows B :=
  windows_of_regular (regular_values B)

theorem factorial_bound (B : ℝ) : Nonempty (FactorialBound B) :=
  factorial_of_windows (disjoint_windows B)
end TwoPoint.Uniform
