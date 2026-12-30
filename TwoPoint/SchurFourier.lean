import TwoPoint.RegularReduction
import TwoPoint.FourierRectangle
/-! The analytic input can be stated using the characteristic function
of the two actual quadratic forms, without reference to translations. -/
noncomputable section
open Real MeasureTheory Set Filter
open scoped RealInnerProductSpace
namespace TwoPoint.Uniform
variable {B N x y K R h r C : ℝ} (m : Sample B) (W : m.Ω)

def inverseAt (N z : ℝ) :=
  multiplier (m.basis W) (fun i => (z-√N*m.ev W i)⁻¹)

theorem response_unique {u X : Vec m.n} (hh : 0 < h) (hx : away m W N x h)
    (hu : response N (m.op W).toLinearMap x u = X) : u = inverseAt m W N x X := by
  apply basis_ext (m.basis W)
  intro i
  rw [inverseAt,multiplier_inner,← hu,response_inner,inv_mul_cancel_left₀
    (abs_pos.mp (hh.trans_le (hx i)))]

def Q (N x : ℝ) (X : Col m.n) := phase (inverseAt m W N x) (column X)

theorem Q_measurable (N x : ℝ) : Measurable (Q m W N x) :=
  ((phase_continuous _).comp column_continuous).measurable

def gramRegion (N R x y : ℝ) :=
  {X : Col m.n | gramTest R (inverseAt m W N x (column X)) (inverseAt m W N y (column X))}

theorem test_eq (hh : 0 < h) (hx : away m W N x h) (hy : away m W N y h)
    (R t a b : ℝ) :
    testPair m W N R x y t a b =
      gramRegion m W N R x y ∩ window (Q m W N x) (Q m W N y) a b t := by
  have H (z : ℝ) (hz : away m W N z h) (X : Col m.n) :
      response N (m.op W).toLinearMap z (inverseAt m W N z (column X)) = column X := by
    apply basis_ext (m.basis W)
    intro i
    rw [response_inner,inverseAt,multiplier_inner,mul_inv_cancel_left₀
      (abs_pos.mp (hh.trans_le (hz i)))]
  ext X
  constructor
  · rintro ⟨u,v,hu,hv,hg,ha,hb⟩
    rw [response_unique m W hh hx hu] at hg ha
    rw [response_unique m W hh hy hv] at hg hb
    exact ⟨hg,ha,hb⟩
  rintro ⟨hg,ha,hb⟩
  exact ⟨_,_,H _ hx X,H _ hy X,hg,ha,hb⟩

def FourierAt (N R x y h r C : ℝ) :=
  away m W N x h → away m W N y h →
  ∃ ν : Measure (Col m.n), IsFiniteMeasure ν ∧
    (∀ S, (m.law.cols m.n).real (gramRegion m W N R x y ∩ S) ≤ ν.real S) ∧
    Nonempty (DecayShells volume (phaseBand (price R*r) ×ˢ phaseBand (price R*r))
      (char2 ν (Q m W N x) (Q m W N y)) (C*kStar m N x y W^(20:ℕ)) (C*r^2))

theorem regular_of_fourier (hh : 0 < h) (hr : 0 < r) (hC : 1 ≤ C)
    (H : FourierAt m W N R x y h r C) :
    regularAt m N R x y h r (512*C*(price R)^2) W := by
  intro hx hy a b
  obtain ⟨ν,hν,hdom,⟨S⟩⟩ := H hx hy
  have hp : 1 ≤ price R := le_add_of_nonneg_right (by positivity)
  have ht : 0 < price R*r := mul_pos (by linarith) hr
  rw [test_eq m W hh hx hy]
  apply (hdom _).trans
  apply (rectangle_smoothing ν (Q_measurable _ _ _ _) (Q_measurable _ _ _ _) ht S a b).trans
  apply add_le_add (le_of_eq (by ring))
  rw [← mul_assoc]
  have hu : 1 ≤ price R^2 := one_le_pow₀ hp
  exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)

def FourierInput (B : ℝ) := ∀ K R : ℝ, 1 ≤ K → 1 ≤ R → ∃ α C : ℝ, 0 < α ∧ 1 ≤ C ∧
  ∀ᶠ N : ℝ in atTop, ∀ m : Sample B, m.N+1 = N → ∃ E : Set m.Ω,
    m.μ.real E ≤ C*(err (4*α) N)^2 ∧ ∀ W ∉ E, ∀ x y : ℝ, |x| ≤ K*N → |y| ≤ K*N →
    FourierAt m W N R x y (err α N) (err (4*α) N) C

theorem regular_values_of_fourier (H : FourierInput B) : RegularValues B := by
  intro K R hK hR
  obtain ⟨α,C,ha,hC,h⟩ := H K R hK hR
  have hp : 1 ≤ price R := le_add_of_nonneg_right (by positivity)
  have he : C ≤ 512*C*price R^2 :=
    (show C ≤ 512*C by linarith).trans (le_mul_of_one_le_right (by linarith) (one_le_pow₀ hp))
  refine ⟨α,_,ha,hC.trans he,?_⟩
  filter_upwards [h] with N hN
  intro m hm
  obtain ⟨E,hE,hf⟩ := hN m hm
  exact ⟨E,hE.trans (mul_le_mul_of_nonneg_right he (sq_nonneg _)),
    fun W hw x y hx hy => regular_of_fourier m W (err_pos _ _) (err_pos _ _) hC (hf W hw x y hx hy)⟩

theorem factorial_of_fourier (H : FourierInput B) : Nonempty (FactorialBound B) :=
  factorial_of_regular (regular_values_of_fourier H)
end TwoPoint.Uniform
