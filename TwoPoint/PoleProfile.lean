import TwoPoint.CollectedBound
/-! The scale of a selected pole is retained in the Jacobian.
The remaining poles are left unscaled. -/
noncomputable section
open Real MeasureTheory Filter Finset
open scoped RealInnerProductSpace
namespace TwoPoint.Uniform
open Plane
variable {B D c a b h U δ C ε R N x y α : ℝ} {m : Sample B} {W : m.Ω}
  {θ : ℝ × ℝ} {i : Fin m.n}

def pure (θ : ℝ × ℝ) : Dual := ⟨θ.1,θ.2,0,0,0⟩

theorem pure_eval (m : Sample B) (W : m.Ω) (N x y : ℝ) (θ : ℝ × ℝ) (i : Fin m.n) :
    symbol m W N x y (pure θ) i = coeff m W N x i*θ.1+coeff m W N y i*θ.2 := by
  unfold symbol Dual.eval pure
  ring

namespace Selection
variable (S : Selection m W N x y)

def stretch (i : Fin m.n) := if i ∈ S.H then scale m W N x y i else 1
def fast (z : ℝ) (i : Fin m.n) := coeff m W N z i/(S.stretch i)^2
def reduced (z : ℝ) (i : Fin m.n) := S.stretch i*S.fast z i
def load := weightCost (S.reduced x) (S.reduced y)
def pairScale := S.P/S.L^20

theorem stretch_of (hi : i ∈ S.H) : S.stretch i = scale m W N x y i := by simp [stretch,hi]
theorem unit_of (hi : i ∉ S.H) : S.stretch i = 1 := by simp [stretch,hi]
theorem stretch_one (j : Fin m.n) : 1 ≤ S.stretch j := by
  unfold stretch
  split
  · exact scale_one _ _ _ _ _ _
  exact le_rfl

theorem stretch_le (j : Fin m.n) : S.stretch j ≤ scale m W N x y j := by
  unfold stretch
  split
  · exact le_rfl
  exact scale_one _ _ _ _ _ _

theorem stretch_prod : ∏ i ∈ S.H, S.stretch i = S.P :=
  prod_congr rfl fun _ hi => S.stretch_of hi

theorem pair_pos : 0 < S.pairScale := div_pos (zero_lt_one.trans_le S.P_one)
    (pow_pos (zero_lt_one.trans_le S.one) _)

theorem stretch_pair (i j : Fin m.n) (h : i ≠ j) :
    |S.stretch i*S.stretch j| ≤ S.pairScale := by
  have h₁ := zero_le_one.trans (S.stretch_one i)
  have h₂ := zero_le_one.trans (S.stretch_one j)
  rw [abs_of_nonneg (mul_nonneg h₁ h₂)]
  exact (mul_le_mul (S.stretch_le i) (S.stretch_le j) h₂ (h₁.trans (S.stretch_le i))).trans
    ((le_abs_self _).trans (S.pair i j h))

theorem back (z : ℝ) (i : Fin m.n) : S.reduced z i*S.stretch i = coeff m W N z i := by
  have hh := zero_lt_one.trans_le (S.stretch_one i)
  unfold reduced fast
  field_simp

theorem reduced_sq (z : ℝ) (i : Fin m.n) :
    (S.reduced z i)^2 = (coeff m W N z i)^2/S.stretch i^2 := by
  have hh := zero_lt_one.trans_le (S.stretch_one i)
  rw [eq_div_iff (by positivity),← mul_pow,S.back]

theorem restore (θ : ℝ × ℝ) (i : Fin m.n) :
    symbol m W N x y (pure θ) i = S.stretch i^2*(S.fast x i*θ.1+S.fast y i*θ.2) := by
  rw [pure_eval,← S.back x i,← S.back y i]
  unfold reduced
  ring

theorem load_pos : 0 < S.load := weightCost_pos _ _
end Selection
end TwoPoint.Uniform
