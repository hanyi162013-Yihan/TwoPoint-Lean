import TwoPoint.QuadraticMGF
import TwoPoint.Resolvent

/-! Pass from arrays to a real orthogonal spectral decomposition.
The trace and the squared Hilbert–Schmidt norm enter without losses. -/
noncomputable section
open Real MeasureTheory Finset
open scoped RealInnerProductSpace
namespace TwoPoint
variable {n : ℕ}

def axis (i : Fin n) : Vec n := EuclideanSpace.single i 1

theorem axis_inner (i : Fin n) (x : Vec n) : ⟪axis i,x⟫ = x i := by
  simp [axis,EuclideanSpace.inner_single_left]

theorem inner_axis (i : Fin n) (x : Vec n) : ⟪x,axis i⟫ = x i := by
  rw [real_inner_comm,axis_inner]

theorem row_inner (v : Vec n) (x : Fin n → ℝ) : rowForm v x = ⟪v,column x⟫ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  change _ = x ⬝ᵥ star v.ofLp
  simp [rowForm,dotProduct,mul_comm]

theorem multiplier_phase (e : OrthonormalBasis (Fin n) ℝ (Vec n)) (f : Fin n → ℝ) (x : Vec n) :
    ⟪x,multiplier e f x⟫ = ∑ i, f i*⟪e i,x⟫^2 := by
  rw [← e.sum_inner_mul_inner x]
  apply sum_congr rfl
  intro i _
  rw [multiplier_inner,real_inner_comm x]
  ring

theorem mass_basis (e : OrthonormalBasis (Fin n) ℝ (Vec n)) (f : Fin n → ℝ) :
    (∑ j, ∑ i, f i*⟪e i,axis j⟫^2) = ∑ i, f i := by
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  simp_rw [inner_axis,← mul_sum,coord_energy,e.norm_eq_one,one_pow,mul_one]

namespace RealForm
variable (e : OrthonormalBasis (Fin n) ℝ (Vec n)) (f : Fin n → ℝ)
def spectral : RealForm n := fun i j => multiplier e f (axis i) j

theorem spectral_symm : Symm (spectral e f) := by
  intro i j
  unfold spectral
  rw [← inner_axis,← axis_inner i,multiplier_symmetric]

theorem spectral_action (x : Fin n → ℝ) :
    action (spectral e f) x = (multiplier e f (column x)).ofLp := by
  funext i
  change rowForm (multiplier e f (axis i)) x = _
  rw [row_inner,← multiplier_symmetric,axis_inner]

theorem spectral_quad (x : Fin n → ℝ) :
    quad (spectral e f) x = ∑ i, f i*⟪e i,column x⟫^2 := by
  rw [quad,spectral_action,← multiplier_phase]
  exact row_inner (column x) (multiplier e f (column x)).ofLp

theorem spectral_trace : trace (spectral e f) = ∑ i, f i := by
  rw [← mass_basis e f]
  apply sum_congr rfl
  intro j _
  rw [← multiplier_phase,axis_inner]
  rfl

theorem spectral_weight : weight (spectral e f) = ∑ i, (f i)^2 := by
  rw [← mass_basis e (fun i => (f i)^2)]
  apply sum_congr rfl
  intro j _
  change (∑ i, (multiplier e f (axis j) i)^2) = _
  rw [coord_energy,multiplier_norm]

theorem spectral_contract {r : ℝ} (h : ∀ i, |f i| ≤ r) : Contract (spectral e f) r := by
  intro x
  rw [spectral_action]
  change (∑ i, (multiplier e f (column x) i)^2) ≤ r^2*∑ i, (column x i)^2
  rw [coord_energy,coord_energy,multiplier_norm,← e.sum_sq_inner_right (column x),mul_sum]
  apply sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (h i) 2
end RealForm
end TwoPoint
