import TwoPoint.MinorSpectral

/-! The spectral resolvent in the local coordinates of (2.2) and §5.
At a pole we use the totalized inverse only to define a function.
Every assertion of an inverse equation requires a non-pole hypothesis. -/
noncomputable section
open Real MeasureTheory Finset
open scoped RealInnerProductSpace
namespace TwoPoint
variable {B : ℝ} {n : ℕ}

theorem basis_ext (e : OrthonormalBasis (Fin n) ℝ (Vec n)) {x y : Vec n}
    (h : ∀ i, ⟪e i,x⟫ = ⟪e i,y⟫) : x = y := by
  apply e.repr.injective
  ext i
  rw [e.repr_apply_apply,e.repr_apply_apply,h i]

def multiplier (e : OrthonormalBasis (Fin n) ℝ (Vec n)) (d : Fin n → ℝ) :
    Vec n →ₗ[ℝ] Vec n where
  toFun x := e.repr.symm (WithLp.toLp 2 (fun i => d i*⟪e i,x⟫))
  map_add' x y := by
    rw [← map_add]
    congr 1
    ext i
    change d i*⟪e i,x+y⟫ = d i*⟪e i,x⟫ + d i*⟪e i,y⟫
    rw [inner_add_right,mul_add]
  map_smul' a x := by
    rw [RingHom.id_apply,← map_smul]
    congr 1
    ext i
    change d i*⟪e i,a • x⟫ = a*(d i*⟪e i,x⟫)
    rw [real_inner_smul_right,mul_left_comm]

theorem multiplier_inner (e : OrthonormalBasis (Fin n) ℝ (Vec n)) (d : Fin n → ℝ)
    (x : Vec n) (i : Fin n) :
    ⟪e i,multiplier e d x⟫ = d i*⟪e i,x⟫ := by
  rw [← e.repr_apply_apply]
  change e.repr (e.repr.symm _) i = _
  rw [e.repr.apply_symm_apply]

theorem multiplier_symmetric (e : OrthonormalBasis (Fin n) ℝ (Vec n)) (d : Fin n → ℝ)
    (x y : Vec n) : ⟪x,multiplier e d y⟫ = ⟪multiplier e d x,y⟫ := by
  rw [← e.sum_inner_mul_inner x,← e.sum_inner_mul_inner (multiplier e d x)]
  apply sum_congr rfl
  intro i _
  rw [real_inner_comm (e i) x,real_inner_comm (e i) (multiplier e d x),multiplier_inner,multiplier_inner]
  ring

theorem multiplier_norm (e : OrthonormalBasis (Fin n) ℝ (Vec n)) (d : Fin n → ℝ)
    (x : Vec n) : ‖multiplier e d x‖^2 = ∑ i, (d i)^2*⟪e i,x⟫^2 := by
  rw [← e.sum_sq_inner_right]
  simp only [multiplier_inner,mul_pow]

namespace Sample
variable (s : Sample B) (ω : s.Ω) (a : ℝ)
def reciprocal (i : Fin s.n) := (s.eig ω i-a)⁻¹
def resolvent := multiplier (s.basis ω) (s.reciprocal ω a)
def offSpectrum := ∀ i, s.eig ω i ≠ a
def hsSq := ∑ i, (s.reciprocal ω a i)^2

theorem resolvent_norm (x : Vec s.n) :
    ‖s.resolvent ω a x‖^2 = ∑ i, (s.reciprocal ω a i)^2*⟪s.basis ω i,x⟫^2 :=
  multiplier_norm _ _ _

theorem resolvent_symmetric (x y : Vec s.n) :
    ⟪x,s.resolvent ω a y⟫ = ⟪s.resolvent ω a x,y⟫ :=
  multiplier_symmetric _ _ _ _

theorem reciprocal_identity {r t u : ℝ} (hr : 0 < r) (ht : r*t-u ≠ 0) (y : ℝ) :
    t*((r*t-u)⁻¹*y) = u/r*((r*t-u)⁻¹*y)+r⁻¹*y := by
  field_simp
  linear_combination y * mul_inv_cancel₀ ht

theorem resolvent_eq (ha : s.offSpectrum ω a) (x : Vec s.n) :
    s.op ω (s.resolvent ω a x) =
      (a/√s.N) • s.resolvent ω a x + (√s.N)⁻¹ • x := by
  apply basis_ext (s.basis ω)
  intro i
  rw [s.op_inner,inner_add_right,real_inner_smul_right,real_inner_smul_right,
    resolvent,multiplier_inner]
  have hn := Real.sqrt_pos.mpr s.positive
  have hne := sub_ne_zero.mpr (ha i)
  change √s.N*s.ev ω i-a ≠ 0 at hne
  exact reciprocal_identity hn hne _

theorem resolvent_normalized (ha : s.offSpectrum ω a) (x : Vec s.n) :
    s.normalized ω (s.resolvent ω a x) = (a/s.N) • s.resolvent ω a x + s.N⁻¹ • x := by
  change (√s.N)⁻¹ • s.op ω (s.resolvent ω a x) = _
  rw [s.resolvent_eq ω a ha,smul_add,smul_smul,smul_smul,← mul_inv,
    Real.mul_self_sqrt s.positive.le,inv_mul_eq_div,div_div,
    Real.mul_self_sqrt s.positive.le]
end Sample
end TwoPoint
