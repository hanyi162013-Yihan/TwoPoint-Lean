import TwoPoint.SchurRoot

/-! Moving from a random root to a deterministic center. The norm error
costs the inverse pole distance. The phase error does not incur that loss. -/
noncomputable section
open Real Finset
open scoped RealInnerProductSpace
namespace TwoPoint.Uniform
variable {n : ℕ} {B N η z h r a : ℝ}

theorem response_inner (m : Sample B) (W : m.Ω) (N z : ℝ) (u : Vec m.n) (i : Fin m.n) :
    ⟪m.basis W i,response N (m.op W).toLinearMap z u⟫ =
      (z-√N*m.ev W i)*⟪m.basis W i,u⟫ := by
  unfold response
  rw [inner_sub_right,real_inner_smul_right,real_inner_smul_right,
    ContinuousLinearMap.coe_coe,m.op_inner]
  ring

def away (m : Sample B) (W : m.Ω) (N z h : ℝ) :=
  ∀ i, h ≤ |z-√N*m.ev W i|

theorem move_response (m : Sample B) (W : m.Ω) {X u : Vec m.n}
    (hh : 0 < h) (hp : away m W N z h) (hz : |η-z| ≤ r)
    (hu : response N (m.op W).toLinearMap η u = X) :
    ∃ v : Vec m.n, response N (m.op W).toLinearMap z v = X ∧
      ‖v-u‖ ≤ r/h*‖u‖ := by
  let d := fun i => (z-√N*m.ev W i)⁻¹
  let v := multiplier (m.basis W) d X
  have hne (i) : z-√N*m.ev W i ≠ 0 := abs_pos.mp (hh.trans_le (hp i))
  have hv : response N (m.op W).toLinearMap z v = X := by
    apply basis_ext (m.basis W)
    intro i
    rw [response_inner,show v = _ from rfl,multiplier_inner]
    exact mul_inv_cancel_left₀ (hne i) _
  have h₁ (i) : |⟪m.basis W i,v-u⟫| ≤ r/h*|⟪m.basis W i,u⟫| := by
    have he : (z-√N*m.ev W i)*⟪m.basis W i,v-u⟫ = (η-z)*⟪m.basis W i,u⟫ := by
      have H := congrArg (fun w => ⟪m.basis W i,w⟫) (hv.trans hu.symm)
      rw [response_inner,response_inner] at H
      rw [inner_sub_right]
      linarith
    have H := congrArg abs he
    rw [abs_mul,abs_mul] at H
    rw [div_mul_eq_mul_div,le_div_iff₀ hh,mul_comm]
    exact (mul_le_mul_of_nonneg_right (hp i) (abs_nonneg _)).trans
      (H.le.trans (mul_le_mul_of_nonneg_right hz (abs_nonneg _)))
  refine ⟨v,hv,?_⟩
  have hr := (abs_nonneg _).trans hz
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,← (m.basis W).sum_sq_inner_right,← (m.basis W).sum_sq_inner_right u,mul_sum]
  apply sum_le_sum
  intro i _
  simpa only [mul_pow,sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (h₁ i) 2

theorem phase_change {T : Vec n →ₗ[ℝ] Vec n} {X u v : Vec n}
    (hs : ∀ x y, ⟪x,T y⟫ = ⟪T x,y⟫)
    (hu : response N T η u = X) (hv : response N T z v = X)
    (h : ⟪X,u⟫ = (η-√N*a)/N) :
    ⟪X,v⟫ - (z-√N*a)/N = (η-z)*(1/N+⟪u,v⟫) := by
  have h₁ := congrArg (fun w => ⟪w,v⟫) hu
  have h₂ := congrArg (fun w => ⟪u,w⟫) hv
  simp only [response,inner_sub_left,inner_sub_right,real_inner_smul_left,
    real_inner_smul_right,hs] at h₁ h₂
  rw [real_inner_comm] at h
  rw [div_eq_mul_inv] at h ⊢
  rw [one_div]
  linarith

theorem phase_error {T : Vec n →ₗ[ℝ] Vec n} {X u v : Vec n}
    (hs : ∀ x y, ⟪x,T y⟫ = ⟪T x,y⟫) (hn : 1 ≤ N)
    (hu : response N T η u = X) (hv : response N T z v = X)
    (h : ⟪X,u⟫ = (η-√N*a)/N) (hz : |η-z| ≤ r) :
    |⟪X,v⟫ - (z-√N*a)/N| ≤ r*(1+‖u‖*‖v‖) := by
  rw [phase_change hs hu hv h,abs_mul]
  apply mul_le_mul hz _ (abs_nonneg _) ((abs_nonneg _).trans hz)
  apply (abs_add_le _ _).trans
  have hn' : 0 < N := by linarith
  exact add_le_add (by rw [abs_of_pos (by positivity : 0 < 1/N),div_le_iff₀ hn',one_mul]; exact hn)
    (abs_real_inner_le_norm _ _)
end TwoPoint.Uniform
