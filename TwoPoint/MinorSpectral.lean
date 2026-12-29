import TwoPoint.RestrictedDecay

/-! A spectral certificate for a deleted row. For a fixed realization of
the minor use its basis only inside the fiber. All conditions on the
joint distribution will instead be expressed by continuous equations. -/
noncomputable section
open MeasureTheory Real Finset
open scoped RealInnerProductSpace
namespace TwoPoint.Sample
variable {B : ℝ} (s : Sample B) (ω : s.Ω)

abbrev ev := (s.hermitian ω).eigenvalues
abbrev basis := (s.hermitian ω).eigenvectorBasis

theorem op_basis (i : Fin s.n) : s.op ω (s.basis ω i) = s.ev ω i • s.basis ω i := by
  ext j
  exact congrFun ((s.hermitian ω).mulVec_eigenvectorBasis i) j

theorem op_inner (i : Fin s.n) (z : Vec s.n) :
    ⟪s.basis ω i,s.op ω z⟫ = s.ev ω i * ⟪s.basis ω i,z⟫ := by
  have hs : (s.matrix ω).toEuclideanLin.IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr (s.hermitian ω)
  change ⟪s.basis ω i,(s.matrix ω).toEuclideanLin z⟫ = _
  rw [← hs _ _]
  change ⟪s.op ω (s.basis ω i),z⟫ = _
  rw [s.op_basis,real_inner_smul_left]

theorem op_residual (a : ℝ) (z : Vec s.n) :
    ‖s.op ω z - a • z‖^2 =
      ∑ i, |s.ev ω i-a|^2 * ⟪s.basis ω i,z⟫^2 := by
  rw [← (s.basis ω).sum_sq_inner_right]
  simp only [inner_sub_right,s.op_inner,real_inner_smul_right,← sub_mul,mul_pow,sq_abs]

theorem residual_eigenvalue {a e : ℝ} {z : Vec s.n} (hz : z ≠ 0)
    (h : ‖s.op ω z-a • z‖ ≤ e*‖z‖) :
    ∃ i : Fin s.n, |s.ev ω i-a| ≤ e := by
  have hi : (univ : Finset (Fin s.n)).Nonempty := ⟨⟨0,s.pos⟩,mem_univ _⟩
  obtain ⟨i,_,hi'⟩ := exists_min_image _ (fun j => |s.ev ω j-a|) hi
  have hs : |s.ev ω i-a| * ‖z‖ ≤ ‖s.op ω z-a • z‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [mul_pow,← (s.basis ω).sum_sq_inner_right z,mul_sum,s.op_residual]
    exact sum_le_sum (fun j hj => mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (abs_nonneg _) (hi' j hj) 2) (sq_nonneg _))
  exact ⟨i,le_of_mul_le_mul_right (hs.trans h) (norm_pos_iff.mpr hz)⟩

theorem forced_linear {a e M : ℝ} {x z : Vec s.n} {X : Fin s.n → ℝ}
    (hx : ‖x‖ ≤ M) (hz : z ≠ 0) (h : ‖s.op ω z-a • z‖ ≤ e*‖z‖)
    (he : s.op ω x + WithLp.toLp 2 X = a • x) :
    ∃ i : Fin s.n, |rowForm (s.basis ω i) X| ≤ e*M := by
  obtain ⟨i,hi⟩ := s.residual_eigenvalue ω hz h
  have hX : rowForm (s.basis ω i) X = ⟪s.basis ω i,WithLp.toLp 2 X⟫ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    change _ = X ⬝ᵥ star (s.basis ω i).ofLp
    simp [rowForm,dotProduct,mul_comm]
  have he' := congrArg (fun v => ⟪s.basis ω i,v⟫) he
  simp only [inner_add_right,s.op_inner,real_inner_smul_right] at he'
  have hi' := abs_real_inner_le_norm (s.basis ω i) x
  rw [(s.basis ω).norm_eq_one,one_mul] at hi'
  refine ⟨i,?_⟩
  rw [hX,show ⟪s.basis ω i,WithLp.toLp 2 X⟫ =
    (a-s.ev ω i)*⟪s.basis ω i,x⟫ by linarith,abs_mul,abs_sub_comm a]
  exact mul_le_mul hi (hi'.trans hx) (abs_nonneg _) ((abs_nonneg _).trans hi)
end TwoPoint.Sample
