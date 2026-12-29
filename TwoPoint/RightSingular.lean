import TwoPoint.SmallSingular

/-! Relating (11.5) to the singular values of a rectangular linear map,
with their full multiplicities. -/
noncomputable section
open Real Finset
open scoped RealInnerProductSpace
namespace TwoPoint
variable {n l k : ℕ}

theorem vec_rank (n : ℕ) : Module.finrank ℝ (Vec n) = n := by
  rw [finrank_euclideanSpace,Fintype.card_fin]

abbrev rectMap (P : Fin l → Col n) : Vec n →ₗ[ℝ] Vec l :=
  (analysisMap (fun i => column (P i))).toLinearMap

def rightBasis (P : Fin l → Col n) :=
  (rectMap P).isSymmetric_adjoint_comp_self.eigenvectorBasis (vec_rank n)

def singularDeficit (P : Fin l → Col n) (s : ℝ) :=
  univ.filter (fun i : Fin n => ((rectMap P).singularValues i)^2 ≤ s*l)

theorem gram_eq (P : Fin l → Col n) (i : Fin n) :
    (LinearMap.adjoint (rectMap P)) (rectMap P (rightBasis P i)) =
      ((rectMap P).singularValues i)^2 • rightBasis P i := by
  let T := rectMap P
  let e := rightBasis P
  let r := T.isSymmetric_adjoint_comp_self.eigenvalues (vec_rank n) i
  have h : LinearMap.adjoint T (T (e i)) = r • e i :=
    T.isSymmetric_adjoint_comp_self.apply_eigenvectorBasis (vec_rank n) i
  have hr : 0 ≤ r := by
    have ht : ⟪e i,LinearMap.adjoint T (T (e i))⟫ = ‖T (e i)‖^2 := by
      rw [LinearMap.adjoint_inner_right,real_inner_self_eq_norm_sq]
    rw [h,real_inner_smul_right,real_inner_self_eq_norm_sq,e.norm_eq_one,one_pow,mul_one] at ht
    exact ht.symm ▸ sq_nonneg _
  rw [LinearMap.singularValues_fin _ (vec_rank n),sq_sqrt hr]
  exact h

theorem gram_norm (P : Fin l → Col n) (x : Vec n) :
    ‖rectMap P x‖^2 = ∑ i, ((rectMap P).singularValues (i:Fin n))^2 * ⟪rightBasis P i,x⟫^2 := by
  rw [← real_inner_self_eq_norm_sq,← LinearMap.adjoint_inner_right,
    ← (rightBasis P).sum_inner_mul_inner x]
  apply sum_congr rfl
  intro i _
  rw [LinearMap.adjoint_inner_right,← LinearMap.adjoint_inner_left,gram_eq,
    real_inner_smul_left,real_inner_comm x]
  ring

theorem singular_direction_norm (P : Fin l → Col n) (i : Fin n) :
    ‖rectMap P (rightBasis P i)‖^2 = ((rectMap P).singularValues i)^2 := by
  rw [← real_inner_self_eq_norm_sq,← LinearMap.adjoint_inner_right,gram_eq,
    real_inner_smul_right,real_inner_self_eq_norm_sq,OrthonormalBasis.norm_eq_one,one_pow,mul_one]

def frameRows (e : Fin k → Vec n) (i : Fin n) := column (fun j => e j i)

theorem frameRows_isFrame {e : Fin k → Vec n} (he : Orthonormal ℝ e) :
    IsFrame (frameRows e) := by
  intro x
  have hh (i : Fin n) : ⟪frameRows e i,x⟫ = (∑ j, x j • e j) i := by
    rw [EuclideanSpace.inner_eq_star_dotProduct,← axis_inner,inner_sum]
    simp only [dotProduct,Pi.star_apply,star_trivial,real_inner_smul_right,axis_inner]
    rfl
  simp_rw [hh,coord_energy]
  rw [← real_inner_self_eq_norm_sq,sum_inner,← coord_energy x]
  apply sum_congr rfl
  intro i _
  rw [real_inner_smul_left,he.inner_right_sum x.ofLp (mem_univ i),sq]

theorem frameRows_test (e : Fin k → Vec n) (P : Fin l → Col n) :
    testLoss (frameRows e) P = ∑ j, ‖rectMap P (e j)‖^2 := by
  unfold testLoss
  simp_rw [← coord_energy]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro i _
  have h : synthesis (frameRows e) (P i) j = rectMap P (e j) i := by
    rw [synthesis_coord]
    change _ = ⟪column (P i),e j⟫
    rw [real_inner_comm,EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct,Pi.star_apply,star_trivial]
    rfl
  rw [h]

theorem singular_frame (P : Fin l → Col n) (s : ℝ) (hk : k ≤ (singularDeficit P s).card) :
    HasSmallFrame P k s := by
  obtain ⟨J,hJ,hk'⟩ := exists_subset_card_eq hk
  let f := J.orderEmbOfFin hk'
  let e := rightBasis P ∘ f
  have he : Orthonormal ℝ e := (rightBasis P).orthonormal.comp f f.injective
  refine ⟨frameRows e,frameRows_isFrame he,?_⟩
  rw [frameRows_test]
  have h (j : Fin k) : ‖rectMap P (e j)‖^2 ≤ s*l := by
    change ‖rectMap P (rightBasis P (f j))‖^2 ≤ _
    rw [singular_direction_norm]
    exact (mem_filter.mp (hJ (J.orderEmbOfFin_mem hk' j))).2
  simpa [mul_comm] using sum_le_sum (s := univ) fun j _ => h j
end TwoPoint
