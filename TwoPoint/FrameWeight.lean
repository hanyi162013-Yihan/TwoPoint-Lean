import TwoPoint.DoubleFrame

/-! The weight of a frame in (12.1), with second block Y/√N. -/
noncomputable section
open MeasureTheory Real Finset
open scoped RealInnerProductSpace
namespace TwoPoint
variable {B N : ℝ} {n r l : ℕ}

theorem rectAdjoint_coord (P : Fin l → Col n) (y : Vec l) (i : Fin n) :
    LinearMap.adjoint (rectMap P) y i = ∑ j, y j*P j i := by
  rw [← axis_inner,LinearMap.adjoint_inner_right]
  have he (j : Fin l) : rectMap P (axis i) j = P j i := by
    change ⟪column (P j),axis i⟫ = _
    rw [inner_axis]
    rfl
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct,Pi.star_apply,star_trivial,he]

theorem dualLoss_formula (P : Fin l → Col n) (Y : Fin r → Vec l) (N t : ℝ) :
    dualLoss P N t Y = (1/(N*t^2))*∑ j, ∑ i, (∑ a, Y j a * P a i)^2 := by
  simp only [dualLoss,← coord_energy,rectAdjoint_coord]

theorem double_dualLoss (Y : Fin r → Vec l) (N t : ℝ) (P : Fin l → Col (n+n)) :
    dualLoss P N t Y = dualLoss (splitRows n n P).1 N t Y +
      dualLoss (splitRows n n P).2 N t Y := by
  simp only [dualLoss_formula]
  rw [← mul_add,← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [Fin.sum_univ_add]
  rfl

def frameIntegrand (X : Fin n → Vec r) (Y : Fin r → Vec l) (N t : ℝ) (P : Fin l → Col n) :=
  exp (-rowLoss X 0 t P - dualLoss P N t Y)

def frameWeight (ν : EntryLaw B) (X : Fin n → Vec r) (Y : Fin r → Vec l) (N t : ℝ) :=
  ∫ P, frameIntegrand X Y N t P ∂LazyMatrix ν l n

theorem frameIntegrand_range (X : Fin n → Vec r) (Y : Fin r → Vec l) (hN : 0 < N)
    (t : ℝ) (P : Fin l → Col n) :
    0 ≤ frameIntegrand X Y N t P ∧ frameIntegrand X Y N t P ≤ 1 := by
  have h : 0 ≤ dualLoss P N t Y :=
    mul_nonneg (by positivity) (sum_nonneg fun _ _ => sq_nonneg _)
  exact ⟨(exp_pos _).le,exp_le_one_iff.mpr (by linarith [rowLoss_nonneg X 0 t P])⟩

theorem frameIntegrand_continuous (N t : ℝ) {Ω : Type*} [TopologicalSpace Ω]
    {X : Ω → Fin n → Vec r} {Y : Ω → Fin r → Vec l} {P : Ω → Fin l → Col n}
    (hX : Continuous X) (hY : Continuous Y) (hP : Continuous P) :
    Continuous (fun z => frameIntegrand (X z) (Y z) N t (P z)) := by
  simp only [frameIntegrand,dualLoss_formula,rowLoss,Pi.zero_apply,sub_zero,synthesis]
  fun_prop

theorem frameIntegrand_integrable (X : Fin n → Vec r) (Y : Fin r → Vec l) (hN : 0 < N)
    (t : ℝ) {μ : Measure (Fin l → Col n)} [IsFiniteMeasure μ] :
    Integrable (frameIntegrand X Y N t) μ := by
  apply bounded_integrable _ (frameIntegrand_range X Y hN t)
  exact (frameIntegrand_continuous _ _ (continuous_const (y := X))
    (continuous_const (y := Y)) continuous_id).stronglyMeasurable

theorem frameWeight_sq (ν : EntryLaw B) (X : Fin n → Vec r) (Y : Fin r → Vec l)
    (hN : 0 < N) (t : ℝ) :
    frameWeight ν X Y N t ^ 2 =
      ∫ P, exp (-rowLoss (doubleFrame X) 0 t P - dualLoss P N t Y)
        ∂LazyMatrix ν l (n+n) := by
  let μ := LazyMatrix ν l n
  let f := frameIntegrand X Y N t
  have hi : Integrable f μ := frameIntegrand_integrable X Y hN t
  change (∫ P, f P ∂μ)^2 = _
  rw [sq,← integral_prod_mul,← preserving_integral (splitRows_law ν n n l) (hi.mul_prod hi)]
  apply integral_congr_ae
  filter_upwards with P
  rw [double_rowLoss,double_dualLoss]
  unfold f frameIntegrand
  rw [← exp_add]
  congr 1
  ring
end TwoPoint
