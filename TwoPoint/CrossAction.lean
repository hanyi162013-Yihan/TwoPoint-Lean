import TwoPoint.SplitFrame
import TwoPoint.CutBasis
import TwoPoint.FramePenalty
import TwoPoint.LinearTail

/-! The symmetric off-diagonal block action in (12.1). -/
noncomputable section
open Real MeasureTheory Finset
open scoped RealInnerProductSpace
namespace TwoPoint
variable {n r d l : ℕ}

def crossAction (D : Finset (Fin n)) (P : Fin Dᶜ.card → Col D.card) (v : Vec n) :=
  (cut Dᶜ).adjoint (rectMap P (cut D v)) +
  (cut D).adjoint ((rectMap P).adjoint (cut Dᶜ v))

theorem cut_other_adjoint (D : Finset (Fin n)) (x : Vec Dᶜ.card) :
    cut D ((cut Dᶜ).adjoint x) = 0 := by
  ext i
  have h : cut Dᶜ (axis (idx D i)) = 0 := by
    ext j
    have hn : idx Dᶜ j ≠ idx D i :=
      fun he => mem_compl.mp (idx_mem Dᶜ j) (he.symm ▸ idx_mem D i)
    simp [cut_apply,axis,hn]
  rw [cut_apply,← inner_axis,LinearMap.adjoint_inner_left,h,inner_zero_right]
  rfl

theorem cross_energy (D : Finset (Fin n)) (P : Fin Dᶜ.card → Col D.card) (v : Vec n) :
    ‖crossAction D P v‖^2 = ‖rectMap P (cut D v)‖^2 +
      ‖(rectMap P).adjoint (cut Dᶜ v)‖^2 := by
  unfold crossAction
  rw [norm_add_sq_real,LinearMap.adjoint_inner_right,cut_other_adjoint,inner_zero_left,
    ← real_inner_self_eq_norm_sq,LinearMap.adjoint_inner_left,cut_adjoint,
    ← real_inner_self_eq_norm_sq ((cut D).adjoint _),LinearMap.adjoint_inner_left,cut_adjoint]
  simp

theorem rectMap_apply (P : Fin l → Col d) (v : Vec d) (i : Fin l) :
    rectMap P v i = ∑ k, v k*P i k := by
  change ⟪column (P i),v⟫ = _
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct,column]

theorem crossAction_continuous (D : Finset (Fin n)) (v : Vec n) :
    Continuous (fun P => crossAction D P v) := by
  have hu : Continuous (fun P : Fin Dᶜ.card → Col D.card => rectMap P (cut D v)) := by
    exact column_continuous.comp (show Continuous (fun P : Fin Dᶜ.card → Col D.card =>
      fun i => rectMap P (cut D v) i) by simp only [rectMap_apply]; fun_prop)
  have hv : Continuous (fun P : Fin Dᶜ.card → Col D.card => (rectMap P).adjoint (cut Dᶜ v)) := by
    exact column_continuous.comp (show Continuous (fun P : Fin Dᶜ.card → Col D.card =>
      fun i => (rectMap P).adjoint (cut Dᶜ v) i) by simp only [rectAdjoint_coord]; fun_prop)
  exact (((cut Dᶜ).adjoint.continuous_of_finiteDimensional).comp hu).add
    (((cut D).adjoint.continuous_of_finiteDimensional).comp hv)

def crossColumns (D : Finset (Fin n)) (P : Fin Dᶜ.card → Col D.card)
    (V : Fin n → Vec r) := fun j => crossAction D P (frameColumn V j)

theorem cross_penalty (D : Finset (Fin n)) (P : Fin Dᶜ.card → Col D.card) (V : Fin n → Vec r) :
    framePenalty P (splitFrame D V) = (n:ℝ)*energy (crossColumns D P V) := by
  unfold framePenalty energy crossColumns
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  rw [cross_energy,mul_add,← coord_energy,← coord_energy,mul_sum,mul_sum]
  simp only [rectMap_apply,rectAdjoint_coord,cut_apply,splitFrame,trimRows,frameColumn,
    column,Pi.smul_apply,PiLp.smul_apply,smul_eq_mul,mul_assoc,
    ← mul_sum,mul_pow,sq_sqrt (Nat.cast_nonneg _)]
end TwoPoint
