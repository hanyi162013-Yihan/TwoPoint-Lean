import TwoPoint.CrossAction
import TwoPoint.CrossCharacteristic

/-! Aggregating the Fourier coefficients over the frame columns. -/
noncomputable section
open Real MeasureTheory Finset
open scoped RealInnerProductSpace
namespace TwoPoint
variable {B : ℝ} {n r : ℕ}

def crossAddress (D : Finset (Fin n)) (p : Fin Dᶜ.card × Fin D.card) :=
  crossIndex D (⟨idx D p.2,idx_mem _ _⟩,⟨idx Dᶜ p.1,idx_mem _ _⟩)

theorem crossAddress_injective (D : Finset (Fin n)) : Function.Injective (crossAddress D) := by
  intro p q h
  have hh := cross_injective D h
  exact Prod.ext ((idx Dᶜ).injective (congrArg (fun x => x.2.val) hh))
    ((idx D).injective (congrArg (fun x => x.1.val) hh))

theorem cross_tri (D : Finset (Fin n)) (x y : Vec n) (i : Fin Dᶜ.card) (j : Fin D.card) :
    triWeight x y (crossAddress D (i,j)) =
      cut Dᶜ x i * cut D y j + cut D x j * cut Dᶜ y i := by
  have hn : idx D j ≠ idx Dᶜ i := fun h => mem_compl.mp (idx_mem Dᶜ i) (h ▸ idx_mem D j)
  rcases lt_or_gt_of_ne hn with h|h
  · simp [crossAddress,crossIndex,triWeight,cut_apply,h,h.le,add_comm]
  · simp [crossAddress,crossIndex,triWeight,cut_apply,h,h.le]

theorem cross_inner (D : Finset (Fin n)) (P : Fin Dᶜ.card → Col D.card) (x y : Vec n) :
    ⟪x,crossAction D P y⟫ =
      ∑ i, ∑ j, triWeight x y (crossAddress D (i,j))*P i j := by
  rw [crossAction,inner_add_right,LinearMap.adjoint_inner_right,LinearMap.adjoint_inner_right,
    EuclideanSpace.inner_eq_star_dotProduct,EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct,Pi.star_apply,star_trivial,rectMap_apply,rectAdjoint_coord,sum_mul,cross_tri]
  rw [sum_comm (f := fun j i => cut Dᶜ y i*P i j*cut D x j),← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_add_distrib]
  exact sum_congr rfl fun j _ => by ring

def matrixCoeff (V : Fin n → Vec r) (Z : Fin r → Vec n) (t : ℝ) (ij : Fin n × Fin n) :=
  fourierUnit/t * ∑ j, triWeight (Z j) (frameColumn V j) ij

theorem cross_phase (D : Finset (Fin n)) (P : Fin Dᶜ.card → Col D.card)
    (V : Fin n → Vec r) (Z : Fin r → Vec n) (t : ℝ) :
    matrixPhase t Z (crossColumns D P V) =
      2*π*∑ i, rowForm (fun k => matrixCoeff V Z t (crossAddress D (i,k))) (P i) := by
  unfold matrixPhase crossColumns rowForm matrixCoeff
  simp_rw [cross_inner]
  rw [sum_comm,mul_sum]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro k _
  rw [← sum_mul,mul_assoc]

def Sample.frameImage (s : Sample B) (V : Fin s.n → Vec r) (ω : s.Ω) :=
  fun j => (s.matrix ω).toEuclideanLin (frameColumn V j)

theorem symmetric_phase (s : Sample B) (ω : s.Ω) (V : Fin s.n → Vec r) (Q Z : Fin r → Vec s.n)
    (t : ℝ) : matrixPhase t Z (s.frameImage V ω - Q) =
      2*π*rowForm (matrixCoeff V Z t) ω + -(matrixPhase t Z Q) := by
  simp only [matrixPhase,Sample.frameImage,Pi.sub_apply,inner_sub_right,tri_representation,
    sum_sub_distrib,rowForm,matrixCoeff]
  rw [sum_comm,mul_sub,mul_sub,sub_eq_add_neg]
  congr 2
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  rw [← sum_mul,mul_assoc]

theorem compare_phase (s : Sample B) (D : Finset (Fin s.n)) (V : Fin s.n → Vec r)
    (Q Z : Fin r → Vec s.n) (t : ℝ) :
    (∫ ω, cos (matrixPhase t Z (s.frameImage V ω-Q)) ∂s.μ) ≤
      ∫ P, cos (matrixPhase t Z (crossColumns D P V)) ∂LazyMatrix s.law Dᶜ.card D.card := by
  simp_rw [symmetric_phase,cross_phase]
  exact s.law.cross_char _ _ (crossAddress_injective D)
end TwoPoint
