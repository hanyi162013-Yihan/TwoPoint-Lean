import TwoPoint.DoubleLaw

/-! Two copies of one frame in independent blocks. Both the torus cost
and the row transform separate exactly. -/
noncomputable section
open MeasureTheory ProbabilityTheory Real Finset
open scoped RealInnerProductSpace
namespace TwoPoint
variable {n r l : ℕ} {B t M : ℝ}

def joinVec (x y : Vec r) : Vec (r+r) := column (Fin.append x.ofLp y.ofLp)
def doubleFrame (X : Fin n → Vec r) : Fin (n+n) → Vec (r+r) :=
  Fin.append (fun i => joinVec (X i) 0) (fun i => joinVec 0 (X i))

theorem inner_join (g : Vec (r+r)) (x y : Vec r) :
    ⟪g,joinVec x y⟫ = ⟪(splitVec r r g).1,x⟫ + ⟪(splitVec r r g).2,y⟫ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct,dotProduct,Pi.star_apply,star_trivial]
  rw [Fin.sum_univ_add]
  simp only [joinVec,column,WithLp.ofLp_toLp,Fin.append_left,Fin.append_right]
  rfl

theorem double_torus (X : Fin n → Vec r) (z : ℝ × ℝ) (t : ℝ) (g : Vec (r+r)) :
    torSq (dilate z (dualRow (doubleFrame X) t g)) =
      torSq (dilate z (dualRow X t (splitVec r r g).1)) +
      torSq (dilate z (dualRow X t (splitVec r r g).2)) := by
  unfold torSq
  rw [Fin.sum_univ_add]
  simp only [dilate,dualRow,doubleFrame,Fin.append_left,Fin.append_right,inner_join,
    inner_zero_right,zero_add,add_zero]

theorem TorusBudget.double {X : Fin n → Vec r} (h : TorusBudget B X t M) :
    TorusBudget B (doubleFrame X) t (M^2) := by
  intro z hz
  let f := fun g => err (jointRate B) (torSq (dilate z (dualRow X t g)))
  let μ := stdGaussian (Vec r)
  have hi : Integrable f μ := torWeight_integrable
    (f := fun g => dilate z (dualRow X t g)) (by unfold dilate dualRow; fun_prop) (jointRate_pos B)
  have he (g : Vec (r+r)) : err (jointRate B) (torSq (dilate z (dualRow (doubleFrame X) t g))) =
      f (splitVec r r g).1*f (splitVec r r g).2 := by
    rw [double_torus,err,mul_add,exp_add]
    rfl
  simp_rw [he]
  have hh := preserving_integral (splitVec_law r r) (hi.mul_prod hi)
  apply hh.le.trans
  rw [integral_prod_mul f f,← sq]
  exact pow_le_pow_left₀ (integral_nonneg fun _ => (err_pos _ _).le) (h z hz) 2

theorem double_synthesis (X : Fin n → Vec r) (w : Col (n+n)) :
    ‖synthesis (doubleFrame X) w‖^2 =
      ‖synthesis X (splitCol n n w).1‖^2 + ‖synthesis X (splitCol n n w).2‖^2 := by
  simp_rw [← coord_energy,synthesis_coord]
  rw [Fin.sum_univ_add]
  have h₁ (i : Fin r) : ∑ j, w j*doubleFrame X j (Fin.castAdd r i) =
      ∑ j, (splitCol n n w).1 j * X j i := by
    rw [Fin.sum_univ_add]
    simp only [doubleFrame,joinVec,column,WithLp.ofLp_toLp,Fin.append_left,Fin.append_right]
    simp [splitCol]
  have h₂ (i : Fin r) : ∑ j, w j*doubleFrame X j (Fin.natAdd r i) =
      ∑ j, (splitCol n n w).2 j * X j i := by
    rw [Fin.sum_univ_add]
    simp only [doubleFrame,joinVec,column,WithLp.ofLp_toLp,Fin.append_left,Fin.append_right]
    simp [splitCol]
  simp_rw [h₁,h₂]

theorem double_rowLoss (X : Fin n → Vec r) (t : ℝ) (P : Fin l → Col (n+n)) :
    rowLoss (doubleFrame X) 0 t P =
      rowLoss X 0 t (splitRows n n P).1 + rowLoss X 0 t (splitRows n n P).2 := by
  simp only [rowLoss,Pi.zero_apply,sub_zero,div_pow,double_synthesis,add_div,sum_add_distrib]
  rfl
end TwoPoint
