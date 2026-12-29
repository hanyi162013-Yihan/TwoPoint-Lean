import TwoPoint.ColumnCost

/-! A coordinate induction for (5.8). Subtracting one rank-one
operator preserves the Bessel bound. The loss of total squared length
is controlled by the squared length of the column being removed. -/
noncomputable section
open Real Finset
open scoped RealInnerProductSpace
namespace TwoPoint
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}

def BesselFamily (w : Fin n → E) := ∀ y : E, ∑ i, ⟪w i,y⟫^2 ≤ ‖y‖^2
def energy (w : Fin n → E) := ∑ i, ‖w i‖^2

def removeDir (u : E) : E →ₗ[ℝ] E where
  toFun x := x-⟪u,x⟫ • u
  map_add' x y := by rw [inner_add_right,add_smul]; abel
  map_smul' a x := by rw [RingHom.id_apply,real_inner_smul_right,smul_sub,smul_smul]

theorem remove_symmetric (u x y : E) : ⟪removeDir u x,y⟫ = ⟪x,removeDir u y⟫ := by
  change ⟪x-⟪u,x⟫ • u,y⟫ = ⟪x,y-⟪u,y⟫ • u⟫
  rw [inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,
    real_inner_comm u x,mul_comm]

theorem remove_norm (u y : E) :
    ‖removeDir u y‖^2 = ‖y‖^2-2*⟪u,y⟫^2+⟪u,y⟫^2*‖u‖^2 := by
  change ‖y-⟪u,y⟫ • u‖^2 = _
  rw [norm_sub_sq_real,real_inner_smul_right,real_inner_comm u y,norm_smul,
    Real.norm_eq_abs,mul_pow,sq_abs]
  ring

theorem remove_le {u : E} (hu : ‖u‖ ≤ 1) (y : E) :
    ‖removeDir u y‖^2 ≤ ‖y‖^2-⟪u,y⟫^2 := by
  rw [remove_norm]
  nlinarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hu 2)
    (sq_nonneg ⟪u,y⟫)]

theorem BesselFamily.unit {w : Fin n → E} (hw : BesselFamily w) (i : Fin n) : ‖w i‖ ≤ 1 := by
  have h := (single_le_sum (f := fun j => ⟪w j,w i⟫^2) (fun _ _ => sq_nonneg _)
    (mem_univ i)).trans (hw (w i))
  rw [real_inner_self_eq_norm_sq] at h
  nlinarith [sq_nonneg (‖w i‖^2-1)]

theorem BesselFamily.tail {w : Fin (n+1) → E} (hw : BesselFamily w) :
    BesselFamily (fun i : Fin n => w i.succ) := by
  intro y
  have h := hw y
  rw [Fin.sum_univ_succ] at h
  exact (le_add_of_nonneg_left (sq_nonneg _)).trans h

theorem BesselFamily.remove {w : Fin n → E} (hw : BesselFamily w) {u : E} (hu : ‖u‖ ≤ 1) :
    BesselFamily (fun i => removeDir u (w i)) := by
  intro y
  simp_rw [remove_symmetric]
  exact (hw _).trans ((remove_le hu y).trans (sub_le_self _ (sq_nonneg _)))

theorem BesselFamily.energy_loss {w : Fin n → E} (hw : BesselFamily w) (u : E) :
    energy w ≤ energy (fun i => removeDir u (w i))+2*‖u‖^2 := by
  have h : ∀ i, ‖w i‖^2 ≤ ‖removeDir u (w i)‖^2+2*⟪w i,u⟫^2 := by
    intro i
    rw [remove_norm,real_inner_comm u (w i)]
    linarith [mul_nonneg (sq_nonneg ⟪u,w i⟫) (sq_nonneg ‖u‖)]
  apply (sum_le_sum (s := univ) (fun i _ => h i)).trans
  rw [sum_add_distrib,← mul_sum]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hw u) (by norm_num))

theorem BesselFamily.step {w : Fin (n+1) → E} (hw : BesselFamily w) :
    BesselFamily (fun i : Fin n => removeDir (w 0) (w i.succ)) ∧
    energy w ≤ 3*‖w 0‖^2+energy (fun i : Fin n => removeDir (w 0) (w i.succ)) := by
  refine ⟨hw.tail.remove (hw.unit 0),?_⟩
  have h := hw.tail.energy_loss (w 0)
  unfold energy at *
  rw [Fin.sum_univ_succ]
  linarith
end TwoPoint
