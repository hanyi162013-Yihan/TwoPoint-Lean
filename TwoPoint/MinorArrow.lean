import TwoPoint.CutBasis
import TwoPoint.TraceChange

/-! Instantiate the Schur formulas in the original product space. The
minor retains the normalization of the full matrix. -/
noncomputable section
open Real Finset
open scoped RealInnerProductSpace
namespace TwoPoint.Sample
variable {B : ℝ} (s : Sample B)

def levels (ω : s.Ω) (L x : ℝ) (i : Fin s.n) := L*s.ev ω i-x
def links (ω : s.Ω) (L : ℝ) (X : Vec s.n) (i : Fin s.n) := L*⟪s.basis ω i,X⟫

variable (j : Fin s.n) (hj : 0 < (keep j).card) (ω : s.Ω) (L x : ℝ)

abbrev keptSample (hj : 0 < (keep j).card) : Sample B := ⟨(keep j).card,hj,s.law⟩

def minorArrow : Arrow (s.levels ω L x)
    ((s.keptSample j hj).levels (s.deletion j ω).1 L x)
    ((s.keptSample j hj).links (s.deletion j ω).1 L (column (s.deletion j ω).2))
    (L * ω (j,j) - x) where
  w i := s.basis ω i j
  u i k := ⟪(s.keptSample j hj).basis (s.deletion j ω).1 k, cut (keep j) (s.basis ω i)⟫
  unit := by simpa using congrArg Complex.ofReal (basis_unit (s.basis ω) j)
  perp k := by
    exact_mod_cast basis_perp (s.basis ω) j ((s.keptSample j hj).basis (s.deletion j ω).1 k)
  col k := by
    let e : OrthonormalBasis (Fin (keep j).card) ℝ (Vec (keep j).card) :=
      (s.keptSample j hj).basis (s.deletion j ω).1
    have h := basis_cut_unit (s.basis ω) (keep j) (e k)
    rw [e.norm_eq_one,one_pow] at h
    simpa using congrArg Complex.ofReal h
  row i := by
    let e : OrthonormalBasis (Fin (keep j).card) ℝ (Vec (keep j).card) :=
      (s.keptSample j hj).basis (s.deletion j ω).1
    have h := keep_energy j (s.basis ω i)
    rw [add_comm,OrthonormalBasis.norm_eq_one,one_pow,← e.sum_sq_inner_right] at h
    simpa using congrArg Complex.ofReal h
  upper i k := by
    let m := s.keptSample j hj
    let W := (s.deletion j ω).1
    have h := congrArg (fun z => ⟪m.basis W k,z⟫) (s.deleted_basis j hj ω i)
    change ⟪m.basis W k,(show Vec (keep j).card from m.op W (cut (keep j) (s.basis ω i))) +
      (s.basis ω i j) • column (s.deletion j ω).2⟫ =
      ⟪m.basis W k,s.ev ω i • cut (keep j) (s.basis ω i)⟫ at h
    rw [inner_add_right,real_inner_smul_right,real_inner_smul_right] at h
    have he := m.op_inner W k (cut (keep j) (s.basis ω i))
    rw [he] at h
    norm_cast
    unfold levels links
    dsimp [m,W] at h
    linear_combination -L * h
  lower i := by
    let m := s.keptSample j hj
    let W := (s.deletion j ω).1
    have h := s.deleted_bottom j ω i
    let e : OrthonormalBasis (Fin (keep j).card) ℝ (Vec (keep j).card) := m.basis W
    rw [← e.sum_inner_mul_inner] at h
    norm_cast
    unfold levels links
    simp_rw [mul_assoc,← mul_sum]
    simp_rw [fun k => real_inner_comm (e k) (column (s.deletion j ω).2)] at h
    dsimp [e,m,W] at h
    linear_combination -L * h

theorem links_coupling (X : Vec s.n) (v : ℝ) :
    coupling (s.levels ω L x) (s.links ω L X) v =
      (L:ℂ)^2 * resolventForm (s.basis ω) (s.levels ω L x) v X := by
  unfold coupling links resolventForm
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  push_cast
  ring

end TwoPoint.Sample
