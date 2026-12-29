import TwoPoint.SpanBasis
import TwoPoint.FrameComparison

/-! Coefficients and perturbations for the equation at a net point,
§13, step 1. -/
noncomputable section
open Real Finset
open scoped RealInnerProductSpace
namespace TwoPoint
variable {B K M t : ℝ} {n r : ℕ} {V W : Fin n → Vec r}
  {H : Vec n →ₗ[ℝ] Vec n} {w : Vec n} {L : Submodule ℝ (Vec n)}

def FrameEquation (H : Vec n →ₗ[ℝ] Vec n) (w : Vec n) (M : ℝ) (V : Fin n → Vec r) :=
  ∀ j : Fin r, ∃ (a : Vec r) (b : ℝ), ‖a‖ ≤ M ∧ |b| ≤ M ∧
    H (frameColumn V j) = analysisMap V a + b • w

theorem frame_equation (e : OrthonormalBasis (Fin r) ℝ L) (h : MapControl H w L M) :
    FrameEquation H w M (basisRows e) := by
  obtain ⟨T,f,hb,he⟩ := h
  intro j
  have ht := T.le_opNorm (e j)
  have hf := f.le_opNorm (e j)
  rw [e.norm_eq_one,mul_one] at ht
  rw [e.norm_eq_one,mul_one,Real.norm_eq_abs] at hf
  refine ⟨e.repr (T (e j)),f (e j),?_,by linarith [norm_nonneg T],?_⟩
  · rw [e.repr.norm_map]
    linarith [norm_nonneg f]
  · have hm : analysisMap (basisRows e) (e.repr (T (e j))) = (T (e j) : Vec n) := by
      ext i
      rw [analysis_apply,basis_project,LinearIsometryEquiv.symm_apply_apply]
    rw [hm,basis_column,he]

theorem frameColumn_energy (V : Fin n → Vec r) :
    energy (fun j => frameColumn V j) = energy V := by
  simp only [energy,← coord_energy]
  rw [sum_comm]
  rfl

theorem column_dist (h : energy (V-W) ≤ (8*t)^2) (ht : 0 < t) (j : Fin r) :
    ‖frameColumn V j-frameColumn W j‖ ≤ 8*t := by
  apply le_of_sq_le_sq _ (by positivity)
  apply le_trans _ h
  rw [← frameColumn_energy]
  exact single_le_sum (f := fun k => ‖frameColumn (V-W) k‖^2)
    (fun _ _ => sq_nonneg _) (mem_univ j)

theorem analysis_dist (h : energy (V-W) ≤ (8*t)^2) (ht : 0 < t) (a : Vec r) :
    ‖analysisMap V a-analysisMap W a‖ ≤ 8*t*‖a‖ := by
  have he : analysisMap V a-analysisMap W a = analysisMap (V-W) a := by
    ext i
    simp [analysis_apply,inner_sub_left]
  rw [he]
  apply le_of_sq_le_sq _ (by positivity)
  rw [analysis_sq,mul_pow (8*t)]
  apply le_trans _ (mul_le_mul_of_nonneg_right h (sq_nonneg _))
  unfold energy
  rw [sum_mul]
  apply sum_le_sum
  intro i _
  have hh := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm ((V-W) i) a) 2
  rwa [sq_abs,mul_pow] at hh

def stepWidth (K M : ℝ) := 2*(8*(K+M)+2)

theorem stepWidth_large (hK : 0 < K) (hM : 0 < M) : 2 < stepWidth K M := by
  unfold stepWidth
  linarith

theorem frame_residual (hK : 0 < K) (ht : 0 < t)
    (hH : ∀ x, ‖H x‖ ≤ K*‖x‖) (hw : ‖w‖ = 1)
    (hW : IsFrame W) (h : energy (V-W) ≤ (8*t)^2)
    {a a' : Vec r} {b b' : ℝ} (ha : ‖a‖ ≤ M) (ha' : ‖a-a'‖ ≤ t) (hb' : |b-b'| ≤ t)
    (j : Fin r) (he : H (frameColumn V j) = analysisMap V a + b • w) :
    ‖H (frameColumn W j) - (analysisMap W a' + b' • w)‖ ≤ stepWidth K M/2*t := by
  have h₁ : ‖H (frameColumn W j-frameColumn V j)‖ ≤ K*(8*t) := by
    apply (hH _).trans
    rw [norm_sub_rev]
    exact mul_le_mul_of_nonneg_left (column_dist h ht j) hK.le
  have h₂ := (analysis_dist h ht a).trans (mul_le_mul_of_nonneg_left ha (by positivity))
  have h₃ : ‖analysisMap W (a-a')‖ ≤ t := by
    apply le_of_sq_le_sq _ ht.le
    rw [analysis_sq,hW (a-a')]
    exact pow_le_pow_left₀ (norm_nonneg _) ha' _
  have h₄ : ‖(b-b') • w‖ ≤ t := by
    rw [norm_smul,hw,mul_one,Real.norm_eq_abs]
    exact hb'
  let x := H (frameColumn W j-frameColumn V j)
  let y := analysisMap V a-analysisMap W a
  let z := analysisMap W (a-a')
  let u := (b-b') • w
  have heq : H (frameColumn W j) - (analysisMap W a' + b' • w) = x+y+z+u := by
    unfold x y z u
    rw [map_sub,he,map_sub,sub_smul]
    abel
  rw [heq]
  unfold stepWidth
  linarith [norm_add_le x y,norm_add_le (x+y) z,norm_add_le (x+y+z) u]
end TwoPoint
