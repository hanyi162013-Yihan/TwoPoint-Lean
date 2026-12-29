import TwoPoint.RoundMoments
import TwoPoint.ForcingUpper

/-! Operator norm of the unscaled rounding error by two sphere nets. -/
noncomputable section
open MeasureTheory Real Finset
open scoped RealInnerProductSpace
namespace TwoPoint
theorem net_rectangular {n k : ℕ} (T : Vec k →L[ℝ] Vec n) (N : Finset (Vec n)) (P : Finset (Vec k))
    (hu : ∀ a ∈ N, ‖a‖ = 1) (hnet : ∀ x, ‖x‖ = 1 → ∃ a ∈ N, ‖x-a‖ ≤ 1/4)
    (hnet' : ∀ x, ‖x‖ = 1 → ∃ b ∈ P, ‖x-b‖ ≤ 1/4)
    {M : ℝ} (hM : 0 ≤ M) (h : ∀ a ∈ N, ∀ b ∈ P, |⟪a,T b⟫| ≤ M) :
    ‖T‖ ≤ 2*M := by
  have h0 := norm_nonneg T
  have ht : ‖T‖ ≤ M+‖T‖/2 := by
    apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
    intro y hy
    by_cases hz : T y = 0
    · rw [hz,norm_zero]; positivity
    have hz' := norm_pos_iff.mpr hz
    let x := ‖T y‖⁻¹ • T y
    have hx : ‖x‖ = 1 := by
      unfold x
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),inv_mul_cancel₀ hz'.ne']
    have he : ⟪x,T y⟫ = ‖T y‖ := by
      unfold x
      rw [real_inner_smul_left,real_inner_self_eq_norm_sq,sq,inv_mul_cancel_left₀ hz'.ne']
    obtain ⟨a,ha,hxa⟩ := hnet x hx
    obtain ⟨b,hb,hyb⟩ := hnet' y hy
    have h₁ := abs_real_inner_le_norm (x-a) (T y)
    have h₂ := abs_real_inner_le_norm a (T (y-b))
    rw [inner_sub_left,he] at h₁
    rw [map_sub,inner_sub_right,hu a ha,one_mul] at h₂
    have hty := T.le_opNorm y
    rw [hy,mul_one] at hty
    have h₃ := h₁.trans (mul_le_mul hxa hty (norm_nonneg _) (by norm_num))
    have hbnd := (T.le_opNorm (y-b)).trans (mul_le_mul_of_nonneg_left hyb h0)
    rw [map_sub] at hbnd
    have h₄ := h₂.trans hbnd
    linarith [(abs_le.mp h₃).2,(abs_le.mp h₄).2,(abs_le.mp (h a ha b hb)).2]
  linarith


variable {n k : ℕ}
def analysisMap (w : Fin n → Vec k) : Vec k →L[ℝ] Vec n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => column (fun i => ⟪w i,x⟫)
      map_add' := by
        intro x y
        ext i
        exact inner_add_right _ _ _
      map_smul' := by
        intro a x
        ext i
        exact real_inner_smul_right _ _ _ }

theorem analysis_apply (w : Fin n → Vec k) (x : Vec k) (i : Fin n) :
    analysisMap w x i = ⟪w i,x⟫ := rfl

namespace Rounding
abbrev GridIndex (n k : ℕ) := Fin n × Fin k
variable (z : GridIndex n k → ℝ)

def noise (b : GridIndex n k → Bool) (i : Fin n) : Vec k :=
  column (fun j => diff (z (i,j)) (b (i,j)))

theorem bilinear (x : Vec n) (y : Vec k) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    (law z).real {b | 21*√(n:ℝ) ≤ |⟪x,analysisMap (noise z b) y⟫|} ≤ 2*err 20 n := by
  let u := fun p : GridIndex n k => x p.1*y p.2
  have hu : ∑ p, u p^2 ≤ 1 := by
    rw [Fintype.sum_prod_type]
    simp only [u,mul_pow,← mul_sum,unit_mass hy,mul_one,unit_mass hx,le_refl]
  have he (b) : ⟪x,analysisMap (noise z b) y⟫ = linear z u b := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct,Pi.star_apply,star_trivial,analysis_apply,linear,Fintype.sum_prod_type]
    apply sum_congr rfl
    intro i _
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct,Pi.star_apply,star_trivial,sum_mul]
    apply sum_congr rfl
    intro j _
    change y j*diff (z (i,j)) (b (i,j))*x i = x i*y j*_
    ring
  simp_rw [he]
  exact linear_tail z u (by positivity) hu

theorem op_bound (hk : k ≤ n) :
    (law z).real {b | 42*√(n:ℝ) < ‖analysisMap (noise z b)‖} ≤ 2*err 4 n := by
  obtain ⟨N,hN,hu,hnet⟩ := sphere_net n
  obtain ⟨P,hP,hv,hnet'⟩ := sphere_net k
  let S := fun x y => {b | 21*√(n:ℝ) ≤ |⟪x,analysisMap (noise z b) y⟫|}
  have hs : {b | 42*√(n:ℝ) < ‖analysisMap (noise z b)‖} ⊆ ⋃ x ∈ N, ⋃ y ∈ P, S x y := by
    intro b hb
    change 42*√(n:ℝ) < ‖analysisMap (noise z b)‖ at hb
    by_contra h
    apply hb.not_ge
    rw [show (42:ℝ)*√(n:ℝ) = 2*(21*√(n:ℝ)) by ring]
    apply net_rectangular _ N P hu hnet hnet' (by positivity)
    exact fun x hx y hy => le_of_not_gt fun ht =>
      h (Set.mem_iUnion₂.mpr ⟨x,hx,Set.mem_iUnion₂.mpr ⟨y,hy,ht.le⟩⟩)
  apply (measureReal_mono hs (measure_ne_top _ _)).trans
  apply (measureReal_biUnion_finset_le _ _).trans
  have h₁ : max N.card P.card ≤ 9^n :=
    max_le hN (hP.trans (Nat.pow_le_pow_right (by decide) hk))
  let D := max N.card P.card
  have hD : 0 ≤ (D:ℝ) := by positivity
  have hp := err_pos 20 n
  apply le_trans _ (pay_net h₁)
  have hh (x) (hx : x ∈ N) :
      (law z).real (⋃ y ∈ P, S x y) ≤ D*(2*err 20 n) := by
    apply (measureReal_biUnion_finset_le _ _).trans
    apply (sum_le_sum fun y hy => bilinear z x y (hu x hx) (hv y hy)).trans
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast le_max_right N.card P.card) (by positivity)
  apply (sum_le_sum hh).trans
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast le_max_left N.card P.card) (by positivity)
end Rounding
end TwoPoint
