import TwoPoint.LinearTests

/-! Near-pole selection in Proposition 6.2. The two linear tests
are imposed jointly only when both radii are small enough. -/
noncomputable section
open Real MeasureTheory Set
open scoped RealInnerProductSpace
namespace TwoPoint
variable {B N l r δ ε x y g X Y e : ℝ}

namespace ColumnParameters
variable (P : ColumnParameters)
def jointAmplitude (B : ℝ) := 256*(√(π/gaussRate P.p (smallConst B)))^2
def jointCost (B : ℝ) :=
  4+P.jointAmplitude B*(P.radiusCoeff^2+(2*upperScale B+(upperScale B)^2))
def pairCost (B : ℝ) := max (P.jointCost B) ((3+P.radiusCoeff)*P.linCost B)

theorem jointCost_one (B : ℝ) : 1 ≤ P.jointCost B := by
  have := scale_pos B
  unfold jointCost jointAmplitude
  exact le_add_of_le_of_nonneg (by norm_num) (by positivity)

theorem pairCost_one (B : ℝ) : 1 ≤ P.pairCost B :=
  (P.jointCost_one B).trans (le_max_left _ _)

theorem outside_linear (hg : 0 < g) (hg' : g ≤ 1) (hX : 0 ≤ X)
    (hY : 0 ≤ Y) (he : 0 ≤ e) (hout : ¬ (X < g/3 ∧ P.radiusCoeff*X ≤ 1)) :
    P.linCost B*(Y+e) ≤ P.pairCost B*(g⁻¹^2*(X*Y)+e) := by
  have hR := P.radiusCoeff_pos
  have hL := zero_lt_one.trans_le (P.linCost_one B)
  have h₁ : g ≤ (3+P.radiusCoeff)*X := by
    by_cases h : X < g/3
    · have ht := lt_of_not_ge (fun h' => hout ⟨h,h'⟩)
      linarith
    · linarith [mul_nonneg hR.le hX]
  have h₂ : 1 ≤ (3+P.radiusCoeff)*g⁻¹^2*X := by
    rw [inv_pow,← div_eq_mul_inv,div_mul_eq_mul_div,one_le_div (by positivity)]
    exact (show g^2 ≤ g by nlinarith).trans h₁
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right _ _)
    (show 0 ≤ g⁻¹^2*(X*Y)+e by positivity) : (3+P.radiusCoeff)*P.linCost B*_ ≤ P.pairCost B*_)
  linarith [mul_le_mul_of_nonneg_right h₂ (mul_nonneg hL.le hY),
    show 0 ≤ P.radiusCoeff*P.linCost B*e by positivity, mul_nonneg hL.le he]
end ColumnParameters

namespace Sample
variable (s : Sample B) (ω : s.Ω) (P : ColumnParameters)

theorem linear_joint (hr : RegularEigenvectors P.p (s.normalized ω))
    (hN : 0 < N) (hn : √N/√s.N ≤ 2)
    (hx : x = √s.N*l) (hy : y = √s.N*r) (hne : x ≠ y)
    (hδ : δ < s.poleDistance ω x) (hε : ε < s.poleDistance ω y)
    (hl : s.poleDistance ω x < sep x y/3) (hh : s.poleDistance ω y < sep x y/3)
    (hl' : P.radiusCoeff*s.poleDistance ω x ≤ 1)
    (hh' : P.radiusCoeff*s.poleDistance ω y ≤ 1) (a : ℝ) :
    (s.law.cols s.n).real (s.checkFiber ω N P.b l δ a ∩ s.checkFiber ω N P.b r ε a) ≤
      P.jointCost B*(s.poleDistance ω x*s.poleDistance ω y+err (P.linRate B) s.N) := by
  subst x y
  let i := s.nearest ω (√s.N*l)
  let j := s.nearest ω (√s.N*r)
  have hij : i ≠ j := fun h =>
    distinct_nearest hne hl hh (congrArg (s.eig ω) h)
  let v := s.basis ω i
  let w := s.basis ω j
  have hv : ‖v‖ = 1 := (s.basis ω).norm_eq_one _
  have hw : ‖w‖ = 1 := (s.basis ω).norm_eq_one _
  have hreg := hr v w hv hw _ _ (s.basis_eigen ω i) (s.basis_eigen ω j)
  have hvL : v ∈ Submodule.span ℝ ({v,w} : Set (Vec s.n)) := Submodule.subset_span (by simp)
  have hwL : w ∈ Submodule.span ℝ ({v,w} : Set (Vec s.n)) := Submodule.subset_span (by simp)
  have hp := P.radiusCoeff_pos
  have hu : 0 ≤ s.poleDistance ω (√s.N*l) := abs_nonneg _
  have ht : 0 ≤ s.poleDistance ω (√s.N*r) := abs_nonneg _
  have hlin := joint_ball s.law.direct_torus (smallConst_bounds B).1 hreg hvL hwL hv hw
    ((s.basis ω).orthonormal.inner_eq_zero hij) 0 0
    (mul_nonneg hp.le hu) (mul_nonneg hp.le ht) hl' hh'
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans (hlin.trans ?_)
  · rintro z ⟨hz,hz'⟩
    exact ⟨by simpa only [sub_zero] using s.nearest_linear ω P hN hn hδ.le le_rfl hz,
      by simpa only [sub_zero] using s.nearest_linear ω P hN hn hε.le le_rfl hz'⟩
  have h₁ : err P.p.b s.N ≤ err (P.linRate B) s.N :=
    err_mono (min_le_left _ _) s.positive.le
  have h₂ : err (flatRate P.p (smallConst B)) s.N ≤ err (P.linRate B) s.N :=
    err_mono (min_le_right _ _) s.positive.le
  have he := err_pos (P.linRate B) s.N
  have hU := scale_pos B
  have hA : 0 ≤ P.jointAmplitude B := by unfold ColumnParameters.jointAmplitude; positivity
  let V := 2*upperScale B+(upperScale B)^2
  have hV : 0 ≤ V := by unfold V; positivity
  let D := s.poleDistance ω (√s.N*l)
  let E := s.poleDistance ω (√s.N*r)
  change P.jointAmplitude B*(P.radiusCoeff*D*(P.radiusCoeff*E)+V*err P.p.b s.N) +
    4*err (flatRate P.p (smallConst B)) s.N ≤
    (4+P.jointAmplitude B*(P.radiusCoeff^2+V))*(D*E+err (P.linRate B) s.N)
  have hDE : 0 ≤ D*E := mul_nonneg hu ht
  linarith [mul_le_mul_of_nonneg_left h₁ (mul_nonneg hA hV),mul_nonneg (mul_nonneg hA hV) hDE,
    show 0 ≤ P.jointAmplitude B*P.radiusCoeff^2*err (P.linRate B) s.N by positivity]
end Sample
end TwoPoint
