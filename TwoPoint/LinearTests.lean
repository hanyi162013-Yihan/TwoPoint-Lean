import TwoPoint.BoundedColumn
import TwoPoint.JointBall
import TwoPoint.Seeds

/-! The linear test at a nearest eigenvector, including exact poles.
The constants will also be used for two directions. -/
noncomputable section
open Real MeasureTheory Set
open scoped RealInnerProductSpace
namespace TwoPoint
variable {B N K l r δ ε t : ℝ}

namespace ColumnParameters
variable (P : ColumnParameters)
def linRate (B : ℝ) := min P.p.b (flatRate P.p (smallConst B))
def radiusCoeff := 3/P.b
def linCost (B : ℝ) :=
  5+Sample.lineCost B P.p*(P.radiusCoeff+upperScale B)

theorem linRate_pos (B : ℝ) : 0 < P.linRate B :=
  lt_min P.p.positive.2.2.2.2 (flatRate_pos _ (smallConst_bounds B).1)
theorem radiusCoeff_pos : 0 < P.radiusCoeff := div_pos (by norm_num) P.hb
theorem linCost_one (B : ℝ) : 1 ≤ P.linCost B := by
  have := P.radiusCoeff_pos
  have := scale_pos B
  unfold linCost Sample.lineCost
  exact le_add_of_le_of_nonneg (by norm_num) (by positivity)
end ColumnParameters

namespace Sample
variable (s : Sample B) (ω : s.Ω) (P : ColumnParameters)

def checkFiber (N b l δ a : ℝ) : Set (Col s.n) :=
  {x | (ω,a,x) ∈ s.columnCheck N b l δ}

theorem nearest_linear (hN : 0 < N) (hn : √N/√s.N ≤ 2)
    (ht : δ ≤ t) (hd : s.poleDistance ω (√s.N*l) ≤ t)
    {a : ℝ} {x : Col s.n} (hx : x ∈ s.checkFiber ω N P.b l δ a) :
    |rowForm (s.basis ω (s.nearest ω (√s.N*l))) x| ≤ P.radiusCoeff*t := by
  have hp : 0 ≤ s.poleDistance ω (√s.N*l) := abs_nonneg _
  apply (s.check_linear P.hb hN hx _).trans
  change (δ+√N/√s.N*s.poleDistance ω (√s.N*l))/P.b ≤ 3/P.b*t
  rw [div_mul_eq_mul_div 3]
  apply div_le_div_of_nonneg_right _ P.hb.le
  linarith [mul_le_mul_of_nonneg_right hn hp]

theorem linear_test_bound (hr : RegularEigenvectors P.p (s.normalized ω))
    (hN : 0 < N) (hn : √N/√s.N ≤ 2) (ht : δ ≤ t)
    (hd : s.poleDistance ω (√s.N*l) ≤ t) (a : ℝ) :
    (s.law.cols s.n).real (s.checkFiber ω N P.b l δ a) ≤
      P.linCost B*(min 1 t+err (P.linRate B) s.N) := by
  have ht' := (show 0 ≤ s.poleDistance ω (√s.N*l) from abs_nonneg _).trans hd
  have he := err_pos (P.linRate B) s.N
  rcases le_total 1 t with h | h
  · rw [min_eq_left h]
    exact measureReal_le_one.trans (one_le_mul_of_one_le_of_one_le
      (P.linCost_one B) (le_add_of_nonneg_right he.le))
  rw [min_eq_right h]
  let i := s.nearest ω (√s.N*l)
  let v := s.basis ω i
  have hv : ‖v‖ = 1 := (s.basis ω).norm_eq_one _
  have hreg := hr v v hv hv _ _ (s.basis_eigen ω i) (s.basis_eigen ω i)
  have hm : v ∈ Submodule.span ℝ ({v,v} : Set (Vec s.n)) := Submodule.subset_span (by simp)
  have ht₁ := P.radiusCoeff_pos
  have hlin := linear_ball s.law.direct_torus (smallConst_bounds B).1 hreg hm hv 0
    (mul_nonneg ht₁.le ht')
  simp only [sub_zero] at hlin
  apply ((measureReal_mono (fun _ hx => s.nearest_linear ω P hN hn ht hd hx)
    (measure_ne_top _ _)).trans hlin).trans
  have hu := scale_pos B
  have h₁ : err P.p.b s.N ≤ err (P.linRate B) s.N :=
    err_mono (min_le_left _ _) s.positive.le
  have h₂ : err (flatRate P.p (smallConst B)) s.N ≤ err (P.linRate B) s.N :=
    err_mono (min_le_right _ _) s.positive.le
  have hv' : 0 ≤ lineCost B P.p := by unfold lineCost; positivity
  change lineCost B P.p*(P.radiusCoeff*t+upperScale B*err P.p.b s.N)+
    4*err (flatRate P.p (smallConst B)) s.N ≤ _
  unfold ColumnParameters.linCost
  linarith [mul_le_mul_of_nonneg_left h₁ (mul_nonneg hv' hu.le),
    show 0 ≤ lineCost B P.p*P.radiusCoeff*err (P.linRate B) s.N by positivity,
    show 0 ≤ lineCost B P.p*upperScale B*t by positivity]

theorem linear_far (hr : RegularEigenvectors P.p (s.normalized ω))
    (hN : 0 < N) (hn : √N/√s.N ≤ 2) (hδ : 0 ≤ δ)
    (hd : δ < s.poleDistance ω (√s.N*l)) (a : ℝ) :
    (s.law.cols s.n).real (s.checkFiber ω N P.b l δ a) ≤
      P.linCost B*((s.poleScale ω (√s.N*l))⁻¹+err (P.linRate B) s.N) := by
  rw [s.scale_inv ω _ ((s.distance_pos ω _).mp (hδ.trans_lt hd))]
  exact s.linear_test_bound ω P hr hN hn hd.le le_rfl a
end Sample
end TwoPoint
