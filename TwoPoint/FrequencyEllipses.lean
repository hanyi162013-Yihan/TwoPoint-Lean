import TwoPoint.PoleSelection
import TwoPoint.SchurFourier

/-! §4.2 with the reciprocal coefficients of the two resolvents. The
exceptional volume has a single factor P_H, canceled by the height
in the integration step. -/
noncomputable section
open MeasureTheory Real Finset
namespace TwoPoint.Uniform
open Plane
variable {B : ℝ} (m : Sample B) (W : m.Ω) (N x y : ℝ)

def coeff (z : ℝ) (i : Fin m.n) := (z-√N*m.ev W i)⁻¹

def scale (i : Fin m.n) := max 1
  (√((coeff m W N x i)^2+(coeff m W N y i)^2))

theorem scale_one (i : Fin m.n) : 1 ≤ scale m W N x y i := le_max_left _ _

structure Selection where
  H : Finset (Fin m.n)
  L : ℝ
  top : TopPoles (scale m W N x y) H
  one : 1 ≤ L
  other : ∀ i ∉ H, scale m W N x y i ≤ L
  pair : ∀ i j, i ≠ j → |scale m W N x y i*scale m W N x y j| ≤
    (∏ k ∈ H, scale m W N x y k)/L^20

theorem selection_exists : Nonempty (Selection m W N x y) := by
  obtain ⟨H,hH⟩ := choose_poles (scale_one m W N x y)
  obtain ⟨L,hL,ho,hp⟩ := pole_budget (scale_one m W N x y) hH
  exact ⟨⟨H,L,hH,hL,ho,hp⟩⟩

def short (z : ℝ) (i : Fin m.n) :=
  coeff m W N z i/(scale m W N x y i)^2

variable {m W N x y}
namespace Selection
variable (S : Selection m W N x y)

def P := ∏ k ∈ S.H, scale m W N x y k

theorem P_one : 1 ≤ S.P := by
  have h := product_lower (a := scale m W N x y) zero_le_one S.H
    (fun i _ => scale_one _ _ _ _ _ i)
  simpa [P] using h

def budget (U : ℝ) := U*S.L*kStar m N x y W

def exceptionalSet (A d U : ℝ) :=
  exceptional univ (short m W N x y x) (short m W N x y y) (scale m W N x y)
    276 (A*(S.budget U)^8) (d/(S.budget U)^4)

def areaConstant (A d : ℝ) := tree 276 * A^2/d

theorem area_pos {A d : ℝ} (ha : 0 < A) (hd : 0 < d) : 0 < areaConstant A d :=
  div_pos (mul_pos (tree_pos _) (by positivity)) hd

theorem area {A d U : ℝ} (hd : 0 < d) (hu : 0 < U) :
    volume (S.exceptionalSet A d U) ≤ ENNReal.ofReal
      (areaConstant A d * S.P * kStar m N x y W ^ (20:ℕ) * U^20) := by
  have hL : 0 < S.L := zero_lt_one.trans_le S.one
  have hP : 0 < S.P := zero_lt_one.trans_le S.P_one
  have hk : 0 < kStar m N x y W := lt_of_lt_of_le (by norm_num) (kStar_bounds m N x y W).1
  have hb : 0 < S.budget U := by unfold budget; positivity
  apply (Plane.lemma41 _ _ _ _ _ _ (div_pos hd (pow_pos hb _))
    (show 0 < S.P/S.L^20 by positivity) (fun i _ j _ => S.pair i j)).trans
  apply ENNReal.ofReal_le_ofReal
  unfold areaConstant budget
  exact le_of_eq (by field_simp)
end Selection
end TwoPoint.Uniform
