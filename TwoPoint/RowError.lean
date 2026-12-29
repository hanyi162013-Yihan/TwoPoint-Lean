import TwoPoint.MinorFluctuation
import TwoPoint.DiagonalTail

/-! Equation (4.3) at height v in spacing units. -/
noncomputable section
open Real MeasureTheory
namespace TwoPoint
variable {B C a v : ℝ}

def rowRate (B C a : ℝ) := min (diagRate B (a/4)) (hwRate B (C+1) (a/4/2))

theorem rowRate_pos (B : ℝ) (hC : 0 < C) (ha : 0 < a) : 0 < rowRate B C a :=
  lt_min (diagRate_pos B (by positivity)) (hwRate_pos B (by positivity) (by positivity))

namespace Sample
variable (s : Sample B) (x : ℝ) (j : Fin s.n) (hj : 0 < (keep j).card)

def badRow (C a v : ℝ) : Set s.Ω := {ω | (s.stieltjes ω x v).im ≤ C ∧
    a < ‖s.rowError ω x j hj v‖}

theorem row_error_tail (hC : 0 < C) (ha : 0 < a)
    (hv : 1 ≤ v) (hlo : 4/a ≤ v) (hhi : v ≤ 2*s.N) :
    s.μ.real (s.badRow x j hj C a v) ≤ 6*err (rowRate B C a) v := by
  have hv' : 0 < v := by linarith
  have h₁ : 1/v ≤ 1 := (div_le_iff₀ hv').mpr (by linarith)
  have h₂ : 1/v ≤ a/4 := by
    rw [div_le_iff₀ hv']
    linarith [(div_le_iff₀ ha).mp hlo]
  have hs : s.badRow x j hj C a v ⊆
      {ω | a/4 ≤ |ω (j,j)/√s.N|} ∪
      {ω | (s.minorS ω x j hj v).im ≤ C+1 ∧
        a/4 ≤ ‖s.minorQ ω x j hj v - s.minorS ω x j hj v‖} := by
    rintro ω ⟨him,he⟩
    have hd := s.trace_comparison ω x j hj hv'
    by_cases h : a/4 ≤ |ω (j,j)/√s.N|
    · exact Or.inl h
    refine Or.inr ⟨?_,?_⟩
    · have h' := (neg_le_abs _).trans ((Complex.abs_im_le_norm _).trans hd)
      rw [Complex.sub_im] at h'
      linarith
    · unfold rowError at he
      have hq := norm_sub_le (s.minorQ ω x j hj v - s.stieltjes ω x v)
        (↑(ω (j,j)/√s.N) : ℂ)
      rw [Complex.norm_real,Real.norm_eq_abs] at hq
      have ht := norm_sub_le (s.minorQ ω x j hj v - s.minorS ω x j hj v)
        (s.stieltjes ω x v - s.minorS ω x j hj v)
      rw [sub_sub_sub_cancel_right] at ht
      linarith
  apply (measureReal_mono hs (measure_ne_top _ _)).trans
  apply (measureReal_union_le _ _).trans
  apply (add_le_add (s.diagonal_tail j (by positivity : 0 < a/4) hhi)
    (s.minor_fluctuation x j hj (by positivity : 0 < C+1) (by positivity : 0 < a/4) hv')).trans
  unfold rowRate
  linarith [err_mono (min_le_left (diagRate B (a/4)) (hwRate B (C+1) (a/4/2))) hv'.le,
    err_mono (min_le_right (diagRate B (a/4)) (hwRate B (C+1) (a/4/2))) hv'.le]

end Sample
end TwoPoint
