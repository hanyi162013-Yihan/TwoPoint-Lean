import TwoPoint.LinearPair

/-! Both distances above the target radii. A missing direction costs
one inverse separation. A joint test needs no such loss. -/
noncomputable section
open Real MeasureTheory Set
namespace TwoPoint.Sample
variable {B N l r δ ε : ℝ} (s : Sample B) (ω : s.Ω) (P : ColumnParameters)

theorem linear_both (hr : RegularEigenvectors P.p (s.normalized ω))
    (hN : 0 < N) (hn : √N/√s.N ≤ 2) (hne : √s.N*l ≠ √s.N*r)
    (hδ : 0 ≤ δ) (hε : 0 ≤ ε)
    (hl : δ < s.poleDistance ω (√s.N*l)) (hh : ε < s.poleDistance ω (√s.N*r)) (a : ℝ) :
    (s.law.cols s.n).real (s.checkFiber ω N P.b l δ a ∩ s.checkFiber ω N P.b r ε a) ≤
      P.pairCost B*((sep (√s.N*l) (√s.N*r))⁻¹^2*
        (s.poleScale ω (√s.N*l)*s.poleScale ω (√s.N*r))⁻¹+err (P.linRate B) s.N) := by
  let x := √s.N*l
  let y := √s.N*r
  let g := sep x y
  let X := min 1 (s.poleDistance ω x)
  let Y := min 1 (s.poleDistance ω y)
  have hg : 0 < g := sep_pos hne
  have hg' : g ≤ 1 := min_le_left _ _
  have hx : 0 < s.poleDistance ω x := hδ.trans_lt hl
  have hy : 0 < s.poleDistance ω y := hε.trans_lt hh
  have hX : 0 ≤ X := le_min zero_le_one hx.le
  have hY : 0 ≤ Y := le_min zero_le_one hy.le
  have he := err_pos (P.linRate B) s.N
  have ho := (s.distance_pos ω x).mp hx
  have ho' := (s.distance_pos ω y).mp hy
  rw [mul_inv,s.scale_inv ω x ho,s.scale_inv ω y ho']
  by_cases h₁ : X < g/3 ∧ P.radiusCoeff*X ≤ 1
  · by_cases h₂ : Y < g/3 ∧ P.radiusCoeff*Y ≤ 1
    · have hu : s.poleDistance ω x < g/3 :=
        (min_lt_iff.mp h₁.1).resolve_left (by linarith)
      have hv : s.poleDistance ω y < g/3 :=
        (min_lt_iff.mp h₂.1).resolve_left (by linarith)
      have hXu : X = s.poleDistance ω x := min_eq_right (by linarith)
      have hYv : Y = s.poleDistance ω y := min_eq_right (by linarith)
      rw [hXu] at h₁
      rw [hYv] at h₂
      apply (s.linear_joint ω P hr hN hn (x := x) (y := y) rfl rfl hne hl hh hu hv
        h₁.2 h₂.2 a).trans
      change _ ≤ P.pairCost B*(g⁻¹^2*(X*Y)+_)
      rw [hXu,hYv]
      exact mul_le_mul (le_max_left _ _)
        (add_le_add (le_mul_of_one_le_left (mul_nonneg hx.le hy.le)
          (one_le_pow₀ (sep_cost hne))) le_rfl) (by positivity)
        (zero_le_one.trans (P.pairCost_one _))
    · have ht := s.linear_far ω P hr hN hn hδ hl a
      rw [s.scale_inv ω x ho] at ht
      apply ((measureReal_mono inter_subset_left (measure_ne_top _ _)).trans ht).trans
      simpa only [mul_comm Y X] using P.outside_linear hg hg' hY hX he.le h₂
  · have ht := s.linear_far ω P hr hN hn hε hh a
    rw [s.scale_inv ω y ho'] at ht
    exact ((measureReal_mono inter_subset_right (measure_ne_top _ _)).trans ht).trans
      (P.outside_linear hg hg' hX hY he.le h₁)
end TwoPoint.Sample
