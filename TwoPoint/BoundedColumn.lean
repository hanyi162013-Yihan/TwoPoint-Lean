import TwoPoint.ConditionalBound

/-! The bounded-window form of Proposition 5.3. All spectral inputs
are discharged by the macroscopic event and the off-spectrum conditions. -/
noncomputable section
open Real MeasureTheory
namespace TwoPoint

variable {A K B l r δ ε : ℝ} (P : ColumnParameters)
theorem macroRateOne_pos (B : ℝ) (hA : 0 < A) (hK : 0 < K) :
    0 < macroRateOne B P.q P.p A K :=
  kernelRate_pos B P.hq (columnRate_pos _ _) (by positivity)

theorem macroRateTwo_pos (B : ℝ) (hA : 0 < A) (hK : 0 < K) :
    0 < macroRateTwo B P.q P.p A K :=
  div_pos (kernelRate_pos B P.hq (columnRate_pos _ _) (by unfold macroLevel; positivity))
    (by positivity)

theorem five_halves {m : ℝ} (hm : 0 < m) : √m*m^2 = m^(5/2:ℝ) := by
  rw [sqrt_eq_rpow,show (5/2:ℝ) = 1/2+↑(2:ℕ) by norm_num,rpow_add hm,rpow_natCast]

namespace Sample
variable (s : Sample B) (ω : s.Ω)

theorem bounded_one (hg : s.ready ω P K) (h : s.Macro A ω)
    (hA : 0 < A) (hK : 0 < K) (a : ℝ) (hl : |√s.N*l| ≤ K*s.N)
    (ho : s.offSpectrum ω (√s.N*l)) (hδ : err (P.p.b/2) s.N ≤ δ) :
    (s.law.cols s.n).real (s.quadraticEvent ω l P.b δ a) ≤
      P.cost B (macroRateOne B P.q P.p A K) 1*
        (s.N^(5/2:ℝ)*δ*(s.poleScale ω (√s.N*l))^(7/8:ℝ)
        +err (P.rate B (macroRateOne B P.q P.p A K)) s.N) := by
  have hu := one_le_pow₀ s.one (n := 2)
  have hb := s.conditional_one ω P hg a hl ho hδ (sqrt_pos.mpr s.positive) hu
    (macroRateOne_pos P B hA hK) (s.bounded_width ω _ ho)
    (s.macro_tail_one h hA hK hl ho P.hq P.hq' P.p)
  rw [← five_halves s.positive]
  exact hb.trans_eq (by ring)

theorem bounded_two (hg : s.ready ω P K) (h : s.Macro A ω)
    (hA : 0 < A) (hK : 0 < K) (a : ℝ) (hl : |√s.N*l| ≤ K*s.N) (hr : |√s.N*r| ≤ K*s.N)
    (hne : √s.N*l ≠ √s.N*r) (ho : s.offSpectrum ω (√s.N*l)) (ho' : s.offSpectrum ω (√s.N*r))
    (hδ : err (P.p.b/2) s.N ≤ δ) (hε : err (P.p.b/2) s.N ≤ ε) :
    (s.law.cols s.n).real (s.quadraticEvent ω l P.b δ a ∩ s.quadraticEvent ω r P.b ε a) ≤
      P.cost B (macroRateTwo B P.q P.p A K) 2*
        ((sep (√s.N*l) (√s.N*r))⁻¹^2*(s.N^5*δ*ε)*
          (s.poleScale ω (√s.N*l)*s.poleScale ω (√s.N*r))^(7/8:ℝ)
        +err (P.rate B (macroRateTwo B P.q P.p A K)) s.N) := by
  have hu : 1 ≤ s.N^2/sep (√s.N*l) (√s.N*r) :=
    (one_le_div (sep_pos hne)).mpr ((min_le_left _ _).trans (one_le_pow₀ s.one))
  have hb := s.conditional_two ω P hg a hl hr ho ho' hδ hε (sqrt_pos.mpr s.positive) hu
    (macroRateTwo_pos P B hA hK) (s.bounded_width ω _ ho) (s.bounded_width ω _ ho')
    (s.macro_tail_two h hA hK hl hr ho ho' hne P.hq P.hq' P.p)
  rw [sq_sqrt s.positive.le,div_eq_mul_inv] at hb
  exact hb.trans_eq (by ring)
end Sample
end TwoPoint
