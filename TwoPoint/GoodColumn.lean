import TwoPoint.MinorWindow

/-! Conditional costs in common constants. The bound for the pair pays
the inverse separation only on the main term, including in the linear test. -/
noncomputable section
open Real MeasureTheory Set
namespace TwoPoint.ColumnSetup
variable {B K N l r t u x c C : ℝ} (R : ColumnSetup B K)
variable (m : Sample B) (ω : m.Ω)

theorem pos : 0 < R.C := zero_lt_one.trans_le R.hC

theorem enlarge (hx : 0 ≤ x) (hC : C ≤ R.C) (hc : R.c ≤ c) :
    C*(x+err c m.N) ≤ R.C*x+R.C*err R.c m.N := by
  rw [← mul_add]
  exact mul_le_mul hC (add_le_add le_rfl (err_mono hc m.positive.le))
    (add_nonneg hx (err_pos _ _).le) R.pos.le

theorem quad₁ (hg : m.goodBounded R.P K ω) (hN : 0 < N) (hl : |√m.N*l| ≤ K*m.N)
    (ho : m.offSpectrum ω (√m.N*l)) (ht : err R.c m.N ≤ t) (a : ℝ) :
    (m.law.cols m.n).real (m.checkFiber ω N R.P.b l t a) ≤
      R.C*(m.N^(5/2:ℝ)*t*(m.poleScale ω (√m.N*l))^(7/8:ℝ))+R.C*err R.c m.N := by
  have ht' := (err_pos _ _).trans_le ht
  have hm := m.positive
  have hs := zero_lt_one.trans_le (m.scale_one ω (√m.N*l))
  apply (measureReal_mono (fun _ h => m.check_quadratic R.P.hb hN ho h)
    (measure_ne_top _ _)).trans
  apply (m.bounded_one R.P ω hg.1 hg.2 (by unfold threshold; positivity) R.hK a hl ho
    ((err_mono R.cut hm.le).trans ht)).trans
  exact R.enlarge m (by positivity) R.hone R.rone

theorem quad₂ (hg : m.goodBounded R.P K ω) (hN : 0 < N)
    (hl : |√m.N*l| ≤ K*m.N) (hr : |√m.N*r| ≤ K*m.N)
    (hne : √m.N*l ≠ √m.N*r) (ho : m.offSpectrum ω (√m.N*l)) (ho' : m.offSpectrum ω (√m.N*r))
    (ht : err R.c m.N ≤ t) (hu : err R.c m.N ≤ u) (a : ℝ) :
    (m.law.cols m.n).real (m.checkFiber ω N R.P.b l t a ∩ m.checkFiber ω N R.P.b r u a) ≤
      R.C*(sep (√m.N*l) (√m.N*r))⁻¹^2*((m.N^5*t*u)*
        (m.poleScale ω (√m.N*l)*m.poleScale ω (√m.N*r))^(7/8:ℝ))+R.C*err R.c m.N := by
  have ht' := (err_pos _ _).trans_le ht
  have hu' := (err_pos _ _).trans_le hu
  have hm := m.positive
  have hs := zero_lt_one.trans_le (m.scale_one ω (√m.N*l))
  have hs' := zero_lt_one.trans_le (m.scale_one ω (√m.N*r))
  apply (measureReal_mono (Set.inter_subset_inter
    (fun _ h => m.check_quadratic R.P.hb hN ho h)
    (fun _ h => m.check_quadratic R.P.hb hN ho' h)) (measure_ne_top _ _)).trans
  apply (m.bounded_two R.P ω hg.1 hg.2 (by unfold threshold; positivity) R.hK a hl hr hne ho ho'
    ((err_mono R.cut hm.le).trans ht) ((err_mono R.cut hm.le).trans hu)).trans
  exact (R.enlarge m (by positivity) R.htwo R.rtwo).trans_eq (by ring)

theorem near (hg : m.goodBounded R.P K ω) (hN : 0 < N) (hn : √N/√m.N ≤ 2)
    (ht : t ≤ 1) (hd : m.poleDistance ω (√m.N*l) ≤ t) (a : ℝ) :
    (m.law.cols m.n).real (m.checkFiber ω N R.P.b l t a) ≤ R.C*t+R.C*err R.c m.N := by
  have hh := m.linear_test_bound ω R.P hg.1.1.1 hN hn le_rfl hd a
  rw [min_eq_right ht] at hh
  exact hh.trans (R.enlarge m ((abs_nonneg _).trans hd) R.hlin R.rlin)

theorem far₁ (hg : m.goodBounded R.P K ω) (hN : 0 < N) (hn : √N/√m.N ≤ 2)
    (ht : 0 ≤ t) (hd : t < m.poleDistance ω (√m.N*l)) (a : ℝ) :
    (m.law.cols m.n).real (m.checkFiber ω N R.P.b l t a) ≤
      R.C*(m.poleScale ω (√m.N*l))⁻¹+R.C*err R.c m.N := by
  have hs := zero_lt_one.trans_le (m.scale_one ω (√m.N*l))
  exact (m.linear_far ω R.P hg.1.1.1 hN hn ht hd a).trans
    (R.enlarge m (by positivity) R.hlin R.rlin)

theorem far₂ (hg : m.goodBounded R.P K ω) (hN : 0 < N) (hn : √N/√m.N ≤ 2)
    (hne : √m.N*l ≠ √m.N*r) (ht : 0 ≤ t) (hu : 0 ≤ u)
    (hd : t < m.poleDistance ω (√m.N*l)) (hd' : u < m.poleDistance ω (√m.N*r)) (a : ℝ) :
    (m.law.cols m.n).real (m.checkFiber ω N R.P.b l t a ∩ m.checkFiber ω N R.P.b r u a) ≤
      R.C*(sep (√m.N*l) (√m.N*r))⁻¹^2*
        (m.poleScale ω (√m.N*l)*m.poleScale ω (√m.N*r))⁻¹+R.C*err R.c m.N := by
  have hs := zero_lt_one.trans_le (m.scale_one ω (√m.N*l))
  have hs' := zero_lt_one.trans_le (m.scale_one ω (√m.N*r))
  apply (m.linear_both ω R.P hg.1.1.1 hN hn hne ht hu hd hd' a).trans
  exact (R.enlarge m (by positivity) R.hpair R.rlin).trans_eq (by ring)
end TwoPoint.ColumnSetup
