import TwoPoint.BulkCharges

/-! Proposition 5.3 and transfer prices in the bulk under the sole
additional hypothesis of the local count bound. -/
noncomputable section
open Real MeasureTheory Filter
namespace TwoPoint.BulkCharges
variable {B K M : ℝ} {R : ColumnSetup B K} {W : WindowCounts B M}

def prices (D : BulkCharges R W) (hK : M ≤ K) : Prices B M 0 where
  b := R.P.b
  C := D.C
  c := D.c
  hC := D.one
  hc := D.hc
  rows s := (R.rows s).trans (D.base_error s.positive.le)
  columns := by
    filter_upwards [room_eventually B R.P.p, eventually_ge_atTop (2/W.r)] with n hroom hn
    rintro s rfl N hN
    have hd := bulkRate_pos R.P B W.hc W.hr
    have hn' := s.positive
    have hcut := err_mono (D.hr.trans R.cut) hn'.le
    have hw := W.upper_pos
    have hk := mul_le_mul_of_nonneg_right hK hn'.le
    constructor
    · intro l t hl ht _
      obtain ⟨X,Z,hX,hZ,h⟩ := D.charges s hroom hn hl hl
      refine ⟨X,_,hX,hZ,?_⟩
      intro ω hω hx _ a
      obtain ⟨hg,L,hL,hb,_⟩ := h ω hω
      obtain ⟨ho,hpow⟩ := s.clipped_power hx
      have hl' := zero_lt_one.trans_le hb.one
      have h₁ := zero_lt_one.trans_le (R.P.cost_one B (bulkRate R.P B W.c W.r) 1)
      have hS := zero_lt_one.trans_le (s.scale_one ω (√s.N*l))
      have ht' := (err_pos _ _).trans_le ht
      apply (measureReal_mono (fun _ h => s.check_quadratic R.P.hb hN ho h)
        (measure_ne_top _ _)).trans
      apply (s.conditional_one ω R.P hg.1 a (hl.trans hk) ho (hcut.trans ht)
        (show 0 < √(1+5*W.upper)*√L by positivity) (one_le_pow₀ hb.one (n := 2)) hd
        (s.bulk_width ω hw hb.one ho hb.upper) (s.bulk_tail_one R.P W.hc W.hr W.hr' hb)).trans
      rw [mul_one,hpow,pow_zero,one_pow,mul_one,mul_add]
      apply add_le_add _ (D.box_error hn'.le h₁.le D.h₁)
      apply le_trans _ (mul_le_mul_of_nonneg_left (D.one_charge h₁.le D.h₁ hb.one hL)
        (by positivity))
      exact le_of_eq (by ring)
    · intro l r t u hl hr hne ht _ hu _
      obtain ⟨X,Z,hX,hZ,h⟩ := D.charges s hroom hn hl hr
      refine ⟨X,_,hX,hZ,?_⟩
      intro ω hω hx hy a
      obtain ⟨hg,L,hL,hb,hb'⟩ := h ω hω
      obtain ⟨ho,hpow⟩ := s.clipped_power hx
      obtain ⟨ho',hpow'⟩ := s.clipped_power hy
      have hl' := zero_lt_one.trans_le hb.one
      have h₂ := zero_lt_one.trans_le (R.P.cost_one B (bulkRate R.P B W.c W.r) 2)
      have hS := zero_lt_one.trans_le (s.scale_one ω (√s.N*l))
      have hT := zero_lt_one.trans_le (s.scale_one ω (√s.N*r))
      have ht' := (err_pos _ _).trans_le ht
      have hu' := (err_pos _ _).trans_le hu
      have hU : 1 ≤ L^2/sep (√s.N*l) (√s.N*r) :=
        (one_le_div (sep_pos hne)).mpr ((min_le_left _ _).trans (one_le_pow₀ hb.one))
      apply (measureReal_mono (Set.inter_subset_inter
        (fun _ h => s.check_quadratic R.P.hb hN ho h)
        (fun _ h => s.check_quadratic R.P.hb hN ho' h)) (measure_ne_top _ _)).trans
      apply (s.conditional_two ω R.P hg.1 a (hl.trans hk) (hr.trans hk) ho ho'
        (hcut.trans ht) (hcut.trans hu) (show 0 < √(1+5*W.upper)*√L by positivity) hU hd
        (s.bulk_width ω hw hb.one ho hb.upper) (s.bulk_width ω hw hb'.one ho' hb'.upper)
        (s.bulk_tail_two R.P W.hc W.hr W.hr' hne hb hb')).trans
      rw [mul_rpow hx.le hy.le,hpow,hpow',← mul_rpow hS.le hT.le,pow_zero,one_mul,mul_add]
      apply add_le_add _ (D.box_error hn'.le h₂.le D.h₂)
      have hq := D.two_charge h₂.le D.h₂ hb.one hL (sep_cost hne)
      apply le_trans _ ((mul_le_mul_of_nonneg_left hq
        (show 0 ≤ t*u*(s.poleScale ω (√s.N*l)*s.poleScale ω (√s.N*r))^(7/8:ℝ)
          by positivity)).trans_eq (by ring))
      exact le_of_eq (by ring)
end TwoPoint.BulkCharges
