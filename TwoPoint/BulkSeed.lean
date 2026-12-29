import TwoPoint.BulkTest

/-! Proposition 6.1 in the bulk from Theorem 3.1 and Lemma 4.1. -/
noncomputable section
open MeasureTheory Real Filter
namespace TwoPoint
variable {B K L M : ℝ}

theorem BulkCharges.seed {R : ColumnSetup B K} {W : WindowCounts B M}
    (D : BulkCharges R W) (hK : M ≤ K) (hL : 0 < L) (hlt : L < M) : SeedTests B L 0 := by
  have hc := D.hc
  have hC := D.positive
  obtain ⟨k,hk⟩ := eventually_atTop.mp (D.prices hK).columns
  refine ⟨24*D.C,by linarith [D.one],D.c/8,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (2:ℝ),eventually_ge_atTop (L/(M-L)+1),
    eventually_ge_atTop (k+1),room_shift B R.P.p] with n hn hM hn' hroom
  rintro s rfl x t hx ht ht'
  obtain ⟨m,hnm,hlaw,hm⟩ := s.smaller hn
  rw [show s.N-1 = m.N by linarith] at hroom
  let l := x/√s.N
  have hex : x = √s.N*l := (mul_div_cancel₀ x (sqrt_pos.mpr s.positive).ne').symm
  rw [hex] at hx ⊢
  have hl := shrink_window hL m.one hm (by linarith : L/(M-L) ≤ m.N) hlt hx
  have hp := (hk m.N (by linarith) m rfl s.N s.positive).1
  have htest (r : ℝ) (hr : err D.c m.N ≤ r) (hr' : r ≤ 1) :
      Tested m (s.μ.real (s.hit (√s.N*l) r)-8*D.C*(r+err (D.c/2) s.N)) r (8*D.C) :=
    D.bulk_test s m hnm hlaw hm hroom hr hr' (hp l r hl hr hr')
  have hv : err (D.c/2) s.N ≤ err (D.c/8) s.N := err_mono (by linarith) s.positive.le
  rcases le_total t (err D.c m.N) with h|h
  · have h₀ := err_pos D.c m.N
    have h₁ := tested_bound h₀.le (htest _ le_rfl (err_le_one hc.le m.positive.le))
    have h₂ := lower_dimension_err D.hc hm m.one
    have h₃ : (err D.c m.N)^(8/15:ℝ) ≤ err (D.c/8) s.N := by
      apply (rpow_le_rpow h₀.le h₂ (by norm_num : (0:ℝ) ≤ 8/15)).trans
      rw [err_power]
      exact err_mono (by linarith) s.positive.le
    left
    apply (measureReal_mono (s.hit_mono h) (measure_ne_top _ _)).trans
    linarith [mul_le_mul_of_nonneg_left hv hC.le,mul_le_mul_of_nonneg_left h₂ hC.le,
      mul_le_mul_of_nonneg_left h₃ hC.le]
  refine Or.inr ⟨m,hnm,hlaw,?_⟩
  rw [pow_zero,one_rpow,one_mul]
  exact tested_mono (htest t h ht') (sub_le_sub_left (mul_le_mul
    (by linarith) (add_le_add le_rfl hv) (add_nonneg ht (err_pos _ _).le)
    (by positivity)) _) le_rfl (by linarith)
end TwoPoint
