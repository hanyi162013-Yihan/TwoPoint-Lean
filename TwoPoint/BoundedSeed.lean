import TwoPoint.BoundedTest

/-! The one-location seed in the bounded window, including zero radii.
At scales smaller than the Fourier cutoff we enlarge the interval once. -/
noncomputable section
open Real MeasureTheory Filter
namespace TwoPoint.ColumnSetup
variable {B K L l t : ℝ} (R : ColumnSetup B K) (s m : Sample B)

theorem tiny (hn : m.n+1 = s.n) (hlaw : m.law = s.law) (hm : m.N+1 = s.N)
    (hroom : frequencyRoom B R.P.p m.N) (hl : |√m.N*l| ≤ K*m.N) (ht : t ≤ err R.c m.N)
    (habs : s.N^(4/3:ℝ)*err (R.c/2*(8/15)) s.N ≤ err (R.c/8) s.N) :
    s.μ.real (s.hit (√s.N*l) t) ≤ 24*R.C*err (R.c/8) s.N := by
  have hs := s.positive
  have he := err_pos R.c m.N
  have hc := R.pos
  have h := R.bounded_test₁ s m hn hlaw hm hroom hl le_rfl (err_le_one R.hc.le m.positive.le)
  have hb := tested_bound (by positivity) h
  rw [one_power hs.le he.le] at hb
  have hu := lower_dimension_err R.hc hm m.one
  have hv : err (R.c/2) s.N ≤ err (R.c/8) s.N := err_mono (by linarith [R.hc]) hs.le
  have hw : s.N^(4/3:ℝ)*(err R.c m.N)^(8/15:ℝ) ≤ err (R.c/8) s.N := by
    rw [← err_power] at habs
    exact (mul_le_mul_of_nonneg_left (rpow_le_rpow he.le hu (by norm_num))
      (by positivity)).trans habs
  apply (measureReal_mono (s.hit_mono ht) (measure_ne_top _ _)).trans
  linarith [mul_le_mul_of_nonneg_left hw hc.le,mul_le_mul_of_nonneg_left hv hc.le,
    mul_le_mul_of_nonneg_left hu hc.le]

include R in
theorem seed (hL : 0 < L) (hlt : L < K) : SeedTests B L 1 := by
  have hc := R.hc
  have hC := R.pos
  refine ⟨24*R.C,by linarith [R.hC],R.c/8,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (2:ℝ),eventually_ge_atTop (L/(K-L)+1),
    room_shift B R.P.p,absorb (4/3) (show R.c/8 < R.c/2*(8/15) by linarith)]
    with n hn hM hroom habs
  rintro s rfl x t hx ht ht'
  obtain ⟨m,hn',hlaw,hm⟩ := s.smaller hn
  rw [show s.N-1 = m.N by linarith] at hroom
  let l := x/√s.N
  have he : x = √s.N*l := (mul_div_cancel₀ x (sqrt_pos.mpr s.positive).ne').symm
  rw [he] at hx ⊢
  have hl := shrink_window hL m.one hm (by linarith : L/(K-L) ≤ m.N) hlt hx
  rcases le_total t (err R.c m.N) with h|h
  · exact Or.inl (R.tiny s m hn' hlaw hm hroom hl h habs)
  refine Or.inr ⟨m,hn',hlaw,?_⟩
  rw [pow_one]
  have hv : err (R.c/2) s.N ≤ err (R.c/8) s.N := err_mono (by linarith) s.positive.le
  exact tested_mono (R.bounded_test₁ s m hn' hlaw hm hroom hl h ht')
    (sub_le_sub_left (mul_le_mul (by linarith) (add_le_add le_rfl hv)
      (add_nonneg ht (err_pos _ _).le) (by positivity)) _) le_rfl (by linarith)
end TwoPoint.ColumnSetup
