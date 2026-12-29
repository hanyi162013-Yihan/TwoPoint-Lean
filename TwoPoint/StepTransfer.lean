import TwoPoint.MinorStep

/-! From conditional costs to averaged inputs for both transfer
arguments. This includes the marginal cases in the two-point family. -/
noncomputable section
open MeasureTheory Real Filter
namespace TwoPoint
variable {B L M H A b x y d p P : ℝ} {j : ℕ}
namespace MinorStep
variable {R : Prices B M j} {s : Sample B} (V : MinorStep R s L H A b)

include V in
theorem single_at (h : single B L j s p d P) : AverageAt (single B M j) s p d P A b := by
  obtain ⟨x,hx,hd,hd',rfl,rfl⟩ := h
  let l := x/√s.N
  have hex : x = √s.N*l := (mul_div_cancel₀ x (sqrt_pos.mpr s.positive).ne').symm
  rw [hex] at hx ⊢
  rcases le_total d (err R.c V.m.N) with h|h
  · exact Or.inl (V.tiny _ _ hx h)
  have hl := V.widen l hx
  have hP : V.m.N^j ≤ 2*s.N^j :=
    (pow_le_pow_left₀ V.m.positive.le (by linarith [V.hm] : V.m.N ≤ s.N) _).trans
      (le_mul_of_one_le_left (by have := s.positive; positivity) (by norm_num))
  have hE : ClippedAt V.m (fun _ => 1) s.N H b := by
    refine ⟨measurable_const,fun _ => le_rfl,?_⟩
    have he : err 1 s.N < 1 := exp_lt_one_iff.mpr (by linarith [s.positive])
    rw [show {ω : V.m.Ω | (1:ℝ) ≤ err 1 s.N} = ∅ by ext; simp [he.not_ge],measureReal_empty]
    exact mul_nonneg (zero_le_one.trans V.hH) (err_pos _ _).le
  exact average_price s V.m V.hn V.hlaw V.hm (V.m.columnCheck_measurable _ _ _ _)
    hd (pow_nonneg V.m.positive.le _) hP (V.clip _ hl) hE
    (single_rectangles hl hP (V.m.distance_tracks _)) (V.one _ _ hl h hd')
    R.hc V.hb R.hC V.hH V.hA V.hZ
    ((s.single_deletion V.m V.hn V.hlaw R.b l d).trans (add_le_add (R.rows s) le_rfl))

include V in
theorem double_at (h : double B L j s p d P) : AverageAt (double B M j) s p d P A b := by
  rcases h with h|⟨x,y,t,u,hx,hy,hxy,ht,ht',hu,hu',rfl,rfl,rfl⟩
  · exact (V.single_at h).double
  let l := x/√s.N
  let r := y/√s.N
  have hex : x = √s.N*l := (mul_div_cancel₀ x (sqrt_pos.mpr s.positive).ne').symm
  have hey : y = √s.N*r := (mul_div_cancel₀ y (sqrt_pos.mpr s.positive).ne').symm
  rw [hex] at hx hxy ⊢
  rw [hey] at hy hxy ⊢
  rcases le_total t (err R.c V.m.N) with h|h
  · exact Or.inl ((measureReal_mono Set.inter_subset_left (measure_ne_top _ _)).trans
      (V.tiny _ _ hx h))
  rcases le_total u (err R.c V.m.N) with h'|h'
  · exact Or.inl ((measureReal_mono Set.inter_subset_right (measure_ne_top _ _)).trans
      (V.tiny _ _ hy h'))
  have hl := V.widen l hx
  have hr := V.widen r hy
  obtain ⟨hne,hsep⟩ := shrink_sep V.m.one V.hm hxy
  have hp := pow_le_pow_left₀ V.m.positive.le (by linarith [V.hm] : V.m.N ≤ s.N) j
  have hP : V.m.N^j*(sep (√V.m.N*l) (√V.m.N*r))⁻¹ ≤
      2*(s.N^j*(sep (√s.N*l) (√s.N*r))⁻¹) := by
    rw [mul_left_comm 2]
    exact mul_le_mul hp hsep (inv_nonneg.mpr (sep_pos hne).le) (pow_nonneg s.positive.le _)
  exact average_price s V.m V.hn V.hlaw V.hm (V.m.commonCheck_measurable _ _ _ _ _ _)
    (mul_nonneg ht hu) (mul_nonneg (pow_nonneg V.m.positive.le _) (inv_nonneg.mpr
      (sep_pos hne).le)) hP (V.clip _ hl) (V.clip _ hr)
    (double_rectangles hl hr hne hP (V.m.distance_tracks _) (V.m.distance_tracks _))
    (V.two _ _ _ _ hl hr hne h ht' h' hu') R.hc V.hb R.hC V.hH V.hA V.hZ
    ((s.pair_deletion V.m V.hn V.hlaw R.b l r t u).trans (add_le_add (R.rows s) le_rfl))
end MinorStep

theorem Prices.averaged (R : Prices B M j) (hL : 0 < L) (hl : L < M) (h : StartOne B M) :
    Averaged (single B M j) (single B L j) ∧ Averaged (double B M j) (double B L j) := by
  obtain ⟨A,hA,b,hb,H,hstep⟩ := R.steps hL hl h
  constructor
  · refine ⟨A,hA,b,hb,?_⟩
    filter_upwards [hstep] with n hn
    rintro s rfl p d P hp
    obtain ⟨V⟩ := hn s rfl
    exact V.single_at hp
  · refine ⟨A,hA,b,hb,?_⟩
    filter_upwards [hstep] with n hn
    rintro s rfl p d P hp
    obtain ⟨V⟩ := hn s rfl
    exact V.double_at hp
end TwoPoint
