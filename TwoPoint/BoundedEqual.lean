import TwoPoint.BoundedPairTest
import TwoPoint.Original

/-! The equal-radius startup and the shorter implication for (1.7).
Neither a local law nor the six-step bootstrap enters this proof. -/
noncomputable section
open Real MeasureTheory Filter
namespace TwoPoint
variable {B K L M : ℝ}

theorem ColumnSetup.equal (R : ColumnSetup B K) (hL : 0 < L) (hlt : L < M)
    (hmK : M ≤ K) : EqualTests B L M := by
  have hc := R.hc
  have hC := R.pos
  refine ⟨24*R.C,by linarith [R.hC],R.c/8,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (2:ℝ),eventually_ge_atTop (L/(M-L)+1),
    room_shift B R.P.p,absorb (4/3) (show R.c/8 < R.c/2*(8/15) by linarith)]
    with n hn hM hroom habs
  rintro s rfl x y t hx hy hne ht ht'
  obtain ⟨m,hn',hlaw,hm⟩ := s.smaller hn
  rw [show s.N-1 = m.N by linarith] at hroom
  let l := x/√s.N
  let r := y/√s.N
  have hex : x = √s.N*l := (mul_div_cancel₀ x (sqrt_pos.mpr s.positive).ne').symm
  have hey : y = √s.N*r := (mul_div_cancel₀ y (sqrt_pos.mpr s.positive).ne').symm
  rw [hex] at hx hne ⊢
  rw [hey] at hy hne ⊢
  have hl := shrink_window hL m.one hm (by linarith : L/(M-L) ≤ m.N) hlt hx
  have hr := shrink_window hL m.one hm (by linarith : L/(M-L) ≤ m.N) hlt hy
  have hk := mul_le_mul_of_nonneg_right hmK m.positive.le
  rcases le_total t (err R.c m.N) with h|h
  · exact Or.inl ((measureReal_mono Set.inter_subset_left (measure_ne_top _ _)).trans
      (R.tiny s m hn' hlaw hm hroom (hl.trans hk) h habs))
  refine Or.inr ⟨m,_,_,hn',hlaw,hl,hr,?_⟩
  have hv : err (R.c/2) s.N ≤ err (R.c/8) s.N := err_mono (by linarith) s.positive.le
  have ha : 8*R.C ≤ 24*R.C := by linarith
  apply tested_mono (R.bounded_test₂ s m hn' hlaw hm hroom
    (hl.trans hk) (hr.trans hk) hne h ht') _ le_rfl (mul_le_mul_of_nonneg_right ha (sq_nonneg _))
  exact sub_le_sub_left (mul_le_mul ha (add_le_add le_rfl hv)
    (add_nonneg (mul_nonneg ht (add_nonneg measureReal_nonneg measureReal_nonneg))
      (err_pos _ _).le) (by positivity)) _

theorem Theorem31.mono (h : Theorem31 B K) (hl : L ≤ K) : Theorem31 B L := by
  obtain ⟨p,C,hC,c,hc,h⟩ := h
  refine ⟨p,C,hC,c,hc,?_⟩
  rintro s _ _ ⟨w,hw,rfl,rfl⟩
  refine le_trans ?_ (h s _ _ ⟨w,hw,rfl,rfl⟩)
  apply measureReal_mono _ (measure_ne_top _ _)
  intro ω hω hk
  apply hω
  rintro u v ⟨hu,a,b,ha,he⟩ ⟨hv,d,f,hd,hf⟩
  exact hk u v ⟨hu,a,b,ha.trans hl,he⟩ ⟨hv,d,f,hd.trans hl,hf⟩

theorem full_from_structure (D : Lemma21 B) (H : Theorem31 B (2*threshold B+2)) :
    FullGap B ∧ Simplicity B := by
  have hk : 0 < 2*threshold B := by unfold threshold; positivity
  obtain ⟨R⟩ := column_setup (by linarith) D H
  exact full_from_columns (H.mono (by linarith)) (R.seed hk (by linarith))
    (R.seed (by linarith) (by linarith)) (R.equal hk (by linarith) (by linarith))

theorem Paper.full_from_structure (D : Lemma21 B) (H : Theorem31 B (2*threshold B+2)) :
    Paper.fullGaps B ∧ Simplicity B := by
  obtain ⟨h,s⟩ := TwoPoint.full_from_structure D H
  exact ⟨Paper.fullGaps_of h,s⟩
end TwoPoint
