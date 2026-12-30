import TwoPoint.LowerWindows

/-! Proposition 1.7. In fact the lower examples work for every positive
width at most one once the dimension exceeds a fixed threshold. -/
noncomputable section
open MeasureTheory Real Set
namespace TwoPoint.Uniform
open Paper
variable {B : ℝ}

theorem spacing_lower (B : ℝ) :
    ∃ R c : ℝ, 1 ≤ R ∧ 0 < c ∧ ∀ s : Sample B, 4*R ≤ s.N → ∀ t : ℝ, 0 < t → t ≤ 1 →
    (∃ x : ℝ, |x| ≤ s.N ∧ c*t ≤ s.μ.real (s.hit x t)) ∧
    (∃ x y : ℝ, |x| ≤ s.N ∧ |y| ≤ s.N ∧ 1 ≤ |x-y| ∧
      c*t^2 ≤ s.μ.real (s.pair x y t t)) ∧
    (∃ x y : ℝ, |x| ≤ s.N ∧ |y| ≤ s.N ∧ |x-y| = t ∧
      c*t ≤ s.μ.real (s.pair x y t t)) := by
  obtain ⟨R,hR,h⟩ := large_windows B
  have hr : 0 < R := by linarith
  let c := 1/(32*R^2)
  refine ⟨R,c,hR,by unfold c; positivity,?_⟩
  intro s hn t ht ht'
  obtain ⟨x,hx,hx'⟩ := refine_hit s _ _ hR (show 0 < t/2 by positivity)
    (by linarith) (by norm_num : (0:ℝ) < 1/2) (h s hn)
  have hsmall : c*t ≤ s.μ.real (s.hit x (t/2)) := by
    apply le_trans _ (hx'.trans (measureReal_mono inter_subset_left (measure_ne_top _ _)))
    unfold c
    field_simp
    linarith
  rw [abs_le] at hx
  refine ⟨⟨x,abs_le.mpr (by constructor <;> linarith),hsmall.trans
    (measureReal_mono (s.hit_mono (by linarith)) (measure_ne_top _ _))⟩,?_,?_⟩
  · obtain ⟨y,hy,hy'⟩ := refine_hit s _ _ hR ht ht' (by norm_num : (0:ℝ) < 1/2) (h s hn)
    rw [inter_comm] at hy'
    obtain ⟨z,hz,hz'⟩ := refine_hit s _ _ hR ht ht' (by positivity) hy'
    rw [inter_comm] at hz'
    rw [abs_le] at hy hz
    refine ⟨y,z,abs_le.mpr (by constructor <;> linarith),
      abs_le.mpr (by constructor <;> linarith),?_,?_⟩
    · exact le_trans (by linarith : 1 ≤ -(y-z)) (neg_le_abs _)
    · apply le_trans _ hz'
      unfold c
      exact le_of_eq (by ring)
  · refine ⟨x-t/2,x+t/2,abs_le.mpr (by constructor <;> linarith),
      abs_le.mpr (by constructor <;> linarith),?_,?_⟩
    · rw [show x-t/2-(x+t/2) = -t by ring,abs_neg,abs_of_pos ht]
    apply hsmall.trans
    apply measureReal_mono _ (measure_ne_top _ _)
    rintro ω ⟨i,hi⟩
    rw [abs_le] at hi
    exact ⟨⟨i,abs_le.mpr (by constructor <;> linarith)⟩,
      ⟨i,abs_le.mpr (by constructor <;> linarith)⟩⟩

theorem shift_div (s : Sample B) (x t : ℝ) :
    {ω | d s ω (x/√s.N) ≤ t} = s.hit x t := by
  rw [← atShift_eq_d,atShift_eq,mul_div_cancel₀ _ (sqrt_pos.mpr s.positive).ne']

theorem pair_div (s : Sample B) (x y t u : ℝ) :
    {ω | d s ω (x/√s.N) ≤ t ∧ d s ω (y/√s.N) ≤ u} = s.pair x y t u := by
  rw [Sample.pair,← shift_div,← shift_div]
  rfl

theorem proposition17 (B : ℝ) :
    ∃ t₀ c : ℝ, 0 < t₀ ∧ 0 < c ∧ ∀ (s : Sample B) (t : ℝ), 1/s.N ≤ t → t ≤ t₀ →
    (∃ a : ℝ, |a| ≤ √s.N ∧ c*t ≤ s.μ.real {ω | d s ω a ≤ t}) ∧
    (∃ a b : ℝ, |a| ≤ √s.N ∧ |b| ≤ √s.N ∧ 1/√s.N ≤ |a-b| ∧
      c*t^2 ≤ s.μ.real {ω | d s ω a ≤ t ∧ d s ω b ≤ t}) ∧
    (∃ a b : ℝ, |a| ≤ √s.N ∧ |b| ≤ √s.N ∧ |a-b| = t/√s.N ∧
      c*t ≤ s.μ.real {ω | d s ω a ≤ t ∧ d s ω b ≤ t}) := by
  obtain ⟨R,c,hR,hc,h⟩ := spacing_lower B
  have hr : 0 < 4*R := by linarith
  refine ⟨1/(4*R),c,by positivity,hc,?_⟩
  intro s t ht hu
  have hn := s.positive
  have hs := sqrt_pos.mpr hn
  have hN := (one_div_le_one_div hn hr).mp (ht.trans hu)
  obtain ⟨⟨x,hx,h₁⟩,⟨y,z,hy,hz,hd,h₂⟩,⟨a,b,ha,hb,he,h₃⟩⟩ :=
    h s hN t (lt_of_lt_of_le (by positivity) ht) (hu.trans ((div_le_iff₀ hr).mpr (by linarith)))
  have H : ∀ w : ℝ, |w| ≤ s.N → |w/√s.N| ≤ √s.N := by
    intro w hw
    rwa [abs_div,abs_of_pos hs,div_le_iff₀ hs,mul_self_sqrt hn.le]
  refine ⟨⟨_,H x hx,by rwa [shift_div]⟩,⟨_,_,H y hy,H z hz,?_,by rwa [pair_div]⟩,
    ⟨_,_,H a ha,H b hb,?_,by rwa [pair_div]⟩⟩
  · rwa [← sub_div,abs_div,abs_of_pos hs,div_le_div_iff_of_pos_right hs]
  · rw [← sub_div,abs_div,abs_of_pos hs,he]
end TwoPoint.Uniform
