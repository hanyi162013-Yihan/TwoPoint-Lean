import TwoPoint.BoundedSeed

/-! Conditional two-point tests at equal radii. The near contribution
has exactly the two one-point minor probabilities of §6. -/
noncomputable section
open MeasureTheory Real Set
namespace TwoPoint.ColumnSetup
variable {B K l r t : ℝ} (R : ColumnSetup B K) (s m : Sample B)

theorem bounded_test₂ (hn : m.n+1 = s.n) (hlaw : m.law = s.law)
    (hm : m.N+1 = s.N) (hroom : frequencyRoom B R.P.p m.N)
    (hl : |√m.N*l| ≤ K*m.N) (hr : |√m.N*r| ≤ K*m.N)
    (hne : √s.N*l ≠ √s.N*r) (ht : err R.c m.N ≤ t) (ht' : t ≤ 1) :
    Tested m (s.μ.real (s.pair (√s.N*l) (√s.N*r) t t) -
      8*R.C*(t*(m.μ.real (m.hit (√m.N*l) t)+m.μ.real (m.hit (√m.N*r) t))+err (R.c/2) s.N))
      (s.N^5*t^2) (8*R.C*(sep (√s.N*l) (√s.N*r))⁻¹^2) := by
  have hs := s.positive
  have hm' := m.positive
  have hc := R.pos
  have he := err_pos R.c m.N
  have h₀ := he.trans_le ht
  have hratio := comparable_roots m.one hm
  obtain ⟨hne',hsep⟩ := shrink_sep m.one hm hne
  let x := √m.N*l
  let y := √m.N*r
  let W := fun ω => m.poleScale ω x*m.poleScale ω y
  let U := R.C*(sep x y)⁻¹^2
  let X := m.hit x t
  let Y := m.hit y t
  let I := X.indicator (1 : m.Ω → ℝ)
  let J := Y.indicator (1 : m.Ω → ℝ)
  let G := fun ω => R.C*(t*(I ω+J ω))+R.C*err R.c m.N
  have hI : Integrable I m.μ := (integrable_const _).indicator (m.hit_measurable _ _)
  have hJ : Integrable J m.μ := (integrable_const _).indicator (m.hit_measurable _ _)
  have hG : Integrable G m.μ :=
    (((hI.add hJ).const_mul t).const_mul R.C).add (integrable_const _)
  have htotal : (∫ ω, G ω ∂m.μ) = R.C*(t*(m.μ.real X+m.μ.real Y))+R.C*err R.c m.N := by
    unfold G
    have hIJ : Integrable (fun ω => R.C*(t*(I ω+J ω))) m.μ := ((hI.add hJ).const_mul t).const_mul R.C
    rw [integral_add hIJ (integrable_const (R.C*err R.c m.N)),
      integral_const_mul,integral_const_mul,integral_add hI hJ]
    unfold I J X Y
    rw [integral_indicator_one (m.hit_measurable x t),integral_indicator_one (m.hit_measurable y t),
      integral_const,probReal_univ,one_smul]
  have hi (ω) : 0 ≤ I ω := indicator_nonneg (fun _ _ => zero_le_one) _
  have hj (ω) : 0 ≤ J ω := indicator_nonneg (fun _ _ => zero_le_one) _
  have hu (ω) : R.C*err R.c m.N ≤ G ω :=
    le_add_of_nonneg_left (mul_nonneg hc.le (mul_nonneg h₀.le (add_nonneg (hi ω) (hj ω))))
  have hn₁ (ω) (hω : ω ∈ X ∨ ω ∈ Y) : R.C*t+R.C*err R.c m.N ≤ G ω := by
    have hxy : 1 ≤ I ω+J ω := by
      rcases hω with h|h
      · have h' : I ω = 1 := indicator_of_mem h _
        linarith [hj ω]
      · have h' : J ω = 1 := indicator_of_mem h _
        linarith [hi ω]
    exact add_le_add (mul_le_mul_of_nonneg_left (le_mul_of_one_le_right h₀.le hxy) hc.le) le_rfl
  have hw (ω) : 0 < W ω := mul_pos (zero_lt_one.trans_le (m.scale_one _ _))
    (zero_lt_one.trans_le (m.scale_one _ _))
  have hU : 0 ≤ U := by unfold U; positivity
  have hA : 4/3*(∫ _ : m.Ω, U ∂m.μ) ≤ 8*R.C*(sep (√s.N*l) (√s.N*r))⁻¹^2 := by
    rw [integral_const,probReal_univ,one_smul]
    have hle := pow_le_pow_left₀ (inv_nonneg.mpr (sep_pos hne').le) hsep 2
    unfold U x y
    linarith [mul_le_mul_of_nonneg_left hle hc.le,
      show 0 ≤ R.C*(sep (√s.N*l) (√s.N*r))⁻¹^2 by positivity]
  let S := m.commonCheck s.N R.P.b l r t t
  have h := tested_fiber m (show MeasurableSet S from m.commonCheck_measurable _ _ _ _ _ _)
    {ω | ¬ m.goodBounded R.P K ω} hG (fun ω => (mul_pos hc he).le.trans (hu ω))
    (integrable_const U) (fun _ => hU) hw (x := m.N^5*t*t) (by positivity)
    hA (s.pair_deletion m hn hlaw R.P.b l r t t) (by
      intro ω hω a
      have hg : m.goodBounded R.P K ω := not_not.mp hω
      have hw' := hw ω
      have small (h : (m.law.cols m.n).real (m.columnSection S ω a) ≤ G ω) :
          (m.law.cols m.n).real (m.columnSection S ω a) ≤ U*(m.N^5*t*t*W ω^(7/8:ℝ))+G ω ∧
          (m.law.cols m.n).real (m.columnSection S ω a) ≤ U*(W ω)⁻¹+G ω :=
        ⟨h.trans (le_add_of_nonneg_left (by positivity)),
          h.trans (le_add_of_nonneg_left (by positivity))⟩
      rcases le_or_gt (m.poleDistance ω x) t with hd|hd
      · apply small
        exact (measureReal_mono (fun _ h => h.1) (measure_ne_top _ _)).trans
          ((R.near m ω hg hs hratio ht' hd a).trans (hn₁ ω (Or.inl ((m.distance_hit ω x t).mp hd))))
      rcases le_or_gt (m.poleDistance ω y) t with hd'|hd'
      · apply small
        exact (measureReal_mono (fun _ h => h.2) (measure_ne_top _ _)).trans
          ((R.near m ω hg hs hratio ht' hd' a).trans (hn₁ ω (Or.inr ((m.distance_hit ω y t).mp hd'))))
      have ho := (m.distance_pos ω x).mp (h₀.trans hd)
      have ho' := (m.distance_pos ω y).mp (h₀.trans hd')
      exact ⟨(R.quad₂ m ω hg hs hl hr hne' ho ho' ht ht a).trans (add_le_add le_rfl (hu ω)),
        (R.far₂ m ω hg hs hratio hne' h₀.le h₀.le hd hd' a).trans (add_le_add le_rfl (hu ω))⟩)
  rw [htotal,mul_assoc (m.N^5),← sq] at h
  exact tested_mono h (sub_le_sub_left (R.total_cost s m hm hroom
    (mul_nonneg h₀.le (add_nonneg measureReal_nonneg measureReal_nonneg))) _)
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hm'.le (by linarith) _) (sq_nonneg _)) le_rfl
end TwoPoint.ColumnSetup
