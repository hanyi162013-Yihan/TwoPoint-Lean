import TwoPoint.GoodColumn

/-! Proposition 6.1 before balancing. Poles are charged to the
additive linear term. The remaining contribution obeys both tests. -/
noncomputable section
open MeasureTheory Real Set
namespace TwoPoint.ColumnSetup
variable {B K l r t u v X Y Z : ℝ} (R : ColumnSetup B K) (s m : Sample B)

theorem total_cost (hm : m.N+1 = s.N) (hroom : frequencyRoom B R.P.p m.N) (hv : 0 ≤ v) :
    s.μ.real {ω | ¬ Delocalized (s.normalized ω) R.P.b} +
      4/3*(m.μ.real {ω | ¬ m.goodBounded R.P K ω} + (R.C*v+R.C*err R.c m.N)) ≤
      8*R.C*(v+err (R.c/2) s.N) := by
  have hn := s.positive
  have he := lower_dimension_err R.hc hm m.one
  have he' : err R.c s.N ≤ err (R.c/2) s.N := err_mono (by linarith [R.hc]) hn.le
  have hc := R.pos
  have hr := (R.rows s).trans (mul_le_mul_of_nonneg_left he' hc.le)
  have hf := (R.minor m hroom).trans (mul_le_mul_of_nonneg_left he hc.le)
  linarith [mul_le_mul_of_nonneg_left he hc.le,mul_nonneg hc.le hv,
    mul_pos hc (err_pos (R.c/2) s.N)]

theorem bounded_test₁ (hn : m.n+1 = s.n) (hlaw : m.law = s.law)
    (hm : m.N+1 = s.N) (hroom : frequencyRoom B R.P.p m.N)
    (hl : |√m.N*l| ≤ K*m.N) (ht : err R.c m.N ≤ t) (ht' : t ≤ 1) :
    Tested m (s.μ.real (s.hit (√s.N*l) t) - 8*R.C*(t+err (R.c/2) s.N))
      (s.N^(5/2:ℝ)*t) (8*R.C) := by
  have hs := s.positive
  have hm' := m.positive
  have hc := R.pos
  have he := err_pos R.c m.N
  have h₀ := he.trans_le ht
  have hr := comparable_roots m.one hm
  let W := fun ω => m.poleScale ω (√m.N*l)
  let H := R.C*t+R.C*err R.c m.N
  have hw (ω : m.Ω) : 0 < W ω := zero_lt_one.trans_le (m.scale_one _ _)
  have hH : 0 ≤ H := by unfold H; positivity
  have hA : 4/3*(∫ _ : m.Ω, R.C ∂m.μ) ≤ 8*R.C := by
    simp only [integral_const,probReal_univ,one_smul]; linarith
  have h := tested_fiber m (m.columnCheck_measurable s.N R.P.b l t)
    {ω | ¬ m.goodBounded R.P K ω} (integrable_const H) (fun _ => hH)
    (integrable_const R.C) (fun _ => hc.le) hw (x := m.N^(5/2:ℝ)*t) (by positivity)
    hA (s.single_deletion m hn hlaw R.P.b l t) (by
      intro ω hω a
      have hg : m.goodBounded R.P K ω := not_not.mp hω
      have hw' := hw ω
      rcases le_or_gt (m.poleDistance ω (√m.N*l)) t with hd|hd
      · have hp := R.near m ω hg hs hr ht' hd a
        exact ⟨hp.trans (le_add_of_nonneg_left (by positivity)),
          hp.trans (le_add_of_nonneg_left (by positivity))⟩
      have ho := (m.distance_pos ω _).mp (h₀.trans hd)
      have hu : R.C*err R.c m.N ≤ H := le_add_of_nonneg_left (by positivity)
      exact ⟨(R.quad₁ m ω hg hs hl ho ht a).trans (add_le_add le_rfl hu),
        (R.far₁ m ω hg hs hr h₀.le hd a).trans (add_le_add le_rfl hu)⟩)
  simp only [integral_const,probReal_univ,one_smul] at h
  exact tested_mono h (sub_le_sub_left (R.total_cost s m hm hroom h₀.le) _)
    (mul_le_mul_of_nonneg_right (rpow_le_rpow hm'.le (by linarith) (by norm_num)) h₀.le) le_rfl
end TwoPoint.ColumnSetup
