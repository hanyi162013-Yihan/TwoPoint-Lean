import TwoPoint.FactorialReduction
import TwoPoint.LeastShift

/-! First moment, rectangle probabilities and the diagonal correction
in (1.2)–(1.4). All windows in this file are in spacing coordinates. -/
noncomputable section
open MeasureTheory Metric Real Set
namespace TwoPoint.Uniform
variable {B : ℝ} (F : FactorialBound B) (s : Sample B)

def FactorialBound.q (F : FactorialBound B) := min F.a F.c

theorem FactorialBound.q_pos : 0 < F.q := lt_min F.radius F.rate

theorem FactorialBound.first_interval (x t : ℝ) (ht : 0 ≤ t) :
    α₁ s (closedBall x t) ≤ 3*F.C*(t+err F.q s.N) := by
  have hr := err_pos F.a s.N
  have hn := s.positive
  have hc : 0 < F.C := by linarith [F.one]
  apply (F.first s _ measurableSet_closedBall _ (by positivity) (thick_volume x t hr.le)).trans
  rw [mul_comm 3 F.C,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hc.le
  linarith [err_mono (show F.q ≤ F.a from min_le_left _ _) hn.le,
    err_mono (show F.q ≤ F.c from min_le_right _ _) hn.le]

theorem FactorialBound.hit (x t : ℝ) (ht : 0 ≤ t) :
    s.μ.real (s.hit x t) ≤ 3*F.C*(t+err F.q s.N) := by
  rw [← occurs_one]
  exact (occurs_le_mass _ _ _).trans (F.first_interval s x t ht)

theorem FactorialBound.rectangle (x y t u : ℝ)
    (ht : 0 ≤ t) (hu : 0 ≤ u) (ht' : t ≤ 1) (hu' : u ≤ 1) :
    α₂ s (closedBall x t ×ˢ closedBall y u) ≤ 13*F.C*(t*u+err F.q s.N) := by
  have hr := err_pos F.a s.N
  have hn := s.positive
  have hc : 0 < F.C := by linarith [F.one]
  have hvol := prod_volume hr.le (by positivity : 0 ≤ 2*(t+err F.a s.N))
    (thick_volume x t hr.le) (thick_volume y u hr.le)
  apply (F.second s _ (measurableSet_closedBall.prod measurableSet_closedBall) _
    (by positivity) hvol).trans
  rw [mul_comm 13 F.C,mul_assoc F.C 13]
  apply mul_le_mul_of_nonneg_left _ hc.le
  have hr' := err_le_one F.radius.le hn.le
  linarith [err_mono (show F.q ≤ F.a from min_le_left _ _) hn.le,
    err_mono (show F.q ≤ F.c from min_le_right _ _) hn.le,
    mul_le_mul_of_nonneg_right ht' hr.le,mul_le_mul_of_nonneg_right hu' hr.le,
    mul_le_mul_of_nonneg_right hr' hr.le,mul_nonneg ht hu]

theorem FactorialBound.distinct (x y t u : ℝ) (ht : 0 ≤ t) (hu : 0 ≤ u) :
    s.μ.real (distinctHit s x y t u) ≤ 13*F.C*(t*u+err F.q s.N) := by
  have hc : 0 < F.C := by linarith [F.one]
  have he := err_pos F.q s.N
  rcases le_total t 1 with ht'|ht'
  · rcases le_total u 1 with hu'|hu'
    · rw [← occurs_two]
      exact (occurs_le_mass _ _ _).trans (F.rectangle s x y t u ht hu ht' hu')
    apply le_trans _ ((F.hit s x t ht).trans (mul_le_mul (by linarith : 3*F.C ≤ 13*F.C)
      (add_le_add (le_mul_of_one_le_right ht hu') le_rfl) (by positivity) (by positivity)))
    exact measureReal_mono (fun _ ⟨i,_,_,hi,_⟩ => ⟨i,hi⟩) (measure_ne_top _ _)
  apply le_trans _ ((F.hit s y u hu).trans (mul_le_mul (by linarith : 3*F.C ≤ 13*F.C)
    (add_le_add (le_mul_of_one_le_left hu ht') le_rfl) (by positivity) (by positivity)))
  exact measureReal_mono (fun _ ⟨_,j,_,_,hj⟩ => ⟨j,hj⟩) (measure_ne_top _ _)

def overlap (x y t u : ℝ) := max 0 (min (x+t) (y+u) - max (x-t) (y-u))

theorem diagonal_cover (x y t u : ℝ) :
    s.pair x y t u ⊆ distinctHit s x y t u ∪
      s.hit (max (x-t) (y-u)) (overlap x y t u) := by
  rintro ω ⟨⟨i,hi⟩,⟨j,hj⟩⟩
  by_cases he : i = j
  · subst j
    obtain ⟨h₁,h₂⟩ := abs_le.mp hi
    obtain ⟨h₃,h₄⟩ := abs_le.mp hj
    have ha : max (x-t) (y-u) ≤ s.eig ω i := max_le (by linarith) (by linarith)
    have hb : s.eig ω i ≤ min (x+t) (y+u) := le_min (by linarith) (by linarith)
    right
    refine ⟨i,?_⟩
    rw [abs_of_nonneg (sub_nonneg.mpr ha)]
    exact le_max_of_le_right (by linarith)
  exact Or.inl ⟨i,j,he,hi,hj⟩

theorem FactorialBound.pair (x y t u : ℝ) (ht : 0 ≤ t) (hu : 0 ≤ u) :
    s.μ.real (s.pair x y t u) ≤ 16*F.C*(t*u+overlap x y t u+err F.q s.N) := by
  have hc : 0 < F.C := by linarith [F.one]
  have ho : 0 ≤ overlap x y t u := le_max_left _ _
  apply (measureReal_mono (diagonal_cover s x y t u) (measure_ne_top _ _)).trans
  apply (measureReal_union_le _ _).trans
  apply (add_le_add (F.distinct s x y t u ht hu) (F.hit s _ _ ho)).trans
  linarith [mul_nonneg hc.le ho, mul_nonneg hc.le (mul_nonneg ht hu)]
end TwoPoint.Uniform
