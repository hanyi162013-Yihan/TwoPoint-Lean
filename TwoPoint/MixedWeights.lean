import TwoPoint.LinearDifference
/-! Inserting arbitrary polynomial factors by real finite differences.
The exponent loss is fixed before the matrix dimension is chosen. -/
noncomputable section
open Real MeasureTheory Filter Finset
open scoped RealInnerProductSpace
namespace TwoPoint.Uniform.Fresnel
variable {n p : ℕ} {B D c a b h U : ℝ} {z : ℂ} {μ : Measure (Col n)}
  {v w : Vec n} {F : Col n → ℂ}

theorem mixed_weight (B : ℝ) (p : ℕ) (a : ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {n : ℕ} (ν : EntryLaw B) (F H : Col n → ℂ), Unitary F →
      Monomial F p H → ∀ (v : Vec n) (s : ℝ), 0 < s →
        (∀ u : Vec n, ‖u‖ ≤ p → ‖corr (ν.cols n) F (v+u)‖ ≤ a*s^(2^p)) →
        ‖corr (ν.cols n) H v‖ ≤ C*s := by
  induction p with
  | zero =>
    refine ⟨max 1 a,le_max_left _ _,?_⟩
    intro n ν F H _ h v s hs hh
    cases h
    simpa using (hh 0 (by simp)).trans
      (mul_le_mul_of_nonneg_right (le_max_right 1 a) (by positivity))
  | succ p ih =>
    obtain ⟨C,hC,h⟩ := ih
    let D := 2*C+3*moment B (p+2)
    have hD : 1 ≤ D := by unfold D; linarith [moment_pos B (p+2)]
    refine ⟨max D (moment B (p+1)),hD.trans (le_max_left _ _),?_⟩
    intro n ν F H hf hg v s hs hh
    rcases le_total 1 s with ht|ht
    · have hb := hg.moment_bound hf ν
      unfold corr
      apply (norm_integral_le_integral_norm _).trans
      simp only [norm_mul,wave_norm,mul_one]
      exact hb.2.trans ((le_max_right _ _).trans
        (le_mul_of_one_le_right (by linarith [le_max_left D (moment B (p+1))]) ht))
    cases hg with
    | @step _ G w hg hw =>
      have hh' (z : Vec n) (hz : ‖z‖ ≤ 1) : ‖corr (ν.cols n) G (v+z)‖ ≤ C*s^2 := by
        apply h ν F G hf hg _ _ (by positivity)
        intro u hu
        rw [add_assoc,← pow_mul,Nat.mul_comm 2,← pow_succ]
        apply hh
        push_cast
        linarith [norm_add_le z u]
      have hu := hh' (s • w) (by
        rw [norm_smul,Real.norm_of_nonneg hs.le]
        exact (mul_le_of_le_one_right hs.le hw).trans ht)
      have hv := hh' 0 (by simp)
      rw [add_zero] at hv
      apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_left _ _) hs.le)
      apply le_of_mul_le_mul_left _ hs
      unfold D
      linarith [corr_step ν hf hg hw v hs]

end TwoPoint.Uniform.Fresnel
