import TwoPoint.DeletionVolume
/-! Lemma 4.1 in dimension one. Every admissible deletion leaves
an interval inside the same deterministic interval. -/
noncomputable section
open MeasureTheory Real Finset
namespace TwoPoint.Uniform.Line
variable {ι : Type*} [DecidableEq ι] (I : Finset ι) (f a : ι → ℝ)

def exceptional (m : ℕ) (V l : ℝ) : Set ℝ :=
  {t | ∃ J : Finset ι, J ⊆ I ∧ (I \ J).card ≤ m ∧
    l ≤ (∑ i ∈ J, (a i*f i)^2) ∧ (∑ i ∈ J, (f i*t)^2) ≤ V^2}

theorem lemma41 (m : ℕ) {V l P : ℝ} (hv : 0 ≤ V) (hl : 0 < l) (hp : 0 < P)
    (h : ∀ i ∈ I, |a i| ≤ P) :
    volume (exceptional I f a m V l) ≤ ENNReal.ofReal (2*(V*P/√l)) := by
  have he : volume (Set.Icc (-(V*P/√l)) (V*P/√l)) = ENNReal.ofReal (2*(V*P/√l)) := by
    rw [Real.volume_Icc,sub_neg_eq_add,two_mul]
  rw [← he]
  apply measure_mono
  rintro t ⟨J,hJ,_,hs,ht⟩
  apply abs_le.mp
  rw [le_div_iff₀ (sqrt_pos.mpr hl)]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,sq_abs,sq_sqrt hl.le,mul_pow]
  apply (mul_le_mul_of_nonneg_left hs (sq_nonneg _)).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right ht (sq_nonneg P))
  rw [mul_sum,sum_mul]
  apply sum_le_sum
  intro i hi
  have ha := pow_le_pow_left₀ (abs_nonneg _) (h i (hJ hi)) 2
  rw [sq_abs] at ha
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left ha (sq_nonneg _))
end TwoPoint.Uniform.Line
