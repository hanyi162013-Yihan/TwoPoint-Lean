import TwoPoint.EntryMGF
import TwoPoint.SquareTail

/-! An exponential moment for centered squares, with a quadratic
error and no constant loss per coordinate. -/
noncomputable section
open MeasureTheory Real Finset Filter
namespace TwoPoint
variable {B t : ℝ}

def squareFactor (B : ℝ) := 1+2*B^2*exp 1
def squareCost (B : ℝ) := 2*(squareFactor B)^2+16*B^4

theorem squareFactor_pos (B : ℝ) : 0 < squareFactor B := by unfold squareFactor; positivity
theorem squareCost_pos (B : ℝ) : 0 < squareCost B := by unfold squareCost squareFactor; positivity

namespace EntryLaw
variable (ν : EntryLaw B)

def sqTerm (t : ℝ) (n : ℕ) (x : ℝ) := (t*x^2)^n/n.factorial

theorem sq_term (ht : 0 ≤ t) (n : ℕ) :
    Integrable (sqTerm t n) ν.μ ∧
      (∫ x, sqTerm t n x ∂ν.μ) ≤ (squareFactor B*t)^n := by
  obtain ⟨hi,h⟩ := ν.even_moment n
  unfold sqTerm
  simp_rw [mul_pow t,← pow_mul]
  refine ⟨(hi.const_mul _).div_const _,?_⟩
  rw [integral_div,integral_const_mul]
  apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h (by positivity))
    (by positivity)).trans
  have he := pow_div_factorial_le_exp (n:ℝ) (by positivity) n
  rw [show (n:ℝ) = ↑n * (1:ℝ) by ring] at he
  rw [exp_nat_mul,mul_one] at he
  calc
    _ = (2*B^2*t)^n*((n:ℝ)^n/n.factorial) := by simp only [mul_pow]; ring
    _ ≤ (2*B^2*t)^n*(exp 1)^n := mul_le_mul_of_nonneg_left he (by positivity)
    _ ≤ _ := by
      rw [← mul_pow]
      apply pow_le_pow_left₀ (by positivity)
      unfold squareFactor; linarith

theorem square_positive (ht : 0 ≤ t) (ht' : squareFactor B*t ≤ 1/2) :
    Integrable (fun x => exp (t*x^2)) ν.μ ∧
    (∫ x, exp (t*x^2) ∂ν.μ) ≤ exp (t+squareCost B*t^2) := by
  let r := squareFactor B*t
  have hr : 0 ≤ r := mul_nonneg (squareFactor_pos B).le ht
  have hr' : r < 1 := lt_of_le_of_lt ht' (by norm_num)
  let a := fun n => ∫ x, sqTerm t n x ∂ν.μ
  have ha (n : ℕ) (x : ℝ) : 0 ≤ sqTerm t n x := by unfold sqTerm; positivity
  have hg := summable_geometric_of_lt_one hr hr'
  have h : Summable a := Summable.of_nonneg_of_le
    (fun i => integral_nonneg (ha i)) (fun i => (ν.sq_term ht i).2) hg
  have hnorm : Summable fun n => ∫ x, ‖sqTerm t n x‖ ∂ν.μ := by
    simpa only [Real.norm_of_nonneg (ha _ _)] using h
  have he : (∑' n, a n) = ∫ x, exp (t*x^2) ∂ν.μ := by
    unfold a
    rw [integral_tsum_of_summable_integral_norm (fun n => (ν.sq_term ht n).1) hnorm]
    simp only [sqTerm,Real.exp_eq_exp_ℝ,NormedSpace.exp_eq_tsum_div]
  have h₀ : a 0 = 1 := by simp [a,sqTerm]
  have h₁ : a 1 = t := by simp [a,sqTerm,integral_const_mul,ν.variance]
  constructor
  · by_contra hi
    have hle := h.le_tsum 0 (fun n _ => integral_nonneg (ha n))
    rw [h₀,he,integral_undef hi] at hle
    norm_num at hle
  have hh : (∑' n, a (n+2)) ≤ 2*r^2 := by
    apply ((summable_nat_add_iff 2).mpr h).tsum_le_tsum
      (fun n => (ν.sq_term ht (n+2)).2) ((summable_nat_add_iff 2).mpr hg) |>.trans
    simp only [pow_add,tsum_mul_right]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    change (∑' n : ℕ, r^n) ≤ 2
    rw [tsum_geometric_of_lt_one hr hr',← one_div,div_le_iff₀ (by linarith : 0 < 1-r)]
    linarith [show r ≤ 1/2 from ht']
  rw [← he,← h.sum_add_tsum_nat_add 2,sum_range_succ,sum_range_succ,sum_range_zero,h₀,h₁]
  apply le_trans _ (add_one_le_exp _)
  unfold squareCost
  unfold r at hh
  linarith [show 0 ≤ B^4*t^2 by positivity]

theorem square_mgf (h : squareFactor B * |t| ≤ 1/2) :
    Integrable (fun x => exp (t*x^2)) ν.μ ∧
    (∫ x, exp (t*x^2) ∂ν.μ) ≤ exp (t+squareCost B*t^2) := by
  rcases le_total 0 t with ht|ht
  · exact ν.square_positive ht (by rwa [abs_of_nonneg ht] at h)
  have hi : Integrable (fun x => exp (t*x^2)) ν.μ :=
    (integrable_const (1:ℝ)).mono' (by fun_prop) (Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (exp_pos _).le]
      exact exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg ht (sq_nonneg _)))
  have h₂ : Integrable (fun x => x^2) ν.μ := (ν.even_moment 1).1
  have h₄ : Integrable (fun x => x^4) ν.μ := (ν.even_moment 2).1
  have h₄' : (∫ x, x^4 ∂ν.μ) ≤ 16*B^4 := by
    convert (ν.even_moment 2).2 using 1
    push_cast; ring
  refine ⟨hi,?_⟩
  have h' : ∀ x : ℝ, exp (t*x^2) ≤ 1+t*x^2+t^2*x^4 := by
    intro x
    have hh := negative_exp_majorant (neg_nonneg.mpr
      (mul_nonpos_of_nonpos_of_nonneg ht (sq_nonneg x)))
    rw [neg_neg] at hh
    linarith
  have hf : Integrable (fun x => 1+t*x^2) ν.μ := (integrable_const _).add (h₂.const_mul _)
  apply (integral_mono hi (hf.add (h₄.const_mul (t^2))) h').trans
  simp only [Pi.add_apply]
  rw [integral_add hf (h₄.const_mul _),integral_add (integrable_const _) (h₂.const_mul _),
    integral_const,probReal_univ,one_smul,integral_const_mul,integral_const_mul,ν.variance]
  apply le_trans _ (add_one_le_exp _)
  unfold squareCost
  linarith [mul_le_mul_of_nonneg_left h₄' (sq_nonneg t),
    show 0 ≤ (squareFactor B)^2*t^2 by positivity]
end EntryLaw
end TwoPoint
