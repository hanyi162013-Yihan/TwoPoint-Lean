import TwoPoint.Model

/-! From (1.1) to a centered subgaussian moment generating function.
Integrate the even series first. Centering then removes the linear
part without a per-coordinate constant. -/
noncomputable section
open Real MeasureTheory ProbabilityTheory Filter
namespace TwoPoint.EntryLaw
variable {B : ℝ} (ν : EntryLaw B)

theorem even_moment (n : ℕ) :
    Integrable (fun x : ℝ => x^(2*n)) ν.μ ∧
    (∫ x, x^(2*n) ∂ν.μ) ≤ (2*B^2*(n:ℝ))^n := by
  by_cases hn : n = 0
  · subst n
    simp
  have hn' : 1 ≤ ((2*n:ℕ):ℝ) := by exact_mod_cast (show 1 ≤ 2*n by omega)
  obtain ⟨hi,h⟩ := ν.moments _ hn'
  have he : Even (2*n) := even_two.mul_right _
  simp only [Real.rpow_natCast,he.pow_abs,one_div] at hi h
  have hp : 0 ≤ ∫ x, x^(2*n) ∂ν.μ := integral_nonneg fun x => he.pow_nonneg x
  have hpow := pow_le_pow_left₀ (Real.rpow_nonneg hp _) h (2*n)
  rw [Real.rpow_inv_natCast_pow hp (by omega),pow_mul,mul_pow,
    Real.sq_sqrt (by positivity)] at hpow
  push_cast at hpow
  exact ⟨hi,by convert hpow using 2; ring⟩

def evenTerm (t : ℝ) (n : ℕ) (x : ℝ) := (t*x)^(2*n) / (2*n).factorial

theorem term_nonneg (t : ℝ) (n : ℕ) (x : ℝ) : 0 ≤ evenTerm t n x := by
  unfold evenTerm
  rw [pow_mul]
  positivity

theorem term_estimate (t : ℝ) (n : ℕ) :
    Integrable (evenTerm t n) ν.μ ∧
    (∫ x, evenTerm t n x ∂ν.μ) ≤ (2*B^2*t^2)^n / n.factorial := by
  obtain ⟨hi,h⟩ := ν.even_moment n
  have hf : (n.factorial:ℝ)*n^n ≤ ((2*n).factorial:ℝ) := by
    have hnat : n.factorial*n^n ≤ (2*n).factorial := by
      rw [two_mul]
      exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ _) n)).trans
        Nat.factorial_mul_pow_le_factorial
    exact_mod_cast hnat
  have ht : 0 ≤ t^(2*n) := (even_two.mul_right _).pow_nonneg t
  have hn : 0 < (n.factorial:ℝ) := by positivity
  have hn' : 0 < ((2*n).factorial:ℝ) := by positivity
  unfold evenTerm
  simp_rw [mul_pow t]
  refine ⟨(hi.const_mul _).div_const _,?_⟩
  rw [integral_div,integral_const_mul,div_le_div_iff₀ hn' hn]
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h ht) hn.le).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left hf (by positivity : 0 ≤ (2*B^2*t^2)^n))
  rw [pow_mul]
  simp only [mul_pow]
  exact le_of_eq (by ring)

theorem cosh_integral (t : ℝ) : Integrable (fun x => cosh (t*x)) ν.μ ∧
    (∫ x, cosh (t*x) ∂ν.μ) ≤ exp (2*B^2*t^2) := by
  have hf : Summable (fun n : ℕ => (2*B^2*t^2)^n / n.factorial) := by
    have hexp := NormedSpace.expSeries_summable' (𝕂 := ℝ) (2*B^2*t^2)
    apply hexp.congr
    intro n
    rw [smul_eq_mul,div_eq_mul_inv,mul_comm]
  have hg := Summable.of_nonneg_of_le
    (g := fun n => ∫ x, evenTerm t n x ∂ν.μ)
    (fun n => integral_nonneg (term_nonneg _ _)) (fun n => (ν.term_estimate t n).2) hf
  have hgn : Summable (fun n => ∫ x, ‖evenTerm t n x‖ ∂ν.μ) := by
    simpa only [Real.norm_of_nonneg (term_nonneg _ _ _)] using hg
  have he : (∑' n, ∫ x, evenTerm t n x ∂ν.μ) = ∫ x, cosh (t*x) ∂ν.μ := by
    rw [integral_tsum_of_summable_integral_norm (fun n => (ν.term_estimate t n).1) hgn]
    simp only [evenTerm,Real.cosh_eq_tsum]
  constructor
  · by_contra hbad
    have h := hg.le_tsum 0 (fun n _ => integral_nonneg (term_nonneg _ _))
    rw [he,integral_undef hbad] at h
    simp [evenTerm] at h
    linarith
  · rw [← he, Real.exp_eq_exp_ℝ,NormedSpace.exp_eq_tsum_div]
    exact hg.tsum_le_tsum (fun n => (ν.term_estimate t n).2) hf

theorem exp_integral (t : ℝ) : Integrable (fun x => exp (t*x)) ν.μ ∧
    (∫ x, exp (t*x) ∂ν.μ) ≤ exp (4*B^2*t^2) := by
  obtain ⟨hi,h⟩ := ν.cosh_integral t
  have hf : Integrable (fun x => exp (t*x)) ν.μ := by
    apply (hi.const_mul 2).mono' (by fun_prop)
    filter_upwards with x
    rw [Real.norm_of_nonneg (exp_pos _).le,cosh_eq]
    linarith [exp_pos (-(t*x))]
  refine ⟨hf,?_⟩
  have hbound : ∀ x : ℝ, exp (t*x) ≤ t*x + 2*cosh (t*x) - 1 := by
    intro x
    rw [cosh_eq]
    linarith [Real.add_one_le_exp (-(t*x))]
  have ha := ν.integrable.const_mul t
  have hb := hi.const_mul 2
  have hh := integral_mono hf ((ha.add hb).sub (integrable_const 1)) hbound
  simp only [Pi.add_apply,Pi.sub_apply] at hh
  have hiab : Integrable (fun x => t*x + 2*cosh (t*x)) ν.μ := ha.add hb
  rw [integral_sub hiab (integrable_const (1:ℝ)),integral_add ha hb, integral_const_mul,
    ν.centered,integral_const_mul,integral_const] at hh
  simp only [probReal_univ,one_smul] at hh
  rw [show (4*B^2*t^2) = (2*B^2*t^2)+(2*B^2*t^2) by ring, Real.exp_add]
  linarith [sq_nonneg (exp (2*B^2*t^2)-1)]

theorem subgaussian : HasSubgaussianMGF (fun x : ℝ => x)
    ⟨8*B^2,by positivity⟩ ν.μ where
  integrable_exp_mul t := (ν.exp_integral t).1
  mgf_le t := by
    change (∫ x, exp (t*x) ∂ν.μ) ≤ exp (8*B^2*t^2/2)
    rw [show 8*B^2*t^2/2 = 4*B^2*t^2 by ring]
    exact (ν.exp_integral t).2

end TwoPoint.EntryLaw
