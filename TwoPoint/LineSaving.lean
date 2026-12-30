import TwoPoint.LineChoice
noncomputable section
open Real MeasureTheory Filter Finset
open scoped RealInnerProductSpace
namespace TwoPoint.Uniform.Line
open Plane Fresnel
variable {ι : Type*} [DecidableEq ι] [Fintype ι] {M U V : ℝ} {J : Finset ι}
variable {H F : Finset ι} {f g : ι → ℝ} {z : ℝ × ℝ} {L r t : ℝ}

omit [DecidableEq ι] in
theorem mass_lt (x : ι → ℝ) :
    (∑ i, x i^2) ≤ ∑ i, (x i^2+x i^2) :=
  sum_le_sum fun _ _ => le_add_of_nonneg_right (sq_nonneg _)

omit [DecidableEq ι] in
theorem gram_lt (x v : ι → ℝ) (hv : ∀ i, |v i| ≤ 1) :
    gram x x v ≤ 4*size x x^2 := by
  rw [gram_sq]
  apply le_trans _ (le_mul_of_one_le_left (sq_nonneg _) (by norm_num : (1:ℝ) ≤ 4))
  apply pow_le_pow_left₀ (sum_nonneg fun _ _ => sq_nonneg _)
  apply le_trans _ ((mass_lt x).trans (le_add_of_nonneg_left zero_le_one))
  apply sum_le_sum
  intro i _
  rw [mul_pow]
  exact mul_le_of_le_one_right (sq_nonneg _) (by
    simpa using pow_le_one₀ (abs_nonneg _) (hv i) (n := 2))

theorem gram_gain (x : ι → ℝ) (F : Finset ι) (hu : 1 ≤ U)
    (he : (∑ i ∈ Fᶜ, x i^2) ≤ U⁻¹^2) :
    gram x x (fun i => (gainAt F U i)⁻¹) ≤ U⁻¹^2*(4*size x x^2) := by
  have hh : massSq x (fun i => (gainAt F U i)⁻¹) ≤ U⁻¹^2*size x x := by
    rw [massSq,← sum_add_sum_compl F,size,mul_add,mul_one,add_comm]
    apply add_le_add
    · apply le_trans _ he
      exact le_of_eq (sum_congr rfl fun i hi => by simp [gainAt,mem_compl.mp hi])
    apply le_trans _ (mul_le_mul_of_nonneg_left
      ((sum_le_univ_sum_of_nonneg (s := F) fun i => sq_nonneg (x i)).trans (mass_lt x)) (sq_nonneg _))
    rw [mul_sum]
    exact le_of_eq (sum_congr rfl fun i hi => by simp [gainAt,hi,mul_pow,mul_comm])
  rw [gram_sq]
  apply (pow_le_pow_left₀ (sum_nonneg fun _ _ => sq_nonneg _) hh 2).trans
  rw [mul_pow,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  rw [sq (U⁻¹^2)]
  exact mul_le_mul_of_nonneg_left
    ((pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hu)).trans (by norm_num)) (sq_nonneg _)

theorem Pick.saving (h : Pick H F f t U V L) (hr : 0 < r) (hu : 1 ≤ U) (hv : 0 < V)
    {s : ι → ℝ} (hp : ∀ i, |s i| ≤ V) :
    let x := fun i => s i*f i
    exp (-r*L)*U⁻¹^F.card*(gram x x (fun j => (gainAt F U j)⁻¹))^4 ≤
      laplace r * U⁻¹^8 * weightCost x x := by
  intro x
  have h₁ := exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr.le) h.1.nonneg)
  have hu' := zero_lt_one.trans_le hu
  have h₂ := pow_le_one₀ (show 0 ≤ U⁻¹ by positivity) (inv_le_one_of_one_le₀ hu) (n := F.card)
  have hm := (mul_le_of_le_one_right (exp_pos _).le h₂).trans h₁
  have hl := laplace_one r
  have h₃ (i) : |(gainAt F U i)⁻¹| ≤ 1 := by
    rw [abs_inv,abs_of_nonneg (zero_le_one.trans (gainAt_one F hu i))]
    exact inv_le_one_of_one_le₀ (gainAt_one F hu i)
  have hh := pow_le_pow_left₀ (gram_nonneg _ _ _) (gram_lt x _ h₃) 4
  rcases h.2 with hU|hf|hL|⟨ht,hd⟩
  · subst U
    simp only [inv_one,one_pow,mul_one]
    exact mul_le_mul (h₁.trans hl) hh (by positivity) (zero_le_one.trans hl)
  · rw [hf]
    exact mul_le_mul (mul_le_mul_of_nonneg_right (h₁.trans hl) (by positivity)) hh
      (by positivity) (by positivity)
  · subst L
    exact mul_le_mul ((mul_le_of_le_one_right (exp_pos _).le h₂).trans
      (laplace_bound hr hu')) hh (by positivity) (by positivity)
  apply (mul_le_of_le_one_left (by positivity) hm).trans
  apply (pow_le_pow_left₀ (gram_nonneg _ _ _)
    (gram_gain x F hu (short_mass f s F hu hv hp ht hd)) 4).trans
  rw [mul_pow,← pow_mul]
  exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (by positivity) hl) (by positivity)
end TwoPoint.Uniform.Line
