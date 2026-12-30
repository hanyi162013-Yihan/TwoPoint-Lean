import TwoPoint.GramPower
/-! Outside the ellipsoids, the Gram determinant with the high
frequencies suppressed is small. -/
noncomputable section
open Real MeasureTheory Filter Finset
namespace TwoPoint.Uniform.Plane
variable {ι : Type*} [DecidableEq ι] [Fintype ι] {M U V : ℝ} {J : Finset ι}

def size (f g : ι → ℝ) := 1+∑ i, (f i^2+g i^2)
omit [DecidableEq ι] in
theorem size_one (f g : ι → ℝ) : 1 ≤ size f g :=
  le_add_of_nonneg_right (sum_nonneg fun _ _ => by positivity)

omit [DecidableEq ι] in
theorem gram_bound (f g v : ι → ℝ) (hv : ∀ i, |v i| ≤ 1) :
    gram f g v ≤ 2*(size f g)^2 := by
  have h (i) : v i^2 ≤ 1 := by
    rw [← sq_abs]
    exact pow_le_one₀ (abs_nonneg _) (hv i)
  have h₁ : ∑ i, (f i*v i)^2 ≤ size f g := by
    apply le_trans _ (le_add_of_nonneg_left zero_le_one)
    exact sum_le_sum fun i _ => by rw [mul_pow]; nlinarith [mul_le_of_le_one_right (sq_nonneg (f i)) (h i)]
  have h₂ : ∑ i, (g i*v i)^2 ≤ size f g := by
    apply le_trans _ (le_add_of_nonneg_left zero_le_one)
    exact sum_le_sum fun i _ => by rw [mul_pow]; nlinarith [mul_le_of_le_one_right (sq_nonneg (g i)) (h i)]
  rw [gram_eq,det,sq (size f g)]
  exact mul_le_mul_of_nonneg_left ((sub_le_self _ (sq_nonneg _)).trans
    (mul_le_mul h₁ h₂ (sum_nonneg fun _ _ => sq_nonneg _) (zero_le_one.trans (size_one _ _))))
    (by norm_num)

def gainAt (F : Finset ι) (U : ℝ) (i : ι) := if i ∈ F then U else 1

omit [Fintype ι] in
theorem gainAt_one (F : Finset ι) (hu : 1 ≤ U) (i : ι) : 1 ≤ gainAt F U i := by
  unfold gainAt
  split <;> first | exact hu | exact le_rfl

theorem gram_deleted (f g : ι → ℝ) (F : Finset ι) (hu : 1 ≤ U) :
    gram f g (fun i => (gainAt F U i)⁻¹) ≤
      2*det Fᶜ f g + U⁻¹^2 * gram f g (fun _ => 1) := by
  have hp := zero_lt_one.trans_le hu
  have hh := inv_le_one_of_one_le₀ hu
  rw [← binet,gram,gram]
  have hs (x : ι → ℝ) : ∑ i ∈ Fᶜ, x i = ∑ i, if i ∉ F then x i else 0 := by
    rw [← sum_filter,show univ.filter (fun i => i ∉ F) = Fᶜ by ext; simp]
  simp only [score,hs,one_pow,mul_one]
  rw [mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  rw [mul_sum]
  by_cases hi : i ∈ F
  · simp only [hi,not_true_eq_false,ite_false,zero_add,gainAt,ite_true]
    apply sum_le_sum
    intro j _
    have hj : (if j ∈ F then U else 1)⁻¹^2 ≤ 1 := by
      split
      · exact pow_le_one₀ (by positivity) hh
      simp
    unfold minorSq
    rw [← mul_assoc,mul_comm _ (U⁻¹^2)]
    exact mul_le_of_le_one_right (by positivity) hj
  simp only [hi,not_false_eq_true,ite_true,gainAt,ite_false,inv_one,one_pow,one_mul]
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro j _
  by_cases hj : j ∈ F
  · simp [hj,mul_comm]
  simp [hj,minorSq]
  positivity

end TwoPoint.Uniform.Plane
