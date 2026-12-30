import TwoPoint.ManyCoefficients
/-! A positive expansion of the fourth power of the Gram determinant.
The terms are indexed by four ordered pairs, with repetitions. -/
noncomputable section
open Real MeasureTheory Filter Finset
namespace TwoPoint.Uniform.Plane
variable {ι : Type*} [DecidableEq ι] [Fintype ι] {M U V : ℝ} {J : Finset ι}

abbrev Pairs4 (ι : Type*) := Fin 4 → ι × ι

def degree (a : Pairs4 ι) (i : ι) :=
  ∑ k, ((if (a k).1 = i then 2 else 0) + (if (a k).2 = i then 2 else 0) : ℕ)

theorem degree_sum (a : Pairs4 ι) : ∑ i, degree a i = 16 := by
  unfold degree
  rw [sum_comm]
  simp [sum_add_distrib]

theorem degree_le (a : Pairs4 ι) (i : ι) : degree a i ≤ 16 :=
  (single_le_sum (f := degree a) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans_eq (degree_sum a)

theorem degree_eval (a : Pairs4 ι) (v : ι → ℝ) :
    ∏ i, (v i)^(degree a i) = ∏ k, ((v (a k).1)^2*(v (a k).2)^2) := by
  simp only [degree,← prod_pow_eq_pow_sum]
  rw [Finset.prod_comm]
  apply prod_congr rfl
  intro k _
  have he (j : ι) : (∏ i, (v i)^(if j = i then 2 else 0 : ℕ)) = (v j)^2 := by
    rw [prod_eq_single j]
    · simp
    · exact fun i _ hi => by simp [Ne.symm hi]
    · simp
  simp only [pow_add,prod_mul_distrib,he]

def minorSq (f g : ι → ℝ) (i j : ι) := (f i*g j-g i*f j)^2

def gramCoeff (f g : ι → ℝ) (a : Pairs4 ι) :=
  ∏ k, minorSq f g (a k).1 (a k).2

def gram (f g v : ι → ℝ) := ∑ i, ∑ j, minorSq f g i j*(v i^2*v j^2)

omit [DecidableEq ι] in
theorem gram_nonneg (f g v : ι → ℝ) : 0 ≤ gram f g v :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (by positivity)

omit [DecidableEq ι] [Fintype ι] in
theorem coeff_nonneg (f g : ι → ℝ) (a : Pairs4 ι) : 0 ≤ gramCoeff f g a :=
  prod_nonneg fun _ _ => sq_nonneg _

theorem gram_pow (f g v : ι → ℝ) :
    (gram f g v)^4 = ∑ a : Pairs4 ι, gramCoeff f g a * ∏ i, (v i)^(degree a i) := by
  let F := fun (_ : Fin 4) (a : ι × ι) => minorSq f g a.1 a.2*(v a.1^2*v a.2^2)
  have h : ∏ k, ∑ a, F k a = (gram f g v)^4 := by
    simp [F,Fintype.sum_prod_type,gram]
  rw [← h,Fintype.prod_sum F]
  apply sum_congr rfl
  intro a _
  rw [degree_eval,gramCoeff,← prod_mul_distrib]

theorem coeff_sum (f g : ι → ℝ) :
    ∑ a : Pairs4 ι, gramCoeff f g a = (gram f g (fun _ => 1))^4 := by
  simp [gram_pow]

omit [DecidableEq ι] in
theorem gram_eq (f g v : ι → ℝ) :
    gram f g v = 2*det univ (fun i => f i*v i) (fun i => g i*v i) := by
  rw [← binet]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by unfold minorSq; ring

end TwoPoint.Uniform.Plane
