import TwoPoint.GaussianGram

/-! A deficit of k small singular values gives precisely D−k useful
Gaussian directions per column in the second moment estimate. -/
noncomputable section
open Real MeasureTheory ProbabilityTheory Finset
namespace TwoPoint
variable {l D r : ℕ} {s N t : ℝ}

private theorem gaussian_factor_bound {a : ℝ} (hs : 0 < s) (hN : 0 < N) (ht : 0 < t)
    (hl : N ≤ 2*l) (ha : s*l ≤ a^2) :
    √(1/(1+2*(1/(N*t^2)*a^2))) ≤ √(1/s)*t := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,sq_sqrt (by positivity),sq_sqrt (by positivity)]
  have hh : s*N ≤ 2*a^2 := by linarith [mul_le_mul_of_nonneg_left hl hs.le]
  field_simp
  nlinarith [mul_nonneg hN.le (sq_nonneg t)]

theorem gaussian_column (P : Fin l → Col D) (hs : 0 < s) (hN : 0 < N) (ht : 0 < t)
    (hl : N ≤ 2*l) :
    (∫ g, exp (-(1/(N*t^2))*‖LinearMap.adjoint (rectMap P) g‖^2)
      ∂stdGaussian (Vec l)) ≤ (√(1/s)*t)^(D-(singularDeficit P s).card) := by
  rw [gaussian_transpose _ (by positivity),gaussian_gram]
  let J := singularDeficit P s
  let f := fun i : Fin D => √(1/(1+2*(1/(N*t^2)*((rectMap P).singularValues i)^2)))
  have hu (i : Fin D) : f i ≤ 1 := by
    unfold f
    rw [Real.sqrt_le_one]
    exact (div_le_one (by positivity)).mpr (le_add_of_nonneg_right (by positivity))
  have hf : ∏ i ∈ J, f i ≤ 1 :=
    prod_le_one₀ (fun _ _ => sqrt_nonneg _) fun _ _ => hu _
  rw [← prod_mul_prod_compl J f]
  apply (mul_le_of_le_one_left (prod_nonneg fun _ _ => sqrt_nonneg _) hf).trans
  have hh (i : Fin D) (hi : i ∈ Jᶜ) : f i ≤ √(1/s)*t := by
    have he := mem_compl.mp hi
    simp only [J,singularDeficit,mem_filter,mem_univ,true_and,not_le] at he
    exact gaussian_factor_bound hs hN ht hl he.le
  simpa only [J,prod_const,card_compl,Fintype.card_fin] using
    prod_le_prod₀ (s := Jᶜ) (fun _ _ => sqrt_nonneg _) hh

abbrev gaussianColumns (r l : ℕ) := Measure.pi (fun _ : Fin r => stdGaussian (Vec l))

def dualLoss (P : Fin l → Col D) (N t : ℝ) (Y : Fin r → Vec l) :=
  (1/(N*t^2))*∑ j, ‖LinearMap.adjoint (rectMap P) (Y j)‖^2

theorem gaussian_deficit (P : Fin l → Col D) (r : ℕ) (hs : 0 < s) (hN : 0 < N)
    (ht : 0 < t) (hl : N ≤ 2*l) :
    (∫ Y, exp (-dualLoss P N t Y) ∂gaussianColumns r l) ≤
      (√(1/s)*t)^(r*(D-(singularDeficit P s).card)) := by
  unfold dualLoss
  simp_rw [← neg_mul,mul_sum,exp_sum]
  rw [Nat.mul_comm r,pow_mul]
  exact row_product _ (fun _ g => exp (-(1/(N*t^2))*‖LinearMap.adjoint (rectMap P) g‖^2))
    (fun _ _ => (exp_pos _).le) (fun _ => gaussian_column P hs hN ht hl)
end TwoPoint
