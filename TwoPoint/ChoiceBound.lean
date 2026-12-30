import TwoPoint.FrequencyChoice
/-! Eight powers of decay versus seven powers of volume. -/
noncomputable section
open Real MeasureTheory Filter Finset
namespace TwoPoint.Uniform.Plane
variable {ι : Type*} [DecidableEq ι] [Fintype ι] {M U V : ℝ} {J : Finset ι}
variable {H F : Finset ι} {f g : ι → ℝ} {z : ℝ × ℝ} {L r : ℝ}

def weightCost (x y : ι → ℝ) := (4*size x y^2)^4

omit [DecidableEq ι] in
theorem weightCost_pos (x y : ι → ℝ) : 0 < weightCost x y := by
  have := size_one x y
  unfold weightCost
  positivity

theorem Choice.nonneg (h : Choice H F f g z U V L) : 0 ≤ L := by
  rcases h.2.2.1 with rfl|⟨rfl,_⟩ <;> positivity

theorem Choice.bound (h : Choice H F f g z U V L) (hr : 0 < r) (hu : 1 ≤ U) (hv : 0 < V)
    {a : ι → ℝ} (hp : ∀ i j, i ≠ j → |a i*a j| ≤ V) :
    let x := fun i => a i*f i
    let y := fun i => a i*g i
    exp (-r*L)*U⁻¹^F.card*(gram x y (fun j => (gainAt F U j)⁻¹))^4 ≤
      laplace r * U⁻¹^8 * weightCost x y := by
  intro x y
  have h₁ := exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr.le) h.nonneg)
  have hu' := zero_lt_one.trans_le hu
  have h₂ := pow_le_one₀ (show 0 ≤ U⁻¹ by positivity) (inv_le_one_of_one_le₀ hu)
    (n := F.card)
  have hm := (mul_le_of_le_one_right (exp_pos _).le h₂).trans h₁
  have hl := laplace_one r
  have hh := pow_le_pow_left₀ (gram_nonneg _ _ _) (gram_cost x y F hu) 4
  rcases h.2.2.2 with hU|hf|hL|hd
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
  apply (pow_le_pow_left₀ (gram_nonneg _ _ _) (gram_saving f g a F hu hv hp hd) 4).trans
  rw [mul_pow,← pow_mul]
  exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (by positivity) hl) (by positivity)

end TwoPoint.Uniform.Plane
