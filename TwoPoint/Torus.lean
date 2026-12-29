import TwoPoint.Model

/-! Lattice distances and the Fourier inequalities in §§3, 11 and 13. -/
noncomputable section
open Real
namespace TwoPoint

def tor (x : ℝ) := |x-(round x:ℝ)|
def torSq {ι : Type*} [Fintype ι] (x : ι → ℝ) := ∑ i, (tor (x i))^2

theorem tor_nonneg (x : ℝ) : 0 ≤ tor x := abs_nonneg _
theorem tor_le_half (x : ℝ) : tor x ≤ 1/2 := abs_sub_round _
theorem tor_nearest (x : ℝ) (n : ℤ) : tor x ≤ |x-n| := round_le _ _

theorem tor_small {x : ℝ} (hx : |x| ≤ 1/2) : tor x = |x| := by
  have hle : tor x ≤ |x| := by simpa using tor_nearest x 0
  refine le_antisymm hle ?_
  by_cases h : round x = 0
  · simp [tor,h]
  have h1 : (1 : ℝ) ≤ |(round x:ℝ)| := by exact_mod_cast Int.one_le_abs h
  have h2 := abs_sub_le ((round x):ℝ) x 0
  rw [sub_zero,sub_zero,abs_sub_comm] at h2
  unfold tor
  linarith

theorem tor_sub (x y : ℝ) : tor (x-y) ≤ tor x + tor y := by
  apply (tor_nearest _ (round x - round y)).trans
  rw [Int.cast_sub, show x-y-((round x:ℝ)-round y) =
    x-(round x:ℝ) - (y-(round y:ℝ)) by ring]
  exact abs_sub _ _

theorem tor_lipschitz : LipschitzWith 1 tor := by
  have h : ∀ x y, tor x - tor y ≤ |x-y| := by
    intro x y
    apply sub_le_iff_le_add.mpr
    exact (tor_nearest x (round y)).trans (abs_sub_le _ y _)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [Real.dist_eq,NNReal.coe_one,one_mul]
  exact abs_sub_le_iff.mpr ⟨h x y,by rw [abs_sub_comm x y]; exact h y x⟩

theorem tor_cos (x : ℝ) :
    8*tor x^2 ≤ 1-cos (2*π*x) ∧ 1-cos (2*π*x) ≤ 2*π^2*tor x^2 := by
  let a := π*(x-round x)
  have ha : |a| = π*tor x := by
    unfold a tor
    rw [abs_mul,abs_of_pos pi_pos]
  have he : 1-cos (2*π*x) = 2*sin a^2 := by
    rw [← Real.cos_sub_int_mul_two_pi _ (round x),
      show 2*π*x-(round x:ℝ)*(2*π) = 2*a by unfold a; ring, Real.cos_two_mul]
    linarith [Real.sin_sq_add_cos_sq a]
  have ht : |a| ≤ π/2 := by
    rw [ha]
    linarith [mul_le_mul_of_nonneg_left (tor_le_half x) pi_pos.le]
  have h := Real.mul_abs_le_abs_sin ht
  rw [ha,← mul_assoc,div_mul_cancel₀ _ pi_pos.ne'] at h
  rw [he]
  constructor
  · have hs := pow_le_pow_left₀ (by linarith [tor_nonneg x]) h 2
    rw [sq_abs] at hs
    linarith
  · have hs : a^2 = π^2*tor x^2 := by rw [← mul_pow,← ha,sq_abs]
    linarith [Real.sin_sq_le_sq (x := a)]

theorem lazy_majorant {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) :
    x ≤ 1-1/4+(1/4)*x^2 ∧ 1-1/4+(1/4)*x^2 ≤ 1 := by
  constructor <;> nlinarith [sq_nonneg (x-1)]

theorem majorant_product {ι : Type*} [Fintype ι] {f u : ι → ℝ}
    (hf : ∀ i, 0 ≤ f i) (h : ∀ i, f i ≤ 1-u i) :
    (∏ i, f i) ≤ exp (-∑ i, u i) := by
  rw [← Finset.sum_neg_distrib,Real.exp_sum]
  apply Finset.prod_le_prod₀ (fun i _ => hf i)
  intro i _
  linarith [h i,Real.add_one_le_exp (-(u i))]

/-- The relative and absolute tolerances of (3.1) survive a restriction. -/
theorem restricted_torus {r q u b ρ γ A t : ℝ}
    (h : min (γ*u) A ≤ t) (hu : u = 2*b*q)
    (hb : 0 ≤ b) (hg : 0 ≤ γ) (hq : ρ*r ≤ q) :
    min (2*γ*b*ρ*r) A ≤ t := by
  apply le_trans _ h
  apply min_le_min _ le_rfl
  rw [hu]
  nlinarith [mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ 2*γ*b)]

end TwoPoint
