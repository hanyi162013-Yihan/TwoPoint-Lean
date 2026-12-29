import TwoPoint.Model

/-! The exponents in §§6–8, as exact real powers. -/
noncomputable section
namespace TwoPoint

def splitRadius (u : ℝ) := u^(1/38 : ℝ)
def gapMain (n u : ℝ) := n^(18/5 : ℝ) * u^(4/285 : ℝ)

theorem split_sandwich {u : ℝ} (hu : 0 < u) (hu1 : u ≤ 1) :
    u ≤ splitRadius u ∧ splitRadius u ≤ 1 := by
  constructor
  · simpa [splitRadius] using Real.rpow_le_rpow_of_exponent_ge hu hu1
      (by norm_num : (1/38 : ℝ) ≤ 1)
  · exact Real.rpow_le_one hu.le hu1 (by norm_num)

theorem gapMain_ge {n u : ℝ} (hn : 1 ≤ n) (hu : 0 < u) (hu1 : u ≤ 1) :
    u ≤ gapMain n u := by
  have h := Real.rpow_le_rpow_of_exponent_ge hu hu1 (by norm_num : (4/285 : ℝ) ≤ 1)
  rw [Real.rpow_one] at h
  exact h.trans (le_mul_of_one_le_left (Real.rpow_nonneg hu.le _)
    (Real.one_le_rpow hn (by norm_num)))

theorem origin_power {n u : ℝ} (hn : 1 ≤ n) (hu : 0 < u) :
    n^(4/3 : ℝ) * (splitRadius u)^(8/15 : ℝ) ≤ gapMain n u := by
  unfold splitRadius gapMain
  rw [← Real.rpow_mul hu.le, show (1/38 : ℝ)*(8/15) = 4/285 by norm_num]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hn (by norm_num))
    (by positivity)

theorem away_power {n u : ℝ} (hn : 0 < n) (hu : 0 < u) :
    n^2/u * (n^(8/3 : ℝ) * (splitRadius u)⁻¹^2 * (3*(u/n))^(16/15 : ℝ)) =
      (3 : ℝ)^(16/15 : ℝ) * gapMain n u := by
  have he : (splitRadius u)⁻¹^2 = u^(-1/19 : ℝ) := by
    unfold splitRadius
    rw [inv_pow, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hu.le, ← Real.rpow_neg hu.le]
    norm_num
  have hn' : n^2 * n^(8/3 : ℝ) / n^(16/15 : ℝ) = n^(18/5 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hn, ← Real.rpow_sub hn]
    norm_num
  have hu' : u^(-1/19 : ℝ) * u^(16/15 : ℝ) / u = u^(4/285 : ℝ) := by
    rw [← Real.rpow_add hu, show u ^ ((-1/19 : ℝ) + 16/15) / u =
      u ^ ((-1/19 : ℝ) + 16/15 - 1) by rw [Real.rpow_sub hu, Real.rpow_one]]
    norm_num
  unfold gapMain
  rw [he, Real.mul_rpow (by norm_num : (0:ℝ) ≤ 3) (by positivity),
    Real.div_rpow hu.le hn.le, ← hn', ← hu']
  ring

/-- The cancellation in (6.2). No independence or comparison of the
two events is assumed. The two bounds concern the same number. -/
theorem balance {x W : ℝ} (hx : 0 ≤ x) (hw : 0 < W) :
    min (x*W^(7/8 : ℝ)) W⁻¹ ≤ x^(8/15 : ℝ) := by
  by_cases hz : x = 0
  · rw [hz, zero_mul, Real.zero_rpow (by norm_num : (8/15:ℝ) ≠ 0)]
    exact min_le_left _ _
  have hxp := hx.lt_of_ne (Ne.symm hz)
  rcases le_total W⁻¹ (x^(8/15 : ℝ)) with h|h
  · exact (min_le_right _ _).trans h
  apply (min_le_left _ _).trans
  have hv : W ≤ (x^(8/15 : ℝ))⁻¹ := by
    rwa [← inv_le_inv₀ (by positivity) hw, inv_inv]
  calc
    _ ≤ x * ((x^(8/15 : ℝ))⁻¹)^(7/8 : ℝ) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hw.le hv (by norm_num)) hx
    _ = _ := by
      rw [Real.inv_rpow (by positivity), ← Real.rpow_mul hx, ← div_eq_mul_inv,
        show x / x^((8/15 : ℝ)*(7/8)) = x^(1-(8/15 : ℝ)*(7/8)) by
          rw [Real.rpow_sub hxp, Real.rpow_one]]
      norm_num

theorem balance_error {p x W C E : ℝ} (hx : 0 ≤ x) (hw : 0 < W) (hC : 0 ≤ C)
    (hq : p ≤ C*(x*W^(7/8 : ℝ)) + E) (hl : p ≤ C*W⁻¹ + E) :
    p ≤ C*x^(8/15 : ℝ) + E := by
  have h := mul_le_mul_of_nonneg_left (balance hx hw) hC
  rw [mul_min_of_nonneg _ _ hC] at h
  exact sub_le_iff_le_add.mp ((le_min (sub_le_iff_le_add.mpr hq)
    (sub_le_iff_le_add.mpr hl)).trans h)

theorem two_power {m t : ℝ} (hm : 0 ≤ m) (ht : 0 ≤ t) :
    (m^5*t^2)^(8/15 : ℝ) = m^(8/3 : ℝ)*t^(16/15 : ℝ) := by
  rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast m 5,
    ← Real.rpow_natCast t 2, ← Real.rpow_mul hm, ← Real.rpow_mul ht]
  norm_num

theorem one_power {m t : ℝ} (hm : 0 ≤ m) (ht : 0 ≤ t) :
    (m^(5/2:ℝ)*t)^(8/15 : ℝ) = m^(4/3 : ℝ)*t^(8/15 : ℝ) := by
  rw [Real.mul_rpow (by positivity) ht, ← Real.rpow_mul hm]
  norm_num

end TwoPoint
