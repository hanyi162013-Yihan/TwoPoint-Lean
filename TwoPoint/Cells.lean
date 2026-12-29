import TwoPoint.Errors

/-! An alternative to the layer-cake proof of §§7.1–7.2.
Partition the two distances separately on an exponential grid. On a
cell of mass m, Hölder with exponent 128 on L^6 costs m^(127/128).
The strict gap 127/128 > (7/8)(9/8) makes the double series geometric.
Keep the trivial mass bound on cells dominated by the additive error.
-/
noncomputable section
open Real Finset
namespace TwoPoint

def gain (a : ℝ) := min 1 (9/8*a)
def slack (a : ℝ) := a*(127/128) - 7/8*gain a
def charge (P d m z : ℝ) :=
  min m (d*P^6*exp (7/8*z)*m^(127/128 : ℝ))

theorem gain_pos {a : ℝ} (ha : 0 < a) : 0 < gain a := by unfold gain; positivity
theorem gain_le (a : ℝ) : gain a ≤ 1 := min_le_left _ _
theorem slack_pos {a : ℝ} (ha : 0 < a) : 0 < slack a := by
  unfold slack gain
  linarith [min_le_right (1:ℝ) (9/8*a)]

theorem min_power {x b : ℝ} (hx : 0 ≤ x) (hb : 0 < b) (hb1 : b ≤ 1) :
    min 1 x ≤ x^b := by
  rcases hx.eq_or_lt with hz|hz
  · rw [← hz, Real.zero_rpow hb.ne']
    exact min_le_right _ _
  rcases le_total 1 x with h|h
  · exact (min_le_left _ _).trans (one_le_rpow h hb.le)
  · exact (min_le_right _ _).trans (by simpa using Real.rpow_le_rpow_of_exponent_ge hz h hb1)

theorem cell_estimate {a m P d z C E : ℝ} {k : ℕ}
    (ha : 0 < a) (hm : 0 ≤ m) (hm1 : m ≤ 1) (hP : 1 ≤ P)
    (hd : 0 ≤ d) (hC : 1 ≤ C) (hE : 0 ≤ E)
    (h : m ≤ C * (P^k * err a z + E)) :
    charge P d m z ≤ 2*C*(P^(k+6)*d^(gain a)) * err (slack a) z + 2*C*E := by
  have hP0 : 0 < P := by linarith
  have hC0 : 0 < C := by linarith
  have hb := gain_pos ha
  have hG := err_pos (slack a) z
  by_cases hsmall : m ≤ 2*C*E
  · exact ((min_le_left _ _).trans hsmall).trans (le_add_of_nonneg_left (by positivity))
  have hm' : m ≤ (2*C*P^k) * err a z := by linarith
  let y := d*P^6*exp (7/8*z)
  have hy : 0 ≤ y := by unfold y; positivity
  have hpow : m^(127/128 : ℝ) ≤ (2*C*P^k) * err (a*(127/128)) z := by
    have hz := err_pos a z
    refine (Real.rpow_le_rpow hm hm' (by norm_num : (0:ℝ) ≤ 127/128)).trans ?_
    rw [Real.mul_rpow (by positivity) hz.le, err_power]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_self_of_one_le
      (one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ hP)) (by norm_num))
      (err_pos _ _).le
  have hmle : m ≤ m^(127/128:ℝ) := by
    simpa [min_eq_right hm1] using min_power hm (by norm_num : (0:ℝ) < 127/128)
      (by norm_num)
  have hmain : y^(gain a) ≤ d^(gain a)*P^6*exp (7/8*z*gain a) := by
    unfold y
    rw [Real.mul_rpow (by positivity) (exp_pos _).le, Real.mul_rpow hd (by positivity),
      ← Real.exp_mul]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.rpow_le_self_of_one_le (one_le_pow₀ hP) (gain_le _)) (by positivity))
      (exp_pos _).le
  calc
    _ ≤ min 1 y * m^(127/128:ℝ) := by
      rw [min_mul_of_nonneg _ _ (by positivity : 0 ≤ m^(127/128 : ℝ)), one_mul]
      exact min_le_min hmle le_rfl
    _ ≤ (d^(gain a)*P^6*exp (7/8*z*gain a))*((2*C*P^k) * err (a*(127/128)) z) :=
      mul_le_mul ((min_power hy hb (gain_le _)).trans hmain) hpow (by positivity)
        (by positivity)
    _ = 2*C*(P^(k+6)*d^(gain a)) * err (slack a) z := by
      have he : err (slack a) z = exp (7/8*z*gain a) * err (a*(127/128)) z := by
        unfold err slack
        rw [← Real.exp_add]
        congr 1
        ring
      rw [he, pow_add]
      ring
    _ ≤ _ := le_add_of_nonneg_right (by positivity)

def geomCost (r : ℝ) := (1 / (1 - exp (-r)))^2

theorem cells_sum {r M E : ℝ} (hr : 0 < r) (hM : 0 ≤ M)
    (n : ℕ) (f : ℕ → ℕ → ℝ)
    (h : ∀ i ∈ range n, ∀ j ∈ range n, f i j ≤ M * err r (i+j : ℝ) + E) :
    (∑ i ∈ range n, ∑ j ∈ range n, f i j) ≤
      M * geomCost r + (n:ℝ)^2 * E := by
  let q := exp (-r)
  have hq : 0 < q := exp_pos _
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hs : (∑ i ∈ range n, q^i) ≤ 1/(1-q) := by
    simpa using geom_sum_Ico_le_of_lt_one (m := 0) (n := n) hq.le hq1
  have hb : (∑ i ∈ range n, ∑ j ∈ range n, err r (i+j : ℝ)) ≤ geomCost r := by
    have he : ∀ i j : ℕ, err r (i+j : ℝ) = q^i*q^j := by
      intro i j
      unfold err q
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
      ring
    simp_rw [he]
    rw [← Finset.sum_mul_sum, ← sq]
    exact pow_le_pow_left₀ (by positivity) hs _
  refine (Finset.sum_le_sum fun i hi => Finset.sum_le_sum (h i hi)).trans ?_
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, sum_const, card_range, nsmul_eq_mul]
  rw [sq, mul_assoc (n:ℝ)]
  exact add_le_add (mul_le_mul_of_nonneg_left hb hM) le_rfl

end TwoPoint
