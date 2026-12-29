import TwoPoint.TailSum

/-! At infinity the integrand is capped at one. The only moment needed
for the multiplier is the one of order 2/δ for L⁶. -/
noncomputable section
open MeasureTheory Real Filter Finset
namespace TwoPoint.Truncation
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {p A C P Q d α β δ E : ℝ} {W : Ω → ENNReal} {L : Ω → ℝ}

def price (C d P L : ℝ) (w : ENNReal) : ℝ :=
  if w = ⊤ then 1 else min 1 (C*d*P^6*L^6*w.toReal^(7/8 : ℝ))

theorem price_nonneg (hC : 0 ≤ C) (hd : 0 ≤ d) (P L : ℝ) (w : ENNReal) :
    0 ≤ price C d P L w := by
  unfold price
  split <;> positivity

theorem price_le (C d P L : ℝ) (w : ENNReal) : price C d P L w ≤ 1 := by
  unfold price
  split
  · exact le_rfl
  · exact min_le_left _ _

theorem price_integrable (hC : 0 ≤ C) (hd : 0 ≤ d) (P : ℝ) (hw : Measurable W)
    (hl : Measurable L) : Integrable (fun ω => price C d P (L ω) (W ω)) μ := by
  have he : MeasurableSet {ω | W ω = ⊤} := measurableSet_eq_fun hw measurable_const
  refine (integrable_const (1:ℝ)).mono' ?_ (Eventually.of_forall fun ω => ?_)
  · unfold price
    exact (Measurable.ite he measurable_const
      (measurable_const.min (by fun_prop))).aestronglyMeasurable
  · rw [Real.norm_eq_abs,abs_of_nonneg (price_nonneg hC hd _ _ _)]
    exact price_le _ _ _ _ _

omit [MeasurableSpace Ω] in
theorem cell_price (hC : 0 ≤ C) (hd : 0 ≤ d) (P : ℝ) (L : Ω → ℝ)
    (i : ℕ) (ω : Ω) (he : ω ∈ cell W i) :
    price C d P (L ω) (W ω) ≤ (C*exp (7/8)*d)*P^6*exp (7/8*i)*(L ω)^6 := by
  have h := he.2
  have hn := ne_top_of_le_ne_top ENNReal.ofReal_ne_top h
  have ht := ENNReal.toReal_le_of_le_ofReal (exp_pos _).le h
  rw [price,ite_eq_right hn]
  apply (min_le_right _ _).trans
  apply (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow ENNReal.toReal_nonneg ht (by norm_num : (0:ℝ) ≤ 7/8))
    (by positivity : 0 ≤ C*d*P^6*L ω^6)).trans
  rw [← exp_mul,show ((i:ℝ)+1)*(7/8) = 7/8+7/8*i by ring,exp_add]
  exact le_of_eq (by ring)

def priceFactor (A C δ : ℝ) := A*(2*C)*(C*exp (7/8))*(∑' i, lapCost (δ/2) i)

theorem price_bound (n : ℕ) (hδ : 0 < δ)
    (hA : 1 ≤ A) (hC : 1 ≤ C) (hQ : 1 ≤ Q) (hP : 1 ≤ P) (hE : 0 ≤ E)
    (hd : 0 ≤ d) (hb : 0 < β) (hb' : β ≤ 1) (ha : α ≤ 1) (hgap : δ ≤ α-7/8*β)
    (hw : Measurable W) (hl : Measurable L)
    (hm : MemLp (fun ω => L ω^6) (ENNReal.ofReal (δ/2)⁻¹) μ)
    (hnorm : (∫ ω, (L ω^6)^((δ/2)⁻¹) ∂μ)^(1/((δ/2)⁻¹)) ≤ A)
    (htail : logarithmic μ W C Q α E) :
    (∫ ω, price C d P (L ω) (W ω) ∂μ) ≤ μ.real (above W (exp n)) +
      (priceFactor A C δ * (Q*P^6*d^β) + A*(2*C)*(n+1 : ℝ)^2*E) := by
  have hc : 0 < C := by linarith
  have hp : 1 < (δ/2)⁻¹ := (one_lt_inv₀ (by positivity)).mpr (by linarith)
  have hg : δ/2 ≤ α*(1-((δ/2)⁻¹)⁻¹)-7/8*β := by
    rw [inv_inv]
    nlinarith
  have hh := sum_bound n hp (fun ω => by positivity) hm hA hnorm hw
    (price_integrable hc.le hd P hw hl) (fun _ => price_nonneg hc.le hd _ _ _)
    (fun _ => price_le _ _ _ _ _) (by positivity : 0 ≤ C*exp (7/8)*d) hP hQ hC hE hb hb'
    (by positivity) hg htail (cell_price hc.le hd P L)
  apply hh.trans
  apply add_le_add le_rfl
  apply add_le_add _ le_rfl
  rw [Real.mul_rpow (by positivity : 0 ≤ C*exp (7/8)) hd]
  have ht := Real.rpow_le_self_of_one_le
    (one_le_mul_of_one_le_of_one_le hC (one_le_exp (by norm_num : (0:ℝ) ≤ 7/8))) hb'
  have hm' : 0 ≤ ∑' i, lapCost (δ/2) i := tsum_nonneg fun _ => by unfold lapCost; positivity
  have : 0 < A := by linarith
  have : 0 < Q := by linarith
  unfold priceFactor
  apply le_trans _ (le_of_eq (show A*(2*C)*(Q*P^6*(C*exp (7/8)*d^β)) *
    (∑' i, lapCost (δ/2) i) = _ by ring))
  gcongr

end TwoPoint.Truncation
