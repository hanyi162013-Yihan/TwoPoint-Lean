import TwoPoint.Holder
import TwoPoint.LaplaceBall

/-! A flexible version of the cell estimate for Lemma 7.1. The moment
order is chosen in terms of the available exponent gap. -/
noncomputable section
open MeasureTheory Real Filter
namespace TwoPoint.Truncation
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {p q A C P Q d m z α β δ E : ℝ}

theorem holder {Z : Ω → ℝ} (hp : 1 < p) (hz : ∀ ω, 0 ≤ Z ω)
    (hm : MemLp Z (ENNReal.ofReal p) μ) (S : Set Ω) :
    (∫ ω in S, Z ω ∂μ) ≤ (∫ ω, (Z ω)^p ∂μ)^(1/p) * (μ.real S)^(1-p⁻¹) := by
  have hp' : 0 < p := by linarith
  have hq := Real.HolderConjugate.conjExponent hp
  have hh := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ.restrict S) hq
    (f := Z) (g := fun _ => (1:ℝ)) (Eventually.of_forall hz)
    (Eventually.of_forall (fun _ => zero_le_one)) (hm.restrict S) (memLp_const _)
  have h : 1/p.conjExponent = 1-p⁻¹ := by rw [one_div]; linarith [hq.inv_add_inv_eq_one]
  simp only [mul_one, Real.one_rpow,integral_const,Measure.real,Measure.restrict_apply_univ,
    smul_eq_mul,h] at hh
  have hi := hm.integrable_norm_rpow (by simpa using hp') (by finiteness)
  have hi' : Integrable (fun ω => Z ω ^ p) μ := by
    simpa [Real.norm_eq_abs,abs_of_nonneg (hz _),ENNReal.toReal_ofReal hp'.le] using hi
  have hn : 0 ≤ᵐ[μ] fun ω => Z ω ^ p :=
    Eventually.of_forall (fun ω => Real.rpow_nonneg (hz _) _)
  have hh' := setIntegral_le_integral (s := S) hi' hn
  apply hh.trans
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow
    (integral_nonneg fun ω => Real.rpow_nonneg (hz ω) _) hh' (by positivity)) (by positivity)

theorem tail_cell (hm : 0 ≤ m) (hm1 : m ≤ 1) (hP : 1 ≤ P) (hQ : 1 ≤ Q)
    (hd : 0 ≤ d) (hC : 1 ≤ C) (hE : 0 ≤ E) (hz : 0 ≤ z)
    (hq : 0 < q) (hq' : q ≤ 1) (hb : 0 < β) (hb' : β ≤ 1)
    (hgap : δ ≤ α*q-7/8*β)
    (h : m ≤ C*(z+1)*(Q * err α z + E)) :
    min m (d*P^6*exp (7/8*z)*m^q) ≤
      2*C*(Q*P^6*d^β)*((z+1)*err δ z) + 2*C*(z+1)*E := by
  have hP0 : 0 < P := by linarith
  have hQ0 : 0 < Q := by linarith
  have hC0 : 0 < C := by linarith
  have hG := err_pos δ z
  by_cases hsmall : m ≤ 2*C*(z+1)*E
  · exact ((min_le_left _ _).trans hsmall).trans (le_add_of_nonneg_left (by positivity))
  have hm' : m ≤ (2*C*(z+1)*Q) * err α z := by linarith
  let y := d*P^6*exp (7/8*z)
  have hy : 0 ≤ y := by unfold y; positivity
  have hpow : m^q ≤ (2*C*(z+1)*Q) * err (α*q) z := by
    refine (Real.rpow_le_rpow hm hm' hq.le).trans ?_
    rw [Real.mul_rpow (by positivity) (err_pos _ _).le, err_power]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_self_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
        (by linarith) (by linarith)) hQ) hq') (err_pos _ _).le
  have hmle : m ≤ m^q := by simpa [min_eq_right hm1] using min_power hm hq hq'
  have hmain : y^β ≤ d^β*P^6*exp (7/8*z*β) := by
    unfold y
    rw [Real.mul_rpow (by positivity) (exp_pos _).le,Real.mul_rpow hd (by positivity),
      ← Real.exp_mul]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.rpow_le_self_of_one_le (one_le_pow₀ hP) hb') (by positivity)) (exp_pos _).le
  calc
    _ ≤ min 1 y * m^q := by
      rw [min_mul_of_nonneg _ _ (by positivity : 0 ≤ m^q),one_mul]
      exact min_le_min hmle le_rfl
    _ ≤ (d^β*P^6*exp (7/8*z*β))*((2*C*(z+1)*Q) * err (α*q) z) :=
      mul_le_mul ((min_power hy hb hb').trans hmain) hpow (by positivity) (by positivity)
    _ = 2*C*(Q*P^6*d^β)*((z+1)*err (α*q-7/8*β) z) := by
      have he : err (α*q-7/8*β) z = exp (7/8*z*β) * err (α*q) z := by
        unfold err
        rw [← Real.exp_add]
        congr 1
        ring
      rw [he]
      ring
    _ ≤ _ := by
      apply le_add_of_le_of_nonneg _ (by positivity)
      gcongr
      exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hgap) hz)

end TwoPoint.Truncation
