import TwoPoint.Mask

/-! Exponential tails for a vanishing masked difference and for an
oversized mask, including discrete and mixed entry distributions. -/
noncomputable section
open MeasureTheory Real Finset Filter
namespace TwoPoint
variable {B q : ℝ} {n : ℕ}

namespace EntryLaw
variable (ν : EntryLaw B)

theorem difference_atom : ν.difference.real {0} ≤ 1-smallConst B := by
  rw [Measure.real_def,difference,Measure.map_apply (by fun_prop) (measurableSet_singleton _)]
  have h := (smallConst_bounds B).2
  apply product_probability (by exact (measurableSet_singleton _).preimage (by fun_prop)) (by linarith)
  intro x
  apply le_trans _ (ν.atom_interval x)
  apply measureReal_mono _ (measure_ne_top _ _)
  intro y hy
  change x-y = 0 at hy
  change |y-x| ≤ 1/2
  rw [abs_sub_comm,hy,abs_zero]
  norm_num

theorem lazy_atom (hq : 0 ≤ q) (hq' : q ≤ 1) :
    (ν.lazyLaw q).real {0} ≤ exp (-(q*smallConst B)) := by
  apply le_trans _ (add_one_le_exp _)
  rw [Measure.real_def,lazyLaw,Measure.add_apply,Measure.smul_apply,Measure.smul_apply,
    smul_eq_mul,smul_eq_mul,Measure.dirac_apply_of_mem (Set.mem_singleton _),mul_one,
    ENNReal.toReal_add ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)),
    ENNReal.toReal_mul,ENNReal.toReal_ofReal hq,ENNReal.toReal_ofReal (sub_nonneg.mpr hq')]
  have h := ν.difference_atom
  rw [Measure.real_def] at h
  linarith [mul_le_mul_of_nonneg_left h hq]

theorem forcing_zero (hq : 0 ≤ q) (hq' : q ≤ 1) (n : ℕ) :
    (ν.auxiliary q n).real {ω | forcing ω = 0} ≤ err (q*smallConst B) n := by
  let := ν.lazy_probability hq hq'
  apply le_trans _ (show (productLaw (ν.lazyLaw q) (Fin n)).real {0} ≤ err (q*smallConst B) n by
    rw [Measure.real_def,productLaw,Measure.pi_singleton]
    simp only [Pi.zero_apply,prod_const,card_univ,Fintype.card_fin,ENNReal.toReal_pow]
    unfold err
    rw [mul_comm,Real.exp_nat_mul]
    exact pow_le_pow_left₀ ENNReal.toReal_nonneg (ν.lazy_atom hq hq') _)
  apply le_trans _ (preimage_prob (ν.forcing_marginal (q := q) n) _ (measure_ne_top _ _))
  let := mask_probability hq hq'
  apply measureReal_mono _ (measure_ne_top _ _)
  intro ω hω
  change forcing ω = 0 at hω
  change (fun i => forcing ω i) = (0 : Fin n → ℝ)
  rw [hω]
  rfl
end EntryLaw

def bitWeight (b : Bool) : ℝ := if b then 2 else 1

theorem bit_integral (hq : 0 ≤ q) (hq' : q ≤ 1) :
    Integrable bitWeight (maskLaw q) ∧ (∫ b, bitWeight b ∂maskLaw q) = 1+q := by
  have hi : ∀ b : Bool, ∀ r : ℝ, Integrable bitWeight (ENNReal.ofReal r • Measure.dirac b) :=
    fun _ _ => (integrable_dirac (by finiteness)).smul_measure ENNReal.ofReal_ne_top
  unfold maskLaw
  refine ⟨(hi _ _).add_measure (hi _ _),?_⟩
  rw [integral_add_measure (hi _ _) (hi _ _),integral_smul_measure,integral_smul_measure,
    integral_dirac,integral_dirac,ENNReal.toReal_ofReal hq,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hq'),smul_eq_mul,smul_eq_mul]
  norm_num [bitWeight]
  ring

def maskRate (q : ℝ) := q*(2*log 2-1)
theorem maskRate_pos (hq : 0 < q) : 0 < maskRate q :=
  mul_pos hq (by linarith [Real.log_two_gt_d9])

theorem mask_tail (hq : 0 ≤ q) (hq' : q ≤ 1) (n : ℕ) :
    (Measure.pi (fun _ : Fin n => maskLaw q)).real
      {x | 2*q*n < ((univ.filter (fun i => x i = true)).card:ℝ)} ≤ err (maskRate q) n := by
  let := mask_probability hq hq'
  let f := fun _ : Fin n => bitWeight
  have hi := Integrable.fintype_prod (μ := fun _ : Fin n => maskLaw q) (f := f)
    (fun _ => (bit_integral hq hq').1)
  have hn : ∀ x : Fin n → Bool, (∏ i, f i (x i)) =
      exp (((univ.filter (fun i => x i = true)).card:ℝ)*log 2) := by
    intro x
    rw [exp_nat_mul,exp_log (by norm_num : (0:ℝ) < 2)]
    simp only [f,bitWeight,← prod_filter,prod_const]
  have he := mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun x => (hn x).symm ▸ (exp_pos _).le) hi (exp (2*q*n*log 2))
  rw [integral_fintype_prod_eq_prod f] at he
  simp only [f,(bit_integral hq hq').2,prod_const,card_univ,Fintype.card_fin] at he
  have hpow : (1+q)^n ≤ exp (n*q) := by
    rw [exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) (by linarith [add_one_le_exp q]) n
  have hr : err (maskRate q) n = exp (n*q)/exp (2*q*n*log 2) := by
    rw [← exp_sub]
    unfold err maskRate
    congr 1
    ring
  rw [hr,le_div_iff₀ (exp_pos _),mul_comm]
  apply le_trans _ (he.trans hpow)
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  apply measureReal_mono _ (measure_ne_top _ _)
  intro x hx
  change exp (2*q*n*log 2) ≤ ∏ i, f i (x i)
  rw [hn,exp_le_exp]
  exact mul_le_mul_of_nonneg_right (le_of_lt hx) (by linarith [Real.log_two_gt_d9])
end TwoPoint
