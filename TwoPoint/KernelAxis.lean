import TwoPoint.KernelDecay
import TwoPoint.FrequencyIntegral

/-! One eigenvector yields the inverse linear factor in (5.7), even
when the relevant coefficient is zero. All constants are uniform in
the choice of the eigenvector, the minor and the frequencies. -/
noncomputable section
open Real MeasureTheory Finset
open scoped RealInnerProductSpace
namespace TwoPoint
variable {B d q : ℝ} {n : ℕ} {p : Tolerances}

def axisAmplitude (B q : ℝ) (p : Tolerances) :=
  32*√(π/gaussRate p (4*q*smallConst B))
def axisCost (B q d : ℝ) (p : Tolerances) :=
  2+(∑' j, lapCost d j)*(2*axisAmplitude B q p+axisAmplitude B q p*upperScale B+4)
def axisRate (B q : ℝ) (p : Tolerances) :=
  min p.b (flatRate p (4*q*smallConst B))

theorem axisCost_one (B q d : ℝ) (p : Tolerances) : 1 ≤ axisCost B q d p := by
  have ht : 0 ≤ ∑' j, lapCost d j :=
    tsum_nonneg (fun _ => by unfold lapCost; positivity)
  have hu := scale_pos B
  have ha : 0 ≤ axisAmplitude B q p := by unfold axisAmplitude; positivity
  exact one_le_two.trans (le_add_of_nonneg_right (mul_nonneg ht (by positivity)))

theorem axisRate_pos (B : ℝ) (hq : 0 < q) (p : Tolerances) : 0 < axisRate B q p :=
  lt_min p.positive.2.2.2.2
    (flatRate_pos _ (by have := (smallConst_bounds B).1
                        positivity))

theorem kernel_axis (ν : EntryLaw B) (hq : 0 < q) (hq' : q ≤ 1) (hd : 0 < d)
    {e : OrthonormalBasis (Fin n) ℝ (Vec n)} {R : Operator n} {f : Fin n → ℝ}
    (h : EigenAction e R f) (i : Fin n) {L : Submodule ℝ (Vec n)} (hr : Regular p L)
    (hi : e i ∈ L) :
    kernelF ν q d R ≤ axisCost B q d p*((1+|f i|)⁻¹+err (axisRate B q p) n) := by
  let := ν.lazy_probability hq.le hq'
  let μ := productLaw (ν.lazyLaw q) (Fin n)
  let A := axisAmplitude B q p
  let M := ∑' j, lapCost d j
  let z := err (axisRate B q p) n
  have hA : 0 ≤ A := by unfold A axisAmplitude; positivity
  have hM : 0 ≤ M := tsum_nonneg (fun _ => by unfold lapCost; positivity)
  have hz : 0 < z := err_pos _ _
  have hu := scale_pos B
  have h₁ : err p.b n ≤ z := err_mono (min_le_left _ _) (by positivity)
  have h₂ : err (flatRate p (4*q*smallConst B)) n ≤ z :=
    err_mono (min_le_right _ _) (by positivity)
  have hc : 0 < 4*q*smallConst B := by
    have := (smallConst_bounds B).1
    positivity
  have hlin := linear_laplace (ν.lazy_torus hq.le hq') hc hr hi (e.norm_eq_one _) hd (f i)
  have hle : kernelF ν q d R ≤
      ∫ x, exp (-d*(f i)^2*(rowForm (e i) x)^2) ∂μ := by
    have ht := damping_integrable (ν := μ) (R.continuous_of_finiteDimensional.comp column_continuous) hd.le
    have hs : Integrable (fun x => exp (-d*(f i)^2*(rowForm (e i) x)^2)) μ := by
      apply bounded_integrable (by unfold rowForm; fun_prop)
      intro x
      exact ⟨(exp_pos _).le,exp_le_one_iff.mpr (by
        rw [neg_mul,neg_mul]; exact neg_nonpos.mpr (by positivity))⟩
    apply integral_mono ht hs
    intro x
    have hx : rowForm (e i) x = ⟪e i,column x⟫ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      change _ = x ⬝ᵥ star (e i).ofLp
      simp [rowForm,dotProduct,mul_comm]
    change exp (-d*‖R (column x)‖^2) ≤ exp (-d*(f i)^2*(rowForm (e i) x)^2)
    rw [exp_le_exp,hx,mul_assoc,h.norm_sq]
    apply mul_le_mul_of_nonpos_left _ (by linarith)
    exact single_le_sum (f := fun j => (f j)^2*⟪e j,column x⟫^2)
      (fun j _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)) (mem_univ i)
  apply (hle.trans hlin).trans
  change 2/(1+|f i|)+M*(2*A/(1+|f i|)+(A*(upperScale B*err p.b n)+4*err _ n)) ≤
    (2+M*(2*A+A*upperScale B+4))*((1+|f i|)⁻¹+z)
  have h₃ := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ M*A*upperScale B by positivity)
  have h₄ := mul_le_mul_of_nonneg_left h₂ hM
  simp only [div_eq_mul_inv]
  linarith [show 0 ≤ M*A*z by positivity,
    show 0 ≤ M*(A*upperScale B+4)*(1+|f i|)⁻¹ by positivity]

theorem eighth_axis {u A x c m : ℝ} (hu : 0 ≤ u) (hA : 1 ≤ A)
    (h : u ≤ A*((1+|x|)⁻¹+err c m)) :
    u^(1/8:ℝ) ≤ A*(factor x+err (c*(1/8)) m) := by
  have hm := err_pos c m
  have ha : 0 ≤ A := by linarith
  apply (Real.rpow_le_rpow hu h (by norm_num : (0:ℝ) ≤ 1/8)).trans
  rw [Real.mul_rpow ha (by positivity)]
  apply mul_le_mul (Real.rpow_le_self_of_one_le hA (by norm_num)) _ (by positivity) ha
  apply (Real.rpow_add_le_add_rpow (by positivity) hm.le (by norm_num : (0:ℝ) ≤ 1/8)
    (by norm_num)).trans
  rw [err_power,Real.inv_rpow (by positivity),factor,neg_div,Real.rpow_neg (by positivity)]
end TwoPoint
