import TwoPoint.Principal

/-! Lemma 9.1, the one-row estimate. We use the second moment and a
pointwise exponential majorant for the fourth power. -/
noncomputable section
open MeasureTheory ProbabilityTheory Real Finset
namespace TwoPoint
variable {B : ℝ} {ι : Type*} [Fintype ι]

def rowForm (u : ι → ℝ) (ω : ι → ℝ) := ∑ i, u i*ω i

theorem row_moments (ν : EntryLaw B) {u : ι → ℝ} (hu : ∑ i, (u i)^2 = 1) :
    MemLp (rowForm u) 2 (iid ν ι) ∧ (∫ ω, rowForm u ω ∂iid ν ι) = 0 ∧
      (∫ ω, (rowForm u ω)^2 ∂iid ν ι) = 1 := by
  have he : MemLp (fun x : ℝ => x) 2 ν.μ :=
    (memLp_two_iff_integrable_sq (by fun_prop)).mpr (ν.even_moment 1).1
  have heval := fun i : ι => measurePreserving_eval (fun _ => ν.μ) i
  have hm : ∀ i, MemLp (fun ω : ι → ℝ => u i*ω i) 2 (iid ν ι) :=
    fun i => (he.comp_measurePreserving (heval i)).const_mul _
  refine ⟨memLp_finsetSum _ (fun i _ => hm i),?_⟩
  have hc : (∫ ω, rowForm u ω ∂iid ν ι) = 0 := by
    unfold rowForm
    rw [integral_finsetSum _ (fun i _ => (hm i).integrable (by norm_num))]
    refine sum_eq_zero fun i _ => ?_
    rw [integral_const_mul]
    have hzero : (∫ ω : ι → ℝ, ω i ∂iid ν ι) = 0 :=
      (heval i).hasLaw.integral_eq.trans ν.centered
    rw [hzero,mul_zero]
  refine ⟨hc,?_⟩
  have hvar : ProbabilityTheory.variance (fun x : ℝ => x) ν.μ = 1 := by
    rw [variance_eq_integral (by fun_prop),ν.centered]
    simpa using ν.variance
  have hv : ProbabilityTheory.variance (rowForm u) (iid ν ι) = 1 := by
    have hi := variance_sum_pi (μ := fun _ => ν.μ)
      (X := fun i (x : ℝ) => u i*x) (fun i => he.const_mul _)
    have heq : rowForm u = ∑ i, fun ω => u i*ω i := by
      funext ω
      simp [rowForm,Finset.sum_apply]
    rw [heq,iid,hi]
    have h' : ∀ i, ProbabilityTheory.variance (fun x : ℝ => u i*x) ν.μ = (u i)^2 := by
      intro i
      rw [variance_const_mul (u i) (fun x : ℝ => x),hvar,mul_one]
    simp_rw [h']
    exact hu
  rw [variance_eq_integral (show Measurable (rowForm u) by unfold rowForm; fun_prop).aemeasurable,hc] at hv
  simpa using hv

theorem fourth_exp (x : ℝ) : x^4 ≤ 24*(exp x+exp (-x)) := by
  have h := Real.pow_div_factorial_le_exp |x| (abs_nonneg x) 4
  norm_num [Nat.factorial] at h
  rcases le_total 0 x with h'|h'
  · rw [abs_of_nonneg h'] at h
    linarith [exp_pos (-x)]
  · rw [abs_of_nonpos h'] at h
    linarith [exp_pos x]

def smallConst (B : ℝ) := (512 * exp (4*B^2))⁻¹

theorem smallConst_bounds (B : ℝ) : 0 < smallConst B ∧ smallConst B ≤ 1/2 := by
  unfold smallConst
  refine ⟨by positivity,?_⟩
  rw [inv_le_iff_one_le_mul₀ (by positivity)]
  linarith [one_le_exp_iff.mpr (by positivity : 0 ≤ 4*B^2)]

theorem row_shift (ν : EntryLaw B) {u : ι → ℝ} (hu : ∑ i, (u i)^2 = 1) (a : ℝ) :
    Integrable (fun ω => (rowForm u ω - a)^2) (iid ν ι) ∧
      (∫ ω, (rowForm u ω - a)^2 ∂iid ν ι) = 1+a^2 := by
  obtain ⟨hm,hc,hv⟩ := row_moments ν hu
  have hi := (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mp hm
  have hj := (hm.integrable (by norm_num)).const_mul (2*a)
  have hsub : Integrable (fun ω => (rowForm u ω)^2-2*a*rowForm u ω) (iid ν ι) := hi.sub hj
  have he : (fun ω => (rowForm u ω-a)^2) =
      (fun ω => (rowForm u ω)^2-2*a*rowForm u ω+a^2) := by funext; ring
  rw [he]
  refine ⟨hsub.add (integrable_const _),?_⟩
  rw [integral_add hsub (integrable_const _),integral_sub hi hj,integral_const_mul,
    hv,hc,integral_const,probReal_univ,one_smul,mul_zero,sub_zero]

theorem row_exp (ν : EntryLaw B) {u : ι → ℝ} (hu : ∑ i, (u i)^2 = 1) :
    let f := fun ω => exp (rowForm u ω)+exp (-rowForm u ω)
    Integrable f (iid ν ι) ∧ (∫ ω, f ω ∂iid ν ι) ≤ 2*exp (4*B^2) := by
  have hp := linear_mgf ν u 1
  have hn := linear_mgf ν u (-1)
  norm_num [hu] at hp hn
  exact ⟨hp.1.add hn.1,by simp only [rowForm]; rw [integral_add hp.1 hn.1,two_mul]; exact add_le_add hp.2 hn.2⟩

theorem row_small_ball (ν : EntryLaw B) {u : ι → ℝ} (hu : ∑ i, (u i)^2 = 1) (a : ℝ) :
    (iid ν ι).real {ω | |rowForm u ω-a| ≤ 1/2} ≤ 1-smallConst B := by
  let μ := iid ν ι
  let S := {ω | |rowForm u ω-a| ≤ 1/2}
  have hS : MeasurableSet S := by unfold S rowForm; exact measurableSet_le (by fun_prop) (by fun_prop)
  let M := 128*exp (4*B^2)
  have hm : 1 ≤ M := by
    unfold M
    linarith [one_le_exp_iff.mpr (by positivity : 0 ≤ 4*B^2)]
  have hM : 0 < M := by linarith
  let f := fun ω => exp (rowForm u ω)+exp (-rowForm u ω)
  have hi : Integrable (Sᶜ.indicator (1 : (ι → ℝ) → ℝ)) μ :=
    (integrable_const (1:ℝ)).indicator hS.compl
  obtain ⟨hf,hf'⟩ := row_exp ν hu
  obtain ⟨hx,hx'⟩ := row_shift ν hu a
  have hj : Integrable (fun ω => M/4 + M*(M+2*a^2)*Sᶜ.indicator 1 ω) μ :=
    (integrable_const _).add (hi.const_mul _)
  have h : ∀ ω, M*(rowForm u ω-a)^2 ≤
      M/4 + M*(M+2*a^2)*Sᶜ.indicator 1 ω + 24*f ω := by
    intro ω
    by_cases hω : ω ∈ S
    · rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hω)]
      have hsq := pow_le_pow_left₀ (abs_nonneg _) (show |rowForm u ω-a| ≤ 1/2 from hω) 2
      rw [sq_abs] at hsq
      have hf0 : 0 ≤ f ω := by unfold f; positivity
      linarith [mul_le_mul_of_nonneg_left hsq hM.le]
    · rw [Set.indicator_of_mem (Set.mem_compl hω),Pi.one_apply]
      have he : (rowForm u ω)^4 ≤ 24*f ω := fourth_exp _
      have hsq : (rowForm u ω-a)^2 ≤ 2*(rowForm u ω)^2 + 2*a^2 := by
        nlinarith [sq_nonneg (rowForm u ω+a)]
      linarith [mul_le_mul_of_nonneg_left hsq hM.le,sq_nonneg (M-(rowForm u ω)^2)]
  have h' := integral_mono (hx.const_mul M) (show Integrable
    (fun ω => M/4 + M*(M+2*a^2)*Sᶜ.indicator 1 ω + 24*f ω) μ from
      hj.add (hf.const_mul 24)) h
  rw [integral_const_mul,hx',integral_add hj (hf.const_mul 24),
    integral_add (integrable_const _) (hi.const_mul _),integral_const_mul,integral_const_mul,
    integral_indicator_one hS.compl,integral_const,probReal_univ,one_smul,measureReal_compl hS,
    probReal_univ] at h'
  have htail : 24*(∫ ω, f ω ∂μ) ≤ 3*M/8 := by
    change (∫ ω, f ω ∂μ) ≤ 2*exp (4*B^2) at hf'
    unfold M
    linarith
  have hp : M*(M+2*a^2)*(1-μ.real S) ≥ M*(M+2*a^2)*(1/(4*M)) := by
    rw [show M*(M+2*a^2)*(1/(4*M)) = (M+2*a^2)/4 by field_simp]
    linarith [mul_le_mul_of_nonneg_right hm (sq_nonneg a),sq_nonneg a]
  have hle := le_of_mul_le_mul_left hp (show 0 < M*(M+2*a^2) by positivity)
  have hh : smallConst B = 1/(4*M) := by unfold smallConst M; rw [one_div]; ring_nf
  change μ.real S ≤ _
  rw [hh]
  linarith

theorem lemma93 (ν : EntryLaw B) {u : ι → ℝ} (hu : ∑ i, (u i)^2 = 1) (a : ℝ) :
    (iid ν ι).real {ω | |∑ i, u i*ω i - a| ≤ smallConst B} ≤ 1-smallConst B := by
  apply le_trans _ (row_small_ball ν hu a)
  exact measureReal_mono (fun _ h => le_trans h (smallConst_bounds B).2) (measure_ne_top _ _)

end TwoPoint
