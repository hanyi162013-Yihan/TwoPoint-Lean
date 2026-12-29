import TwoPoint.Iteration

/-! Binning the conditional expectation. The multiplier Z may depend
arbitrarily on the minor. Only its 128th moment is used. -/
noncomputable section
open MeasureTheory Real Filter Finset
namespace TwoPoint
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

structure Moment (μ : Measure Ω) (Z : Ω → ℝ) (A : ℝ) : Prop where
  nonneg : ∀ ω, 0 ≤ Z ω
  mem : MemLp Z (ENNReal.ofReal 128) μ
  norm : (∫ ω, (Z ω)^(128:ℝ) ∂μ)^(1/128 : ℝ) ≤ A

theorem holder_cell {Z : Ω → ℝ} {A : ℝ} (hZ : Moment μ Z A) (S : Set Ω) :
    (∫ ω in S, Z ω ∂μ) ≤ A * (μ.real S)^(127/128 : ℝ) := by
  have hp : (128:ℝ).HolderConjugate (128/127) := by
    rw [Real.holderConjugate_iff]; norm_num
  have hh := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ.restrict S) hp
    (f := Z) (g := fun _ => (1:ℝ)) (Eventually.of_forall hZ.nonneg)
    (Eventually.of_forall (fun _ => zero_le_one)) (hZ.mem.restrict S) (memLp_const _)
  simp only [mul_one, Real.one_rpow,integral_const,Measure.real,Measure.restrict_apply_univ,
    smul_eq_mul,show (1:ℝ)/(128/127) = 127/128 by norm_num] at hh
  have hi := hZ.mem.integrable_norm_rpow (by norm_num) (by finiteness)
  have hi' : Integrable (fun ω => Z ω ^ (128:ℝ)) μ := by
    simpa [Real.norm_eq_abs, abs_of_nonneg (hZ.nonneg _)] using hi
  have hn : 0 ≤ᵐ[μ] fun ω => Z ω ^ (128:ℝ) :=
    Eventually.of_forall (fun ω => Real.rpow_nonneg (hZ.nonneg _) _)
  have hh' := setIntegral_le_integral (s := S) hi' hn
  apply hh.trans
  exact mul_le_mul_of_nonneg_right ((Real.rpow_le_rpow
    (integral_nonneg fun ω => Real.rpow_nonneg (hZ.nonneg ω) _) hh' (by norm_num)).trans
    hZ.norm) (by positivity)

theorem integrate_charge {S : Set Ω} (hS : MeasurableSet S)
    {f Z : Ω → ℝ} (hf : Integrable f μ) {A P d z : ℝ} (hZ : Moment μ Z A)
    (hA : 1 ≤ A) (hd : 0 ≤ d)
    (h1 : ∀ ω ∈ S, f ω ≤ 1)
    (h : ∀ ω ∈ S, f ω ≤ d*P^6*exp (7/8*z)*Z ω) :
    (∫ ω in S, f ω ∂μ) ≤ A * charge P d (μ.real S) z := by
  have hA0 : 0 ≤ A := by linarith
  have hi : Integrable Z μ := hZ.mem.integrable (by norm_num)
  unfold charge
  rw [mul_min_of_nonneg _ _ hA0]
  apply le_min
  · apply (setIntegral_mono_on hf.integrableOn (integrable_const (1:ℝ)).integrableOn
      hS h1).trans
    rw [setIntegral_const,smul_eq_mul,mul_one]
    exact le_mul_of_one_le_left measureReal_nonneg hA
  · apply (setIntegral_mono_on hf.integrableOn
      (hi.const_mul (d*P^6*exp (7/8*z))).integrableOn hS h).trans
    rw [integral_const_mul, mul_left_comm A]
    exact mul_le_mul_of_nonneg_left (holder_cell hZ S) (by positivity)

def band (D : Ω → ℝ) (i : ℕ) : Set Ω :=
  {ω | err 1 (i+1 : ℝ) < D ω ∧ D ω ≤ err 1 i}

theorem band_measurable {D : Ω → ℝ} (hD : Measurable D) (i : ℕ) :
    MeasurableSet (band D i) :=
  (measurableSet_lt measurable_const hD).inter (measurableSet_le hD measurable_const)

omit [MeasurableSpace Ω] in
theorem band_cover {D : Ω → ℝ} {ω : Ω} {n : ℕ} (h : err 1 n < D ω)
    (h1 : D ω ≤ 1) : ∃ i ∈ range n, ω ∈ band D i := by
  induction n with
  | zero => simp [err] at h; linarith
  | succ n ih =>
    rcases lt_or_ge (err 1 n) (D ω) with hn|hn
    · obtain ⟨i,hi,hw⟩ := ih hn
      exact ⟨i,mem_range.mpr (Nat.lt_succ_of_lt (mem_range.mp hi)),hw⟩
    · rw [Nat.cast_succ] at h
      exact ⟨n,mem_range.mpr (Nat.lt_succ_self _),h,hn⟩

omit [MeasurableSpace Ω] in
theorem band_weight {D E : Ω → ℝ} {ω : Ω} {i j : ℕ} (hi : ω ∈ band D i)
    (hj : ω ∈ band E j) :
    (D ω*E ω)^(-7/8 : ℝ) ≤ exp (7/8*(i+j : ℝ)) * exp (7/4) := by
  have hd := (err_pos _ _).trans hi.1
  have he := (err_pos _ _).trans hj.1
  have h := mul_le_mul hi.1.le hj.1.le (err_pos _ _).le hd.le
  apply (Real.rpow_le_rpow_of_nonpos
    (mul_pos (err_pos _ _) (err_pos _ _)) h (by norm_num : (-7/8:ℝ) ≤ 0)).trans
  unfold err
  rw [← Real.exp_add, ← Real.exp_mul, ← Real.exp_add]
  exact le_of_eq (by congr 1; ring)

omit [IsProbabilityMeasure μ] in
theorem integral_cover (n : ℕ) {S : ℕ → ℕ → Set Ω}
    (hs : ∀ i j, MeasurableSet (S i j)) {f : Ω → ℝ}
    (hf : Integrable f μ) (hn : ∀ ω, 0 ≤ f ω)
    (h : ∀ ω, 0 < f ω → ∃ i ∈ range n, ∃ j ∈ range n, ω ∈ S i j) :
    (∫ ω, f ω ∂μ) ≤ ∑ i ∈ range n, ∑ j ∈ range n, ∫ ω in S i j, f ω ∂μ := by
  let g := fun i j => (S i j).indicator f
  have hg : ∀ i j, Integrable (g i j) μ := fun i j => hf.indicator (hs i j)
  have hg' : ∀ i, Integrable (fun ω => ∑ j ∈ range n, g i j ω) μ :=
    fun i => integrable_finsetSum _ (fun j _ => hg i j)
  have hgn : ∀ i j ω, 0 ≤ g i j ω :=
    fun _ _ _ => Set.indicator_nonneg (fun ω _ => hn ω) _
  have hle : f ≤ (fun ω => ∑ i ∈ range n, ∑ j ∈ range n, g i j ω) := by
    intro ω
    dsimp only
    rcases (hn ω).eq_or_lt with h0|h0
    · rw [← h0]
      exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => hgn _ _ _
    obtain ⟨i,hi,j,hj,hw⟩ := h ω h0
    apply le_trans _ (single_le_sum
      (f := fun k => ∑ l ∈ range n, g k l ω)
      (fun _ _ => sum_nonneg fun _ _ => hgn _ _ _) hi)
    apply le_trans _ (single_le_sum (f := fun k => g i k ω) (fun _ _ => hgn _ _ _) hj)
    exact le_of_eq (Set.indicator_of_mem hw f).symm
  have hh := integral_mono hf (integrable_finsetSum _ (fun i _ => hg' i)) hle
  rw [integral_finsetSum _ (fun i _ => hg' i)] at hh
  apply hh.trans
  refine sum_le_sum fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => hg i j)]
  exact sum_le_sum fun j _ => le_of_eq (integral_indicator (hs i j))

end TwoPoint
