import TwoPoint.TailCells

/-! Lemma 7.1, partition at exponential heights. The exceptional set
includes W = ∞. No moment of W on that set is required. -/
noncomputable section
open MeasureTheory Real Filter Finset
namespace TwoPoint.Truncation
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {p A C P Q d α β δ E : ℝ} {W : Ω → ENNReal} {Z F : Ω → ℝ}

def above (W : Ω → ENNReal) (u : ℝ) := {ω | ENNReal.ofReal u < W ω}

def cell (W : Ω → ENNReal) (i : ℕ) :=
  {ω | (i = 0 ∨ ENNReal.ofReal (exp i) < W ω) ∧ W ω ≤ ENNReal.ofReal (exp (i+1 : ℝ))}

theorem cell_measurable (hW : Measurable W) (i : ℕ) : MeasurableSet (cell W i) :=
  ((MeasurableSet.const _).union (measurableSet_lt measurable_const hW)).inter
    (measurableSet_le hW measurable_const)

omit [MeasurableSpace Ω] in
theorem cell_cover (n : ℕ) (ω : Ω) (h : ω ∉ above W (exp n)) :
    ∃ i ∈ range (n+1), ω ∈ cell W i := by
  have hv : W ω ≤ ENNReal.ofReal (exp n) := le_of_not_gt h
  have hex : ∃ i : ℕ, W ω ≤ ENNReal.ofReal (exp (i+1 : ℝ)) :=
    ⟨n,hv.trans (ENNReal.ofReal_le_ofReal (exp_le_exp.mpr (by linarith)))⟩
  have hle : Nat.find hex ≤ n := Nat.find_min' hex
    (hv.trans (ENNReal.ofReal_le_ofReal (exp_le_exp.mpr (by linarith))))
  refine ⟨Nat.find hex,mem_range.mpr (by omega),?_,Nat.find_spec hex⟩
  by_cases hi : Nat.find hex = 0
  · exact Or.inl hi
  right
  have hl := Nat.find_min hex (show Nat.find hex-1 < Nat.find hex by omega)
  rw [Nat.cast_sub (by omega),Nat.cast_one,sub_add_cancel] at hl
  exact lt_of_not_ge hl

theorem split (n : ℕ) (hw : Measurable W) (hf : Integrable F μ)
    (hn : ∀ ω, 0 ≤ F ω) (hu : ∀ ω, F ω ≤ 1) :
    (∫ ω, F ω ∂μ) ≤ μ.real (above W (exp n)) +
      ∑ i ∈ range (n+1), ∫ ω in cell W i, F ω ∂μ := by
  let S := above W (exp n)
  have hs : MeasurableSet S := measurableSet_lt measurable_const hw
  let g (i : ℕ) := (cell W i).indicator F
  have hg (i : ℕ) : Integrable (g i) μ := hf.indicator (cell_measurable hw i)
  have hg' (i : ℕ) (ω : Ω) : 0 ≤ g i ω := Set.indicator_nonneg (fun ω _ => hn ω) _
  have hi : Integrable (S.indicator (fun _ => (1:ℝ))) μ := (integrable_const _).indicator hs
  have hle : F ≤ (fun ω => S.indicator (fun _ => (1:ℝ)) ω + ∑ i ∈ range (n+1), g i ω) := by
    intro ω
    dsimp only
    by_cases h : ω ∈ S
    · rw [Set.indicator_of_mem h]
      exact (hu ω).trans (le_add_of_nonneg_right (sum_nonneg fun i _ => hg' i ω))
    rw [Set.indicator_of_notMem h,zero_add]
    obtain ⟨i,hi,he⟩ := cell_cover n ω h
    exact le_trans (le_of_eq (Set.indicator_of_mem he F).symm)
      (single_le_sum (f := fun j => g j ω) (fun j _ => hg' j ω) hi)
  have hg'' := integrable_finsetSum (range (n+1)) (fun i _ => hg i)
  have h := integral_mono hf (hi.add hg'') hle
  simp only [Pi.add_apply] at h
  rw [integral_add hi hg'',integral_finsetSum _ (fun i _ => hg i),
    integral_indicator hs,setIntegral_const,smul_eq_mul,mul_one] at h
  apply h.trans
  apply add_le_add le_rfl
  apply Finset.sum_le_sum
  intro i _
  exact le_of_eq (integral_indicator (cell_measurable hw i))

theorem cell_integral (hp : 1 < p) (hz : ∀ ω, 0 ≤ Z ω)
    (hm : MemLp Z (ENNReal.ofReal p) μ) (hA : 1 ≤ A)
    (hnorm : (∫ ω, (Z ω)^p ∂μ)^(1/p) ≤ A) (hw : Measurable W)
    (hf : Integrable F μ) (hu : ∀ ω, F ω ≤ 1) (hd : 0 ≤ d)
    (i : ℕ) (h : ∀ ω ∈ cell W i, F ω ≤ d*P^6*exp (7/8*i)*Z ω) :
    (∫ ω in cell W i, F ω ∂μ) ≤ A *
    min (μ.real (cell W i)) (d*P^6*exp (7/8*i)*(μ.real (cell W i))^(1-p⁻¹)) := by
  have hi : Integrable Z μ := hm.integrable (by simpa using hp.le)
  have hs := cell_measurable hw i
  rw [mul_min_of_nonneg _ _ (by linarith : 0 ≤ A)]
  apply le_min
  · apply (setIntegral_mono_on hf.integrableOn (integrable_const (1:ℝ)).integrableOn
      hs (fun ω _ => hu ω)).trans
    rw [setIntegral_const,smul_eq_mul,mul_one]
    exact le_mul_of_one_le_left measureReal_nonneg hA
  · apply (setIntegral_mono_on hf.integrableOn
      (hi.const_mul (d*P^6*exp (7/8*i))).integrableOn hs h).trans
    rw [integral_const_mul,mul_left_comm A]
    exact mul_le_mul_of_nonneg_left ((holder hp hz hm _).trans
      (mul_le_mul_of_nonneg_right hnorm (by positivity))) (by positivity)

end TwoPoint.Truncation
