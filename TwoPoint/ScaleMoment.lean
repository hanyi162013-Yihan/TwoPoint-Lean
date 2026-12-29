import TwoPoint.BulkDecay

/-! A random starting scale with a uniform moment. Work on integer
scales and take one more than the last failure. Majorize its power by
a finite sum of measurable envelopes, without any measurability
assumption on a selected eigenbasis or on the starting scale. -/
noncomputable section
open MeasureTheory Real Filter Finset
namespace TwoPoint
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {C c : ℝ} {M : ℕ}

def scaleMoment (C c : ℝ) := (1+C*(∑' j, shellCost c 384 j))^(1/128:ℝ)

theorem scale_majorant (hC : 0 < C) (hc : 0 < c)
    (F : ℕ → Set Ω) (h : ∀ j < M, μ.real (F j) ≤ C*err c j) :
    ∃ Z : Ω → ℝ, Moment μ Z (scaleMoment C c) ∧ (∀ ω, 1 ≤ Z ω) ∧
      ∀ ω j, j < M → ω ∈ F j → ((j:ℝ)+1)^6 ≤ Z ω := by
  let f := fun j : ℕ =>
    (toMeasurable μ (F j)).indicator (fun _ : Ω => ((j:ℝ)+1)^768)
  have hf (j : ℕ) : Integrable (f j) μ :=
    (integrable_const _).indicator (measurableSet_toMeasurable μ _)
  have hf₀ (j : ℕ) (ω : Ω) : 0 ≤ f j ω :=
    Set.indicator_nonneg (fun _ _ => by positivity) _
  let G := fun ω => 1+∑ j ∈ range M, f j ω
  have hg (ω) : 1 ≤ G ω := le_add_of_nonneg_right (sum_nonneg fun j _ => hf₀ j ω)
  have hg₀ (ω) := zero_le_one.trans (hg ω)
  have hi : Integrable G μ := (integrable_const _).add (integrable_finsetSum _ (fun j _ => hf j))
  have hh : (∫ ω, G ω ∂μ) ≤ 1+C*(∑' j, shellCost c 384 j) := by
    unfold G
    rw [integral_add (integrable_const _) (integrable_finsetSum _ (fun j _ => hf j)),
      integral_const,probReal_univ,one_smul,integral_finsetSum _ (fun j _ => hf j)]
    apply add_le_add le_rfl
    have ht := (shell_summable hc 384).sum_le_tsum (range M)
      (fun i _ => mul_nonneg (by positivity) (err_pos _ _).le)
    apply le_trans _ (mul_le_mul_of_nonneg_left ht hC.le)
    rw [mul_sum]
    apply sum_le_sum
    intro j hj
    unfold f
    rw [integral_indicator (measurableSet_toMeasurable μ _),setIntegral_const,
      smul_eq_mul,Measure.real_def,measure_toMeasurable]
    apply (mul_le_mul_of_nonneg_right (h j (mem_range.mp hj)) (by positivity)).trans
    change C*err c j*((j:ℝ)+1)^768 ≤ C*(((j:ℝ)+1)^768*err c j)
    exact le_of_eq (by ac_rfl)
  let Z := fun ω => G ω^(1/128:ℝ)
  have hz (ω) : 1 ≤ Z ω := one_le_rpow (hg ω) (by norm_num)
  have hz₀ (ω) := zero_le_one.trans (hz ω)
  have hm : MemLp Z (ENNReal.ofReal 128) μ := by
    have hz' : AEStronglyMeasurable Z μ := by
      unfold Z
      exact (hi.aemeasurable.pow_const _).aestronglyMeasurable
    apply MemLp.of_bound hz' ((1+∑ j ∈ range M, ((j:ℝ)+1)^768)^(1/128:ℝ))
    refine Eventually.of_forall fun ω => ?_
    rw [Real.norm_of_nonneg (hz₀ ω)]
    apply rpow_le_rpow (hg₀ _) _ (by norm_num)
    apply add_le_add le_rfl
    apply sum_le_sum
    intro j _
    unfold f Set.indicator
    split
    · exact le_rfl
    · positivity
  refine ⟨Z,⟨hz₀,hm,?_⟩,hz,?_⟩
  · have he (ω) : (Z ω)^(128:ℝ) = G ω := by
      unfold Z
      rw [← rpow_mul (hg₀ ω),show (1/128:ℝ)*128 = 1 by norm_num,rpow_one]
    simp_rw [he]
    exact rpow_le_rpow (integral_nonneg hg₀) hh (by norm_num)
  · intro ω j hj hw
    have h₁ := single_le_sum (f := fun i => f i ω) (fun i _ => hf₀ i ω) (mem_range.mpr hj)
    have h₂ : ((j:ℝ)+1)^768 ≤ G ω := by
      have he : f j ω = ((j:ℝ)+1)^768 := Set.indicator_of_mem (subset_toMeasurable μ _ hw) _
      rw [he] at h₁
      exact h₁.trans (le_add_of_nonneg_left zero_le_one)
    apply le_trans _ (rpow_le_rpow (by positivity) h₂ (by norm_num : (0:ℝ) ≤ 1/128))
    rw [← rpow_natCast_mul (by positivity),show (↑(768:ℕ):ℝ)*(1/128) = ↑(6:ℕ) by norm_num,
      rpow_natCast]

omit [MeasurableSpace Ω] in
theorem last_failure {F : ℕ → Set Ω} {ω : Ω} {Z : ℝ} (hM : 1 ≤ M)
    (h : ω ∉ F M) (hZ : 1 ≤ Z) (hc : ∀ j < M, ω ∈ F j → ((j:ℝ)+1)^6 ≤ Z) :
    ∃ L : ℕ, 1 ≤ L ∧ L ≤ M ∧ (L:ℝ)^6 ≤ Z ∧ ∀ j : ℕ, L ≤ j → j ≤ M → ω ∉ F j := by
  classical
  let I := (range M).filter fun j => ω ∈ F j
  by_cases hi : I.Nonempty
  · obtain ⟨j,hj,hh⟩ := exists_max_image I id hi
    obtain ⟨hj',hω⟩ := mem_filter.mp hj
    have hjm := mem_range.mp hj'
    refine ⟨j+1,by omega,hjm,by simpa only [Nat.cast_add,Nat.cast_one] using hc j hjm hω,?_⟩
    intro k hk hk' hw
    have hkm : k < M := lt_of_le_of_ne hk' (fun he => h (he ▸ hw))
    have he : k ≤ j := hh k (mem_filter.mpr ⟨mem_range.mpr hkm,hw⟩)
    omega
  refine ⟨1,le_rfl,hM,by simpa using hZ,?_⟩
  intro k _ hk hω
  have hkm : k < M := lt_of_le_of_ne hk (fun he => h (he ▸ hω))
  exact hi ⟨k,mem_filter.mpr ⟨mem_range.mpr hkm,hω⟩⟩
end TwoPoint
