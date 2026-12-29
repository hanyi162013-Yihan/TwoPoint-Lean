import TwoPoint.CubeMass

/-! Marginals and second moments of the uniform thickening law. -/
noncomputable section
open Real MeasureTheory ProbabilityTheory Finset Filter
namespace TwoPoint
variable {n d l r : ℕ}

theorem cubeVector_coords (n : ℕ) :
    MeasurePreserving (fun x : Vec n => x.ofLp) (cubeVector n) (productLaw cubeLaw (Fin n)) := by
  refine ⟨by fun_prop,?_⟩
  rw [cubeVector,Measure.map_map (by fun_prop) column_continuous.measurable]
  exact Measure.map_id

theorem upper_noise (j : Fin r) : MeasurePreserving (fun U : RawFrame d l r =>
    fun i => U.1 i j) (cubeNoise d l r) (productLaw cubeLaw (Fin d)) := by
  have h : MeasurePreserving (fun x : Vec r => x j) (cubeVector r) cubeLaw :=
    (measurePreserving_eval _ j).comp (cubeVector_coords r)
  exact (measurePreserving_pi (fun _ : Fin d => cubeVector r) (fun _ => cubeLaw)
    (f := fun _ x => x j) (fun _ => h)).comp measurePreserving_fst

theorem lower_noise (j : Fin r) : MeasurePreserving (fun U : RawFrame d l r =>
    (U.2 j).ofLp) (cubeNoise d l r) (productLaw cubeLaw (Fin l)) :=
  ((cubeVector_coords l).comp (measurePreserving_eval (fun _ => cubeVector l) j)).comp measurePreserving_snd

theorem cube_moves (d l r : ℕ) : ∀ᵐ U ∂cubeNoise d l r,
    (∀ i j, |U.1 i j| ≤ 1) ∧ (∀ j i, |U.2 j i| ≤ 1) := by
  apply Eventually.and
  · apply ae_all_iff.mpr
    intro i
    exact ae_all_iff.mpr fun j =>
      ((measurePreserving_eval _ i).comp (upper_noise j)).quasiMeasurePreserving.ae cube_support
  · apply ae_all_iff.mpr
    intro j
    exact ae_all_iff.mpr fun i =>
      ((measurePreserving_eval _ i).comp (lower_noise j)).quasiMeasurePreserving.ae cube_support

theorem cube_linear_second (a : Col n) :
    let μ := productLaw cubeLaw (Fin n)
    Integrable (fun x : Col n => (∑ i, x i*a i)^2) μ ∧
    (∫ x, (∑ i, x i*a i)^2 ∂μ) ≤ ∑ i, a i^2 := by
  intro μ
  have hs (i : Fin n) : ∀ᵐ x ∂μ, |x i| ≤ 1 :=
    (measurePreserving_eval (fun _ => cubeLaw) i).quasiMeasurePreserving.ae cube_support
  have hi (i j : Fin n) : Integrable (fun x : Col n => x i*x j) μ := by
    apply (integrable_const (1:ℝ)).mono' (by fun_prop)
    filter_upwards [hs i,hs j] with x h₁ h₂
    rw [Real.norm_eq_abs,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) h₁).trans h₂
  have hz (i : Fin n) : (∫ x, x i ∂μ) = 0 := by
    have h : Integrable (fun y => y) cubeLaw :=
      (integrable_const (1:ℝ)).mono' (by fun_prop) (by simpa using cube_support)
    exact (preserving_integral (measurePreserving_eval (fun _ : Fin n => cubeLaw) i) h).trans cube_centered
  have hh : iIndepFun (fun i (x : Col n) => x i) μ :=
    iIndepFun_pi (X := fun _ => id) (fun _ => aemeasurable_id)
  have off {i j : Fin n} (h : i ≠ j) : (∫ x, x i*x j ∂μ) = 0 := by
    rw [(hh.indepFun h).integral_fun_mul_eq_mul_integral
      (measurable_pi_apply i).aestronglyMeasurable (measurable_pi_apply j).aestronglyMeasurable,hz,zero_mul]
  let F := fun i j (x : Col n) => x i*x j*(a i*a j)
  have hF (i j : Fin n) : Integrable (F i j) μ := (hi i j).mul_const _
  have hsum (i : Fin n) : Integrable (fun x => ∑ j, F i j x) μ :=
    integrable_finsetSum _ fun j _ => hF i j
  have he (x : Col n) : (∑ i, x i*a i)^2 = ∑ i, ∑ j, F i j x := by
    rw [sq,sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun j _ => mul_mul_mul_comm _ _ _ _
  simp_rw [he]
  refine ⟨integrable_finsetSum _ (fun i _ => hsum i),?_⟩
  rw [integral_finsetSum _ (fun i _ => hsum i)]
  apply sum_le_sum
  intro i _
  rw [integral_finsetSum _ (fun j _ => hF i j),sum_eq_single i]
  · unfold F
    rw [integral_mul_const,← sq]
    apply mul_le_of_le_one_left (sq_nonneg _)
    have h := integral_mono_ae (hi i i) (integrable_const (1:ℝ)) (by
      filter_upwards [hs i] with x hx
      exact (le_abs_self _).trans (by rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) hx).trans hx))
    simpa using h
  · intro j _ h
    unfold F
    rw [integral_mul_const,off h.symm,zero_mul]
  · simp

theorem noise_second {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f : Ω → Col n}
    (hf : MeasurePreserving f μ (productLaw cubeLaw (Fin n))) (a : Col n) :
    Integrable (fun x => (∑ i, f x i*a i)^2) μ ∧
    (∫ x, (∑ i, f x i*a i)^2 ∂μ) ≤ ∑ i, a i^2 :=
  ⟨hf.integrable_comp_of_integrable (cube_linear_second a).1,
    (preserving_integral hf (cube_linear_second a).1).le.trans (cube_linear_second a).2⟩
end TwoPoint
