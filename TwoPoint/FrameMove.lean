import TwoPoint.FramePenalty

/-! Perturb a center in a cube. The good perturbation can depend on
the fixed matrix P at this intermediate stage. -/
noncomputable section
open MeasureTheory Real Finset Filter
namespace TwoPoint
variable {d l r : ℕ} {C N t : ℝ}

private theorem linear_move {m : ℕ} (x u a : Col m) (t : ℝ) :
    (∑ i, (x i + t*u i)*a i)^2 ≤ 2*(∑ i, x i*a i)^2 + 2*t^2*(∑ i, u i*a i)^2 := by
  simp_rw [add_mul,mul_assoc t,sum_add_distrib,← mul_sum]
  linarith [sq_nonneg ((∑ i, x i*a i) - t * ∑ i, u i*a i)]

theorem framePenalty_move (P : Fin l → Col d) (Z U : RawFrame d l r) (t : ℝ) :
    framePenalty P (Z+t • U) ≤ 2*framePenalty P Z + 2*t^2*framePenalty P U := by
  unfold framePenalty
  rw [mul_sum,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro j _
  rw [mul_add,mul_add,add_add_add_comm]
  apply add_le_add
  · rw [mul_sum,mul_sum,← sum_add_distrib]
    exact sum_le_sum fun i _ => linear_move (fun k => Z.1 k j) (fun k => U.1 k j) (P i) t
  · rw [mul_sum,mul_sum,← sum_add_distrib]
    exact sum_le_sum fun k _ => linear_move (Z.2 j).ofLp (U.2 j).ofLp (fun i => P i k) t

theorem frameIntegrand_move (P : Fin l → Col d) (Z U : RawFrame d l r)
    (hN : 0 < N) (ht : 0 < t) (hu : framePenalty P U ≤ 16*C*N^2) :
    err (2*C) N * frameIntegrand (scaleFrame N Z.1) Z.2 N (2*t) P ≤
      frameIntegrand (scaleFrame N (Z+t • U).1) (Z+t • U).2 N (4*t) P := by
  rw [frameIntegrand_formula Z P hN,frameIntegrand_formula (Z+t • U) P hN,err,← exp_add,exp_le_exp]
  field_simp
  linarith [framePenalty_move P Z U t,framePenalty_nonneg P Z,
    mul_le_mul_of_nonneg_left hu (sq_nonneg t)]

private theorem fraction {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {f : X → ℝ} {E : Set X}
    {b : ℝ} (hb : 0 < b) (hp : ∀ x, 0 ≤ f x) (hf : Measurable f)
    (hi : Integrable f μ) (hu : (∫ x, f x ∂μ) ≤ b/4)
    (h : ∀ x, f x ≤ b → x ∈ E) : 3/4 ≤ μ.real E := by
  let S := {x | b ≤ f x}
  have hm : MeasurableSet S := measurableSet_le measurable_const hf
  have he := mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall hp) hi b
  have hE : μ.real S ≤ 1/4 := by
    apply le_of_mul_le_mul_left _ hb
    exact he.trans (hu.trans (by linarith))
  apply le_trans (b := μ.real Sᶜ)
  · rw [measureReal_compl hm,probReal_univ]
    linarith
  · exact measureReal_mono (fun x hx => h x (le_of_not_ge hx)) (measure_ne_top μ _)

theorem fixed_move (P : Fin l → Col d) (Z : RawFrame d l r) (hr : r ≤ 2)
    (hN : 0 < N) (ht : 0 < t) (hC : 0 < C) (hP : hsEnergy P ≤ C*N^2) :
    3/4 ≤ (cubeNoise d l r).real {U | err (2*C) N *
      frameIntegrand (scaleFrame N Z.1) Z.2 N (2*t) P ≤
      frameIntegrand (scaleFrame N (Z+t • U).1) (Z+t • U).2 N (4*t) P} := by
  obtain ⟨hi,hu⟩ := noise_penalty P r
  have hm : Measurable (framePenalty P (r := r)) := by
    unfold framePenalty
    fun_prop
  apply fraction (b := 16*C*N^2) (by positivity) (framePenalty_nonneg P) hm hi
  · have hr' : (r:ℝ) ≤ 2 := by exact_mod_cast hr
    linarith [mul_le_mul_of_nonneg_left hP (by positivity : 0 ≤ 2*(r:ℝ)),
      mul_le_mul_of_nonneg_right hr' (by positivity : 0 ≤ C*N^2)]
  · exact fun U h => frameIntegrand_move P Z U hN ht h
end TwoPoint
