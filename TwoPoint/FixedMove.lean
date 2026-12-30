import TwoPoint.FixedMoment
import TwoPoint.CubeWeight
/-! A perturbation cube of side proportional to t/(r+1) permits
the same concentration thresholds at every fixed rank. -/
noncomputable section
open Real MeasureTheory Filter Finset
namespace TwoPoint.Uniform.Many
variable {d l r : ℕ} {B C s α N t M : ℝ}

theorem rank_square (r : ℕ) : (r:ℝ) ≤ (factor r)^2 := by
  unfold factor
  nlinarith [Nat.cast_nonneg (α := ℝ) r]

theorem penalty_smul (P : Fin l → Col d) (U : RawFrame d l r) (a : ℝ) :
    framePenalty P (a • U) = a^2*framePenalty P U := by
  simp only [framePenalty,Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,PiLp.smul_apply,
    smul_eq_mul,mul_assoc,← mul_sum,mul_pow,← mul_add]

theorem small_move (P : Fin l → Col d) (Z U : RawFrame d l r)
    (hN : 0 < N) (ht : 0 < t) (hu : framePenalty P U ≤ 16*C*N^2*(factor r)^2) :
    err (2*C) N * frameIntegrand (scaleFrame N Z.1) Z.2 N (2*t) P ≤
      frameIntegrand (scaleFrame N (Z+(t/factor r) • U).1) (Z+(t/factor r) • U).2 N (4*t) P := by
  rw [div_eq_mul_inv,← smul_smul]
  apply frameIntegrand_move _ _ _ hN ht
  rw [penalty_smul,inv_pow,inv_mul_le_iff₀ (pow_pos (factor_pos r) _),mul_comm]
  exact hu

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

theorem fixed_move (P : Fin l → Col d) (Z : RawFrame d l r)
    (hN : 0 < N) (ht : 0 < t) (hC : 0 < C) (hP : hsEnergy P ≤ C*N^2) :
    3/4 ≤ (cubeNoise d l r).real {U | err (2*C) N *
      frameIntegrand (scaleFrame N Z.1) Z.2 N (2*t) P ≤
      frameIntegrand (scaleFrame N (Z+(t/factor r) • U).1) (Z+(t/factor r) • U).2 N (4*t) P} := by
  obtain ⟨hi,hu⟩ := noise_penalty P r
  have hm : Measurable (framePenalty P (r := r)) := by
    unfold framePenalty
    fun_prop
  have hh := factor_pos r
  apply fraction (b := 16*C*N^2*(factor r)^2) (by positivity) (framePenalty_nonneg P) hm hi
  · have hr' := rank_square r
    linarith [mul_le_mul_of_nonneg_left hP (by positivity : 0 ≤ 2*(r:ℝ)),
      mul_le_mul_of_nonneg_right hr' (by positivity : 0 ≤ C*N^2),
      show 0 ≤ C*N^2*(factor r)^2 by positivity]
  · exact fun U h => small_move P Z U hN ht h

set_option maxHeartbeats 500000 in
theorem retained (H : RectangleControl B C s α)
    (ν : EntryLaw B) (Z : RawFrame d l r) (hN : 0 < N) (ht : 0 < t)
    (he : (d:ℝ)+l = N) (hM : 0 < M)
    (hsmall : err 1 ((l:ℝ)*d) ≤ M/8) (hw : M ≤ rawWeight ν N (2*t) Z) :
    1/2 ≤ (cubeNoise d l r).real {U |
      err (2*C) N*M/8 ≤ rawWeight ν N (4*t) (Z+(t/factor r) • U)} := by
  let μ := LazyMatrix ν l d
  let f := frameIntegrand (scaleFrame N Z.1) Z.2 N (2*t)
  let g := fun z : (Fin l → Col d) × RawFrame d l r =>
    frameIntegrand (scaleFrame N (Z+(t/factor r) • z.2).1) (Z+(t/factor r) • z.2).2 N (4*t) z.1
  let E := {P : Fin l → Col d | C*l*d < hsEnergy P}
  have hE : MeasurableSet E :=
    measurableSet_lt measurable_const (hsEnergy_continuous l d).measurable
  have hf : Measurable f := (frameIntegrand_continuous N (2*t)
    (continuous_const (y := scaleFrame N Z.1)) (continuous_const (y := Z.2)) continuous_id).measurable
  have hg : Measurable g := (frameIntegrand_continuous N (4*t)
    (show Continuous (fun z : (Fin l → Col d) × RawFrame d l r =>
      scaleFrame N (Z+(t/factor r) • z.2).1) by unfold scaleFrame; fun_prop)
    (show Continuous (fun z : (Fin l → Col d) × RawFrame d l r => (Z+(t/factor r) • z.2).2)
      by fun_prop) continuous_fst).measurable
  have h₁ : ∀ P, 0 ≤ f P ∧ f P ≤ 1 := frameIntegrand_range _ _ hN _
  have h₂ : ∀ p, 0 ≤ g p ∧ g p ≤ 1 := fun p => frameIntegrand_range _ _ hN _ _
  change M ≤ ∫ P, f P ∂μ at hw
  have hμ : μ.real E ≤ (∫ P, f P ∂μ)/8 := (H.cutoff ν l d).trans
    (hsmall.trans (by gcongr))
  have h : 1/2 ≤ (cubeNoise d l r).real {U |
      err (2*C) N*(∫ P, f P ∂μ)/8 ≤ ∫ P, g (P,U) ∂μ} := by
    apply retain_half hf hg h₁ h₂ (err_pos _ _) (hM.trans_le hw) hE hμ
    intro P hp
    have hP : hsEnergy P ≤ C*l*d := le_of_not_gt hp
    apply fixed_move P Z hN ht H.positive.1
    apply hP.trans
    have hc := H.positive.1
    rw [mul_assoc,sq]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (by linarith [Nat.cast_nonneg (α := ℝ) d])
      (by linarith [Nat.cast_nonneg (α := ℝ) l]) (by positivity) hN.le) hc.le
  apply h.trans
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro U hU
  exact le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hw
    (err_pos _ _).le) (by norm_num)) hU
end TwoPoint.Uniform.Many
