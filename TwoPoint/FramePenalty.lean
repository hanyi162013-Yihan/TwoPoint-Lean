import TwoPoint.CubeLinear

/-! The squared Hilbert–Schmidt residual of the two blocks. -/
noncomputable section
open Real MeasureTheory Finset Filter
namespace TwoPoint
variable {n d l r : ℕ} {B N t : ℝ}

def framePenalty (P : Fin l → Col d) (Z : RawFrame d l r) :=
  ∑ j, ((∑ i, (∑ k, Z.1 k j * P i k)^2) + (∑ k, (∑ i, Z.2 j i * P i k)^2))

theorem framePenalty_nonneg (P : Fin l → Col d) (Z : RawFrame d l r) :
    0 ≤ framePenalty P Z := by unfold framePenalty; positivity

theorem framePenalty_continuous :
    Continuous (fun p : (Fin l → Col d) × RawFrame d l r => framePenalty p.1 p.2) := by
  unfold framePenalty
  fun_prop

theorem raw_row_loss (Z : RawFrame d l r) (P : Fin l → Col d) (hN : 0 < N) (t : ℝ) :
    rowLoss (scaleFrame N Z.1) 0 t P = 1/(N*t^2) * ∑ j, ∑ i, (∑ k, Z.1 k j * P i k)^2 := by
  simp only [rowLoss,Pi.zero_apply,sub_zero,div_pow,← coord_energy,synthesis_coord]
  rw [sum_comm (f := fun j i => (∑ k, Z.1 k j * P i k)^2),mul_sum]
  apply sum_congr rfl
  intro i _
  rw [sum_div,mul_sum]
  apply sum_congr rfl
  intro j _
  have he : (∑ k, P i k * scaleFrame N Z.1 k j) =
      (√N)⁻¹ * (∑ k, Z.1 k j * P i k) := by
    rw [mul_sum]
    refine sum_congr rfl fun k _ => ?_
    change P i k * ((√N)⁻¹ * Z.1 k j) = _
    ring
  rw [he,mul_pow,inv_pow,sq_sqrt hN.le]
  simp only [div_eq_mul_inv,mul_inv]
  ring

theorem frameIntegrand_formula (Z : RawFrame d l r) (P : Fin l → Col d)
    (hN : 0 < N) (t : ℝ) :
    frameIntegrand (scaleFrame N Z.1) Z.2 N t P =
      exp (-(framePenalty P Z)/(N*t^2)) := by
  rw [frameIntegrand,raw_row_loss Z P hN,dualLoss_formula,framePenalty,sum_add_distrib]
  congr 1
  ring

theorem noise_penalty (P : Fin l → Col d) (r : ℕ) :
    Integrable (framePenalty P) (cubeNoise d l r) ∧
    (∫ U, framePenalty P U ∂cubeNoise d l r) ≤ 2*r*hsEnergy P := by
  let μ := cubeNoise d l r
  let X := fun (j : Fin r) (i : Fin l) (U : RawFrame d l r) => (∑ k, U.1 k j * P i k)^2
  let Y := fun (j : Fin r) (k : Fin d) (U : RawFrame d l r) => (∑ i, U.2 j i * P i k)^2
  have hx (j i) : Integrable (X j i) μ ∧ (∫ U, X j i U ∂μ) ≤ ∑ k, P i k ^ 2 :=
    noise_second (upper_noise j) (P i)
  have hy (j k) : Integrable (Y j k) μ ∧ (∫ U, Y j k U ∂μ) ≤ ∑ i, P i k ^ 2 :=
    noise_second (lower_noise j) (fun i => P i k)
  let F := fun j U => (∑ i, X j i U) + ∑ k, Y j k U
  have hi (j) : Integrable (F j) μ :=
    (integrable_finsetSum _ fun i _ => (hx j i).1).add
      (integrable_finsetSum _ fun k _ => (hy j k).1)
  have hu (j) : (∫ U, F j U ∂μ) ≤ 2*hsEnergy P := by
    unfold F
    rw [integral_add (integrable_finsetSum _ fun i _ => (hx j i).1)
        (integrable_finsetSum _ fun k _ => (hy j k).1),
      integral_finsetSum _ (fun i _ => (hx j i).1),integral_finsetSum _ (fun k _ => (hy j k).1),
      two_mul]
    apply add_le_add (sum_le_sum fun i _ => (hx j i).2)
    unfold hsEnergy
    rw [sum_comm (f := fun i k => P i k ^ 2)]
    exact sum_le_sum fun k _ => (hy j k).2
  refine ⟨integrable_finsetSum _ fun j _ => hi j,?_⟩
  change (∫ U, ∑ j, F j U ∂μ) ≤ _
  rw [integral_finsetSum _ (fun j _ => hi j)]
  apply (sum_le_sum fun j _ => hu j).trans
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact le_of_eq (by ring)

end TwoPoint
