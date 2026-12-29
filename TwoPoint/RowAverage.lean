import TwoPoint.ExceptionalMass
import TwoPoint.LargeDiagonal

/-! Markov's inequality at the average over rows. -/
noncomputable section
open Real MeasureTheory Finset Filter
namespace TwoPoint
variable {B K r δ a v : ℝ} {J : ℕ}

theorem row_markov {n : ℕ} (hn : 0 < n) {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (F : Fin n → Ω → ℝ)
    {A L : ℝ} (ha : 0 < A) (hi : ∀ j, Integrable (F j) μ)
    (hp : ∀ j ω, 0 ≤ F j ω) (hl : ∀ j, ∫ ω, F j ω ∂μ ≤ L)
    {E : Set Ω} (he : ∀ ω ∈ E, (n:ℝ)*A ≤ ∑ j, F j ω) :
    μ.real E ≤ L/A := by
  have hn' : 0 < (n:ℝ) := by positivity
  let G := fun ω => ∑ j, F j ω
  have hg : Integrable G μ := integrable_finsetSum _ fun j _ => hi j
  have hu := mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun ω => sum_nonneg fun j _ => hp j ω) hg ((n:ℝ)*A)
  have hm : μ.real E ≤ μ.real {ω | (n:ℝ)*A ≤ G ω} :=
    measureReal_mono (fun ω hw => he ω hw) (measure_ne_top _ _)
  have hh : ∫ ω, G ω ∂μ ≤ (n:ℝ)*L := by
    unfold G
    rw [integral_finsetSum _ fun j _ => hi j]
    simpa using sum_le_sum (s := univ) fun j _ => hl j
  rw [le_div_iff₀ ha]
  apply le_of_mul_le_mul_left _ hn'
  rw [mul_comm (μ.real E),← mul_assoc]
  exact (mul_le_mul_of_nonneg_left hm (mul_pos hn' ha).le).trans (hu.trans hh)

namespace Sample
variable (s : Sample B) (x : ℝ)
def rowMass (j : Fin s.n) (hj : 0 < (keep j).card) (a v : ℝ) (J : ℕ) :=
  exceptionalMass s.μ (fun k => s.badRow x j hj 4 a (stepHeight v k)) J

theorem row_mass_bound (j : Fin s.n) (hj : 0 < (keep j).card)
    (ha : 0 < a) (hv : 1 ≤ v) (hv' : 4/a ≤ v) (hc : 4/rowRate B 4 a ≤ v)
    (hJ : stepHeight v J ≤ 2*s.N) :
    ∫ ω, s.rowMass x j hj a v J ω ∂s.μ ≤ 12*err (rowRate B 4 a) v := by
  have hv₀ : 0 < v := by linarith
  apply exceptionalMass_integral _ _ _ (rowRate_pos B (by norm_num) ha) hv₀ hc
  intro k hk
  exact s.row_error_tail x j hj (by norm_num) ha (hv.trans (step_ge hv₀ k))
    (hv'.trans (step_ge hv₀ k)) ((step_mono hv₀ hk).trans hJ)

theorem row_residual (P : Interior K r δ a) (ω : s.Ω)
    (j : Fin s.n) (hj : 0 < (keep j).card) (hv : 0 < v)
    (hJ : s.N ≤ stepHeight v J) (hp : s.past ω x r v J) :
    ‖s.diagGreen ω x v j + (spectralPoint s.N x v + s.stieltjes ω x v)⁻¹‖ ≤
      δ/2 + (3/r) * s.rowMass x j hj a v J ω := by
  have hr := P.radius
  have hz := (s.past_bounds ω x P hv hJ hp).2
  rcases le_or_gt ‖s.rowError ω x j hj v‖ a with h|h
  · rw [s.diag_identity ω x j hj hv]
    have hn : 0 ≤ s.rowMass x j hj a v J ω := exceptionalMass_nonneg _ _ _ _
    exact ((schur_stability hr hz h P.reserve).trans P.stability).trans
      (le_add_of_nonneg_right (mul_nonneg (by positivity) hn))
  · obtain ⟨k,hk,he,hd⟩ := s.large_row ω x j hj P hv hJ hp h
    have hu : 2^k ≤ s.rowMass x j hj a v J ω :=
      exceptionalMass_lower _ (fun k => s.badRow x j hj 4 a (stepHeight v k)) _ hk he
    apply (norm_add_le _ _).trans
    rw [norm_inv,← one_div]
    apply (add_le_add le_rfl (one_div_le_one_div_of_le hr hz)).trans
    apply le_trans _ (le_add_of_nonneg_left (half_pos P.error).le)
    rw [div_mul_eq_mul_div,← le_sub_iff_add_le,← sub_div,le_div_iff₀ hr]
    linarith [show (1:ℝ) ≤ 2^k from one_le_pow₀ (by norm_num)]
end Sample
end TwoPoint
