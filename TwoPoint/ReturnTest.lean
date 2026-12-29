import TwoPoint.TorusModes
import TwoPoint.GaussianDeficit
import TwoPoint.MixPhase

/-! Tensorized Gaussian lattice test for Lemma 12.3. -/
noncomputable section
open Real Finset MeasureTheory ProbabilityTheory Filter
open scoped RealInnerProductSpace
namespace TwoPoint
variable {a ε D : ℝ} {d r : ℕ}

theorem tor_laplace_small (ha : 0 < a) (he : 0 < ε) :
    ∃ D : ℝ, 0 < D ∧ ∀ {r : ℕ} (v : Vec r), a ≤ ‖v‖ →
      (∫ g, exp (-D * tor ⟪g,v⟫^2) ∂stdGaussian (Vec r)) ≤ ε := by
  obtain ⟨m,hm⟩ := exists_nat_gt (max (1/a^2) (9/ε))
  have hm₁ := (le_max_left _ _).trans hm.le
  have hm₂ := (le_max_right _ _).trans hm.le
  have hp : 0 < (m:ℝ) := lt_of_lt_of_le (by positivity) hm₁
  let u := 1/(2*π*m*m)
  have hu : 0 < u := by unfold u; positivity
  let D := m/u^2
  have hD : 0 < D := by unfold D; positivity
  refine ⟨D,hD,?_⟩
  intro r v hv
  have h₁ : 1 ≤ (m:ℝ)*‖v‖^2 := ((div_le_iff₀ (by positivity)).mp hm₁).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha.le hv 2) hp.le)
  have h₂ := gaussian_tor_small v hp h₁ (u := u) (by unfold u; field_simp; exact le_rfl)
  have h₃ : exp (-(m:ℝ)) ≤ 1/m := by
    rw [exp_neg,← one_div]
    exact one_div_le_one_div_of_le hp (by linarith [add_one_le_exp (m:ℝ)])
  have hm' : Measurable tor := tor_lipschitz.continuous.measurable
  apply (laplace_split (μ := stdGaussian (Vec r)) (F := fun g => tor ⟪g,v⟫)
    (by fun_prop) hD (M := 2*u) (by positivity)).trans
  rw [show -D*(2*u)^2/4 = -(m:ℝ) by unfold D; field_simp; ring,
    show 2*u/2 = u by ring]
  apply (add_le_add h₃ h₂).trans
  rw [← add_div,div_le_iff₀ hp]
  linarith [(div_le_iff₀ he).mp hm₂]

def returnLoss (v : Vec r) (G : Fin d → Vec r) := torSq (fun i => ⟪G i,v⟫)

theorem returnLoss_continuous (v : Vec r) : Continuous (returnLoss (d := d) v) :=
  (torSq_continuous _).comp (show Continuous (fun G : Fin d → Vec r =>
    fun i => ⟪G i,v⟫) by fun_prop)

set_option maxHeartbeats 600000 in
theorem fixed_return (ha : 0 < a) (A : ℝ) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ {r d : ℕ} (v : Vec r), a ≤ ‖v‖ →
      (gaussianColumns d r).real {G | returnLoss v G ≤ τ*d} ≤ err A d := by
  obtain ⟨D,hD,h⟩ := tor_laplace_small ha (exp_pos (-(A+1)))
  refine ⟨1/D,by positivity,?_⟩
  intro r d v hv
  let μ := gaussianColumns d r
  let F := fun G : Fin d → Vec r => exp (-D*returnLoss v G)
  have hi : Integrable F μ := torWeight_integrable (μ := μ) (f := fun (G : Fin d → Vec r) i => ⟪G i,v⟫)
    (by fun_prop) hD
  have hsum : (∫ G, F G ∂μ) ≤ exp (-(A+1))^d := by
    have he (G : Fin d → Vec r) : F G = ∏ i, exp (-D*tor ⟪G i,v⟫^2) := by
      unfold F returnLoss torSq
      rw [Finset.mul_sum,exp_sum]
    simp_rw [he]
    exact row_product (l := d) (stdGaussian (Vec r)) (fun _ g => exp (-D*tor ⟪g,v⟫^2))
      (fun _ _ => (exp_pos _).le) (fun _ => h v hv)
  apply le_of_mul_le_mul_left _ (exp_pos (-(d:ℝ)))
  apply (mul_le_mul_of_nonneg_left (measureReal_mono
    (s₁ := {G | returnLoss v G ≤ 1/D*d}) (s₂ := {G | exp (-(d:ℝ)) ≤ F G}) (by
      intro G hG
      change returnLoss v G ≤ 1/D*d at hG
      change exp (-(d:ℝ)) ≤ exp (-D*returnLoss v G)
      apply exp_le_exp.mpr
      have := mul_le_mul_of_nonneg_left hG hD.le
      rw [← mul_assoc,mul_one_div_cancel hD.ne'] at this
      linarith) (measure_ne_top μ _)) (exp_pos _).le).trans
  refine (mul_meas_ge_le_integral_of_nonneg (f := F) (Eventually.of_forall fun _ => (exp_pos _).le)
    hi _).trans (hsum.trans ?_)
  rw [← exp_nat_mul,err,← exp_add]
  exact le_of_eq (by congr 1; ring)
end TwoPoint
