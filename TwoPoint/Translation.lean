import TwoPoint.Gaussian

/-! Second half of Lemma 11.1 and the small-ball extraction of
Theorem 11.2. The Poincaré and lower-tail inputs are stated explicitly. -/
noncomputable section
open MeasureTheory Real ProbabilityTheory Filter
open scoped RealInnerProductSpace
namespace TwoPoint

section
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem laplace_split {F : Ω → ℝ} (hF : Measurable F) {a M : ℝ} (ha : 0 < a)
    (hM : 0 ≤ M) :
    (∫ x, exp (-a * F x^2) ∂μ) ≤ exp (-a*M^2/4) + μ.real {x | F x < M/2} := by
  let S := {x | F x < M/2}
  have hs : MeasurableSet S := measurableSet_lt hF measurable_const
  have h1 : Integrable (S.indicator (1 : Ω → ℝ)) μ := (integrable_const _).indicator hs
  have h := integral_mono_of_nonneg (f := fun x => exp (-a*F x^2))
    (Eventually.of_forall fun x => (exp_pos _).le)
    ((integrable_const (exp (-a*M^2/4))).add h1) (by
      filter_upwards with x
      simp only [Pi.add_apply]
      by_cases h : x ∈ S
      · rw [Set.indicator_of_mem h,Pi.one_apply]
        exact (exp_le_one_iff.mpr (by nlinarith [mul_nonneg ha.le (sq_nonneg (F x))])).trans
          (le_add_of_nonneg_left (exp_pos _).le)
      · rw [Set.indicator_of_notMem h,add_zero]
        have hx : M/2 ≤ F x := le_of_not_gt h
        apply exp_le_exp.mpr
        have hsq : M^2/4 ≤ F x^2 := by nlinarith
        linarith [mul_le_mul_of_nonneg_left hsq ha.le])
  simp only [Pi.add_apply] at h
  rw [integral_add (integrable_const _) h1, integral_indicator_one hs,integral_const] at h
  simpa [S] using h

/-- A weight bounded below on an event gives the probability version
of the joint Laplace estimate, including projections of rank zero. -/
theorem joint_laplace {S : Set Ω} (hs : MeasurableSet S) {f : Ω → ℝ}
    (hf : Integrable f μ) (hf0 : ∀ x, 0 ≤ f x) {p c k M : ℝ}
    (h : ∀ x ∈ S, exp (-p-c*k/2) ≤ f x)
    (hL : (∫ x, f x ∂μ) ≤ exp (-c*k)*M) :
    μ.real S ≤ exp p * exp (-c*k/2)*M := by
  have he := setIntegral_mono_on
    (integrable_const (exp (-p-c*k/2))).integrableOn hf.integrableOn hs h
  have hl := he.trans ((setIntegral_le_integral hf (Eventually.of_forall hf0)).trans hL)
  rw [setIntegral_const,smul_eq_mul] at hl
  apply le_of_mul_le_mul_right _ (exp_pos (-p-c*k/2))
  apply hl.trans
  rw [← Real.exp_add, mul_right_comm _ M, ← Real.exp_add]
  exact le_of_eq (by congr 2; ring)
end

def transRate (a u : ℝ) := min (a/4) (1/(32*u^2))

theorem laplace_concentration {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {F : Ω → ℝ} (hF : Measurable F)
    {a M R u : ℝ} (ha : 0 < a) (hu : 0 < u) (hM : 0 ≤ M)
    (hvar : R - 4*u^2 ≤ M^2)
    (htail : μ.real {x | F x < M/2} ≤ exp (-(M^2)/(32*u^2))) :
    (∫ x, exp (-a*F x^2) ∂μ) ≤ 2*exp (1/8)*exp (-transRate a u*R) := by
  let q := transRate a u
  have hq : 0 ≤ q := by unfold q transRate; positivity
  have hq₁ : q ≤ a/4 := min_le_left _ _
  have hq₂ : q ≤ 1/(32*u^2) := min_le_right _ _
  have hq₃ : q*(32*u^2) ≤ 1 := (le_div_iff₀ (by positivity)).mp hq₂
  have h₁ : exp (-a*M^2/4) ≤ exp (-q*M^2) := exp_le_exp.mpr
    (by linarith [mul_le_mul_of_nonneg_right hq₁ (sq_nonneg M)])
  have h₂ : exp (-(M^2)/(32*u^2)) ≤ exp (-q*M^2) := by
    apply exp_le_exp.mpr
    rw [div_le_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_right hq₃ (sq_nonneg M)]
  apply (laplace_split hF ha hM).trans
  apply (add_le_add h₁ (htail.trans h₂)).trans
  rw [← two_mul,mul_assoc,← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply exp_le_exp.mpr
  change -q*M^2 ≤ 1/8 + -q*R
  linarith [mul_le_mul_of_nonneg_left hvar hq]

theorem gaussian_translation {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Fintype ι] (U : ι → E) (y : ι → ℝ) {a l b u k : ℝ} (ha : 0 < a)
    (hl : 0 < l) (hb : l ≤ b) (hu : b ≤ u) (hU : ∀ i, ‖U i‖^2 ≤ 4)
    (hhs : k/4 ≤ ∑ i, ‖U i‖^2)
    (F : E → ℝ) (hF : Measurable F)
    (heq : ∀ g, F g^2 = torSq (fun i => y i+b*⟪g,U i⟫))
    (hpos : ∀ g, 0 ≤ F g)
    (hpoincare : (∫ g, F g^2 ∂stdGaussian E) - (∫ g, F g ∂stdGaussian E)^2 ≤ 4*u^2)
    (htail : (stdGaussian E).real {g | F g < (∫ x, F x ∂stdGaussian E)/2} ≤
      exp (-((∫ g, F g ∂stdGaussian E)^2)/(32*u^2))) :
    (∫ g, exp (-a * F g^2) ∂stdGaussian E) ≤ 2*exp (1/8)*
      exp (-(transRate a u*torRate l)*(k+torSq y)) := by
  have h := gaussian_energy U y hl hb hU hhs
  simp_rw [heq] at hpoincare
  rw [show -(transRate a u*torRate l)*(k+torSq y) =
    -transRate a u*(torRate l*(k+torSq y)) by ring]
  exact laplace_concentration (R := torRate l*(k+torSq y)) hF ha ((hl.trans_le hb).trans_le hu)
    (integral_nonneg hpos) (by linarith) htail

end TwoPoint
