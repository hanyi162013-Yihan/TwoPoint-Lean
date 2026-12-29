import TwoPoint.CrossPhase
import TwoPoint.MinorEvent

/-! Lemma 12.2, including arbitrary deterministic centers. -/
noncomputable section
open Real MeasureTheory Finset Filter
namespace TwoPoint
variable {B t : ℝ} {n r : ℕ}

theorem matrixPhase_integrable {X : Type*} [MeasurableSpace X] [TopologicalSpace X] [BorelSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {V : X → Fin r → Vec n} (hv : Continuous V) (t : ℝ) :
    Integrable (fun Z => ∫ x, cos (matrixPhase t Z (V x)) ∂μ) (gaussianColumns r n) := by
  have hi : Integrable (fun z : X × (Fin r → Vec n) => cos (matrixPhase t z.2 (V z.1)))
      (μ.prod (gaussianColumns r n)) := by
    apply cos_integrable
    unfold matrixPhase
    have := hv.measurable
    fun_prop
  exact hi.integral_prod_right

theorem rawWeight_eq (ν : EntryLaw B) (hn : 0 < (n:ℝ)) (D : Finset (Fin n))
    (V : Fin n → Vec r) (t : ℝ) :
    rawWeight ν n t (splitFrame D V) =
      ∫ P, exp (-(energy (crossColumns D P V)/t^2)) ∂LazyMatrix ν Dᶜ.card D.card := by
  unfold rawWeight frameWeight
  apply integral_congr_ae
  filter_upwards with P
  rw [frameIntegrand_formula (splitFrame D V) P hn,cross_penalty,neg_div,
    mul_div_mul_left _ _ hn.ne']

theorem Sample.frameImage_continuous (s : Sample B) (V : Fin s.n → Vec r) :
    Continuous (s.frameImage V) := by
  apply continuous_pi
  intro j
  exact s.continuous_op_apply continuous_id (continuous_const (y := frameColumn V j))

theorem comparison_integral (s : Sample B) (D : Finset (Fin s.n)) (V : Fin s.n → Vec r)
    (Q : Fin r → Vec s.n) (t : ℝ) :
    (∫ ω, exp (-(energy (s.frameImage V ω-Q)/t^2)) ∂s.μ) ≤
      rawWeight s.law s.N t (splitFrame D V) := by
  have h₁ : Continuous (fun ω => s.frameImage V ω - Q) := (s.frameImage_continuous V).sub (continuous_const (y := Q))
  have h₂ : Continuous (fun P => crossColumns D P V) :=
    continuous_pi fun j => crossAction_continuous D (frameColumn V j)
  rw [rawWeight_eq s.law s.positive,frame_fourier_integral h₁,frame_fourier_integral h₂]
  exact integral_mono (matrixPhase_integrable h₁ _) (matrixPhase_integrable h₂ _)
    (fun Z => compare_phase s D V Q Z t)

theorem lemma122 (s : Sample B) (D : Finset (Fin s.n)) (V : Fin s.n → Vec r)
    (Q : Fin r → Vec s.n) (ht : 0 < t) :
    s.μ.real {ω | energy (s.frameImage V ω-Q) ≤ t^2*s.N} ≤
      exp s.N * rawWeight s.law s.N t (splitFrame D V) := by
  let F := fun ω => exp (-(energy (s.frameImage V ω-Q)/t^2))
  have hi : Integrable F s.μ := by
    apply bounded_integrable
    · have := (s.frameImage_continuous V).measurable
      unfold F energy
      fun_prop
    intro ω
    exact ⟨(exp_pos _).le,exp_le_one_iff.mpr (neg_nonpos.mpr (by unfold energy; positivity))⟩
  have hh := mul_meas_ge_le_integral_of_nonneg (f := F)
    (Eventually.of_forall fun _ => (exp_pos _).le) hi (exp (-s.N))
  apply le_trans _ (mul_le_mul_of_nonneg_left (comparison_integral s D V Q t) (exp_pos _).le)
  apply le_of_mul_le_mul_left _ (exp_pos (-s.N))
  rw [← mul_assoc,← exp_add,neg_add_cancel,exp_zero,one_mul]
  apply le_trans _ hh
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro ω hω
  apply exp_le_exp.mpr
  exact neg_le_neg ((div_le_iff₀ (by positivity)).mpr (by rw [mul_comm]; exact hω))
end TwoPoint
