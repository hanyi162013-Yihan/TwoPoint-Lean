import TwoPoint.Annulus
import TwoPoint.Decoupling

/-! Symmetrization and the common-dilation characteristic function
bound in (3.5) and (11.1). -/
noncomputable section
open Real MeasureTheory Finset Filter
open scoped ComplexConjugate
namespace TwoPoint
variable {B : ℝ} {ι : Type*} [Fintype ι]

theorem wave_integrable {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {f : X → ℝ} (hf : Measurable f) :
    Integrable (fun x => wave (f x)) μ := by
  apply (integrable_const (1:ℝ)).mono' (by unfold wave; fun_prop)
  exact Eventually.of_forall fun x => (wave_norm _).le

namespace EntryLaw
variable (ν : EntryLaw B)

def ψ (t : ℝ) := ∫ x, wave (2*π*t*x) ∂ν.μ
def lazyChar (q t : ℝ) := 1-q+q*‖ν.ψ t‖^2

theorem psi_bound (t : ℝ) : ‖ν.ψ t‖ ≤ 1 := by
  apply (norm_integral_le_integral_norm _).trans
  simp [wave_norm]

theorem cosine_copy (t : ℝ) :
    ‖ν.ψ t‖^2 = ∫ z, cos (2*π*(|z.1-z.2| *t)) ∂ν.copies := by
  have h : ((‖ν.ψ t‖^2:ℝ):ℂ) =
      ∫ z, wave (2*π*t*(z.1-z.2)) ∂ν.copies := by
    unfold ψ
    rw [copy_identity]
    simp_rw [wave_sub,← mul_sub]
  have hi : Integrable (fun z : ℝ × ℝ => wave (2*π*t*(z.1-z.2))) ν.copies :=
    wave_integrable (by fun_prop)
  have he := integral_re hi
  rw [← h] at he
  have hw : ∀ x : ℝ, RCLike.re (wave x) = cos x := fun x => Complex.exp_ofReal_mul_I_re _
  simp only [hw] at he
  apply he.symm.trans
  apply integral_congr_ae
  filter_upwards with z
  rw [mul_comm |z.1-z.2|,← mul_assoc]
  rcases le_total 0 (z.1-z.2) with hz|hz
  · rw [abs_of_nonneg hz]
  · rw [abs_of_nonpos hz,mul_neg,cos_neg]

def loss (t : ℝ) (z : ℝ × ℝ) := 1-cos (2*π*(|z.1-z.2| *t))

theorem loss_integrable (t : ℝ) : Integrable (loss t) ν.copies := by
  have hc : Integrable (fun z : ℝ × ℝ => cos (2*π*(|z.1-z.2| *t))) ν.copies := by
    apply (integrable_const (1:ℝ)).mono' (by fun_prop)
    exact Eventually.of_forall fun _ => by rw [Real.norm_eq_abs]; exact abs_cos_le_one _
  exact (integrable_const _).sub hc

theorem loss_eq (t : ℝ) : (∫ z, loss t z ∂ν.copies) = 1-‖ν.ψ t‖^2 := by
  have hc : Integrable (fun z : ℝ × ℝ => cos (2*π*(|z.1-z.2| *t))) ν.copies := by
    apply (integrable_const (1:ℝ)).mono' (by fun_prop)
    exact Eventually.of_forall fun _ => by rw [Real.norm_eq_abs]; exact abs_cos_le_one _
  unfold loss
  rw [integral_sub (integrable_const _) hc,integral_const,probReal_univ,one_smul,cosine_copy]

theorem lazy_bound {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1) (t : ℝ) :
    0 ≤ ν.lazyChar q t ∧ ν.lazyChar q t ≤ 1 := by
  unfold lazyChar
  exact ⟨add_nonneg (sub_nonneg.mpr hq') (by positivity),by
    have h : ‖ν.ψ t‖^2 ≤ 1 := by nlinarith [ν.psi_bound t,norm_nonneg (ν.ψ t)]
    nlinarith⟩

theorem joint_loss (u : ι → ℝ) {L : ℝ} (hL : 0 ≤ L)
    (h : ∀ b : ℝ, 1/2 ≤ b → b ≤ 2*upperScale B → L ≤ torSq (fun i => b*u i)) :
    4*smallConst B*L ≤ ∑ i, (1-‖ν.ψ (u i)‖^2) := by
  let F := fun z => ∑ i, loss (u i) z
  have hf : Integrable F ν.copies := integrable_finsetSum _ (fun i _ => ν.loss_integrable _)
  have h0 : 0 ≤ᵐ[ν.copies] F := Eventually.of_forall fun z =>
    sum_nonneg fun _ _ => sub_nonneg.mpr (cos_le_one _)
  have hmain : ∀ z ∈ dilationSet B, 8*L ≤ F z := by
    intro z hz
    apply (mul_le_mul_of_nonneg_left (h _ hz.1 hz.2) (by norm_num : (0:ℝ) ≤ 8)).trans
    rw [torSq,mul_sum]
    exact sum_le_sum fun _ _ => (tor_cos _).1
  have he := setIntegral_mono_on (μ := ν.copies) (integrableOn_const (measure_ne_top _ _))
    hf.integrableOn (dilation_measurable B) hmain
  rw [setIntegral_const,smul_eq_mul] at he
  have he' := he.trans (setIntegral_le_integral hf h0)
  unfold F at he'
  rw [integral_finsetSum _ (fun i _ => ν.loss_integrable _)] at he'
  simp_rw [ν.loss_eq] at he'
  apply le_trans _ he'
  linarith [mul_le_mul_of_nonneg_right ν.dilation_mass hL]

theorem lazy_product (u : ι → ℝ) {L q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1)
    (hL : 0 ≤ L) (h : ∀ b : ℝ, 1/2 ≤ b → b ≤ 2*upperScale B →
      L ≤ torSq (fun i => b*u i)) :
    (∏ i, ν.lazyChar q (u i)) ≤ exp (-(4*q*smallConst B)*L) := by
  apply (majorant_product (u := fun i => q*(1-‖ν.ψ (u i)‖^2))
    (fun i => (ν.lazy_bound hq hq' (u i)).1) (fun i => by unfold lazyChar; linarith)).trans
  rw [← mul_sum]
  exact exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_left (ν.joint_loss u hL h) hq])

theorem vector_psi (u : ι → ℝ) :
    (∫ ω, wave (2*π*rowForm u ω) ∂iid ν ι) = ∏ i, ν.ψ (u i) := by
  let f := fun i (x : ℝ) => wave (2*π*u i*x)
  have he : ∀ ω, wave (2*π*rowForm u ω) = ∏ i, f i (ω i) := by
    intro ω
    simp only [rowForm,mul_sum,← mul_assoc,f,wave,Complex.ofReal_sum,
      sum_mul,Complex.exp_sum]
  simp_rw [he]
  exact integral_fintype_prod_eq_prod f

theorem vector_decay (u : ι → ℝ) {L : ℝ} (hL : 0 ≤ L)
    (h : ∀ b : ℝ, 1/2 ≤ b → b ≤ 2*upperScale B → L ≤ torSq (fun i => b*u i)) :
    ‖∫ ω, wave (2*π*rowForm u ω) ∂iid ν ι‖ ≤ exp (-smallConst B*L) := by
  rw [vector_psi,norm_prod]
  apply le_trans _ (show (∏ i, ν.lazyChar (1/4) (u i)) ≤ _ by
    simpa using ν.lazy_product u (q := 1/4) (by norm_num) (by norm_num) hL h)
  exact prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ =>
    (lazy_majorant (norm_nonneg _) (ν.psi_bound (u i))).1
end EntryLaw
end TwoPoint
