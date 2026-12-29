import TwoPoint.Dilation

/-! The actual law of an independently masked difference. -/
noncomputable section
open MeasureTheory Real Finset Filter
namespace TwoPoint

abbrev productLaw (μ : Measure ℝ) (ι : Type*) [Fintype ι] :=
  Measure.pi (fun _ : ι => μ)

def TorusBound (μ : Measure ℝ) (B c : ℝ) :=
  ∀ {n : ℕ} (u : Fin n → ℝ) {L : ℝ}, 0 ≤ L →
    (∀ b : ℝ, 1/2 ≤ b → b ≤ 2*upperScale B → L ≤ torSq (fun i => b*u i)) →
    ‖∫ ω, wave (2*π*rowForm u ω) ∂productLaw μ (Fin n)‖ ≤ exp (-c*L)

namespace EntryLaw
variable {B : ℝ} (ν : EntryLaw B)

def difference := ν.copies.map (fun z => z.1-z.2)
instance : IsProbabilityMeasure ν.difference := by
  constructor
  unfold difference
  rw [Measure.map_apply (by fun_prop) MeasurableSet.univ,Set.preimage_univ,measure_univ]

def lazyLaw (q : ℝ) := ENNReal.ofReal (1-q) • Measure.dirac (0:ℝ) +
  ENNReal.ofReal q • ν.difference

theorem lazy_probability {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1) :
    IsProbabilityMeasure (ν.lazyLaw q) := by
  constructor
  simp only [lazyLaw,Measure.add_apply,Measure.smul_apply,smul_eq_mul,measure_univ,mul_one,
    ← ENNReal.ofReal_add (sub_nonneg.mpr hq') hq,sub_add_cancel,ENNReal.ofReal_one]

theorem difference_char (t : ℝ) :
    (∫ x, wave (2*π*t*x) ∂ν.difference) = ((‖ν.ψ t‖^2 : ℝ):ℂ) := by
  unfold difference ψ
  rw [integral_map (by fun_prop) (by unfold wave; fun_prop),copy_identity]
  simp_rw [wave_sub,← mul_sub]

theorem lazy_char {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1) (t : ℝ) :
    (∫ x, wave (2*π*t*x) ∂ν.lazyLaw q) = (ν.lazyChar q t : ℂ) := by
  have hμ : Measurable (fun x : ℝ => 2*π*t*x) := by fun_prop
  unfold lazyLaw
  rw [integral_add_measure ((wave_integrable hμ).smul_measure ENNReal.ofReal_ne_top)
    ((wave_integrable hμ).smul_measure ENNReal.ofReal_ne_top),integral_smul_measure,
    integral_smul_measure,integral_dirac,difference_char,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hq'),ENNReal.toReal_ofReal hq]
  simp [lazyChar,wave,Complex.real_smul]

theorem direct_torus : TorusBound ν.μ B (smallConst B) :=
  by intro n u L hL h; exact ν.vector_decay u hL h

theorem lazy_torus {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1) :
    TorusBound (ν.lazyLaw q) B (4*q*smallConst B) := by
  intro n u L hL h
  let f := fun i (x : ℝ) => wave (2*π*u i*x)
  have he : ∀ ω, wave (2*π*rowForm u ω) = ∏ i, f i (ω i) := by
    intro ω
    simp only [rowForm,mul_sum,← mul_assoc,f,wave,Complex.ofReal_sum,
      sum_mul,Complex.exp_sum]
  let := ν.lazy_probability hq hq'
  simp_rw [he]
  unfold productLaw
  rw [integral_fintype_prod_eq_prod f,norm_prod]
  apply le_trans _ (ν.lazy_product u hq hq' hL h)
  apply prod_le_prod₀ (fun _ _ => norm_nonneg _)
  intro i _
  unfold f
  rw [ν.lazy_char hq hq',Complex.norm_real,Real.norm_of_nonneg (ν.lazy_bound hq hq' _).1]
end EntryLaw
end TwoPoint
