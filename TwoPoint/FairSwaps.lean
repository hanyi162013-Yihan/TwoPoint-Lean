import TwoPoint.ColumnPhase
/-! §3.2. Independently swapping each of two iid entries preserves
their joint law. Averaging the resulting signs leaves a product of
cosines, even at atoms and at equal entries. -/
noncomputable section
open MeasureTheory Real Finset Filter
open scoped RealInnerProductSpace
namespace TwoPoint.Uniform
variable {n : ℕ} {B : ℝ}

def swapColumns (j : Bits n) (z : Col n × Col n) :=
  (mix j z,mix (opposite j) z)

theorem swap_preserves (ν : EntryLaw B) (j : Bits n) :
    MeasurePreserving (swapColumns j) (ν.twins n) (ν.twins n) := by
  let f := fun i (z : ℝ × ℝ) => if j i then z.swap else z
  have hf (i) : MeasurePreserving (f i) ν.copies ν.copies := by
    cases h : j i
    · simp only [f,h,Bool.false_eq_true,ite_false]
      exact MeasurePreserving.id ν.copies
    · simp only [f,h,ite_true]
      exact ⟨measurable_swap,Measure.prod_swap⟩
  have he := measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin n)
    (fun _ => ν.μ) (fun _ => ν.μ)
  have hh := he.comp ((measurePreserving_pi _ _ hf).comp he.symm)
  convert hh using 1
  ext z i
  · change (if j i then z.2 i else z.1 i) = (f i (z.1 i,z.2 i)).1
    cases h : j i <;> simp [f,h]
  · change (if opposite j i then z.2 i else z.1 i) = (f i (z.1 i,z.2 i)).2
    cases h : j i <;> simp [f,h,opposite]

def flipSign (j : Bool) (x : ℝ) := if j then -x else x

theorem fair_wave (t : ℝ) :
    (∫ j, wave (flipSign j t) ∂maskLaw (1/2)) = (cos t : ℂ) := by
  have hm : Measurable (fun j => flipSign j t) := measurable_of_finite _
  rw [maskLaw,integral_add_measure ((wave_integrable hm).smul_measure ENNReal.ofReal_ne_top)
    ((wave_integrable hm).smul_measure ENNReal.ofReal_ne_top),integral_smul_measure,
    integral_smul_measure,integral_dirac,integral_dirac,
    ENNReal.toReal_ofReal (by norm_num),ENNReal.toReal_ofReal (by norm_num)]
  simp only [flipSign,ite_false,ite_true,Bool.false_eq_true,wave,Complex.real_smul,
    Complex.ofReal_cos,Complex.cos,Complex.ofReal_neg,Complex.ofReal_sub,Complex.ofReal_div,
    Complex.ofReal_one,Complex.ofReal_ofNat]
  rw [neg_mul]
  ring

theorem fair_average (d : Fin n → ℝ) :
    (∫ j : Bits n, cos (∑ i, flipSign (j i) (d i)) ∂EntryLaw.bitLaw (1/2) n) =
      ∏ i, cos (d i) := by
  have : IsProbabilityMeasure (maskLaw (1/2)) := mask_probability (by norm_num) (by norm_num)
  have hm : Measurable (fun j : Bits n => ∑ i, flipSign (j i) (d i)) := measurable_of_finite _
  rw [cos_average hm]
  let f := fun i j => wave (flipSign j (d i))
  have he (j : Bits n) : wave (∑ i, flipSign (j i) (d i)) = ∏ i, f i (j i) := by
    simp only [f,wave,Complex.ofReal_sum,sum_mul,Complex.exp_sum]
  simp_rw [he]
  rw [EntryLaw.bitLaw,integral_fintype_prod_eq_prod f]
  simp only [f,fair_wave,← Complex.ofReal_prod,Complex.ofReal_re]

def diffSum (z : Col n × Col n) := column z.1+column z.2
def mismatch (z : Col n × Col n) (i : Fin n) := z.1 i-z.2 i

theorem swap_sum (j : Bits n) (z : Col n × Col n) :
    diffSum (swapColumns j z) = diffSum z := by
  ext i
  cases h : j i <;> simp [diffSum,swapColumns,column,mix,opposite,h,add_comm]

theorem swap_difference (j : Bits n) (z : Col n × Col n) (i : Fin n) :
    mismatch (swapColumns j z) i = flipSign (j i) (mismatch z i) := by
  cases h : j i <;> simp [mismatch,swapColumns,mix,opposite,h,flipSign]
end TwoPoint.Uniform
