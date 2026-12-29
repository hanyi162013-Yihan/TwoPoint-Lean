import TwoPoint.Exchange

/-! A coordinate model for the mask and two independent copies in §3.
All three marginal product distributions and the law of Z are actual
pushforwards of this single probability space. -/
noncomputable section
open MeasureTheory Real Finset
namespace TwoPoint
variable {B q : ℝ} {n : ℕ}

def maskLaw (q : ℝ) := ENNReal.ofReal (1-q) • Measure.dirac false +
  ENNReal.ofReal q • Measure.dirac true

theorem mask_probability (hq : 0 ≤ q) (hq' : q ≤ 1) :
    IsProbabilityMeasure (maskLaw q) := by
  constructor
  simp only [maskLaw,Measure.add_apply,Measure.smul_apply,smul_eq_mul,measure_univ,mul_one,
    ← ENNReal.ofReal_add (sub_nonneg.mpr hq') hq,sub_add_cancel,ENNReal.ofReal_one]

abbrev Triple := Bool × ℝ × ℝ
abbrev Masks (n : ℕ) := Fin n → Triple
def masked (z : Triple) := if z.1 then z.2.1-z.2.2 else 0
def maskSet (ω : Masks n) := univ.filter fun i => (ω i).1 = true
def forcing (ω : Masks n) : Vec n := WithLp.toLp 2 (fun i => masked (ω i))

theorem masked_measurable : Measurable masked := by
  unfold masked
  exact Measurable.ite (measurableSet_eq_fun measurable_fst measurable_const)
    (by fun_prop) measurable_const

theorem forcing_measurable (n : ℕ) : Measurable (forcing (n := n)) :=
  (PiLp.continuous_toLp 2 (fun _ : Fin n => ℝ)).measurable.comp
    (show Measurable (fun ω : Masks n => fun i => masked (ω i)) from
      Measurable.of_eval fun i => masked_measurable.comp (measurable_pi_apply i))

namespace EntryLaw
variable (ν : EntryLaw B)
abbrev tripleLaw (q : ℝ) := (maskLaw q).prod ν.copies
abbrev auxiliary (q : ℝ) (n : ℕ) := Measure.pi (fun _ : Fin n => ν.tripleLaw q)

theorem mask_pushforward : MeasurePreserving masked (ν.tripleLaw q) (ν.lazyLaw q) := by
  refine ⟨masked_measurable,?_⟩
  unfold tripleLaw maskLaw
  rw [Measure.add_prod,Measure.prod_smul_left,Measure.prod_smul_left,Measure.dirac_prod,
    Measure.dirac_prod,Measure.map_add _ _ masked_measurable,
    Measure.map_smul _ masked_measurable.aemeasurable,
    Measure.map_smul _ masked_measurable.aemeasurable,
    Measure.map_map masked_measurable (by fun_prop),Measure.map_map masked_measurable (by fun_prop)]
  change ENNReal.ofReal (1-q) • ν.copies.map (fun _ => (0:ℝ)) +
    ENNReal.ofReal q • ν.difference = _
  rw [Measure.map_const,measure_univ,one_smul]
  rfl

variable [IsProbabilityMeasure (maskLaw q)]

theorem mask_marginal (n : ℕ) : MeasurePreserving
    (fun ω : Masks n => fun i => (ω i).1)
    (ν.auxiliary q n) (Measure.pi (fun _ : Fin n => maskLaw q)) :=
  measurePreserving_pi _ _ (f := fun _ => Prod.fst) fun _ => measurePreserving_fst

theorem first_marginal (n : ℕ) : MeasurePreserving
    (fun ω : Masks n => fun i => (ω i).2.1) (ν.auxiliary q n) (iid ν (Fin n)) :=
  measurePreserving_pi _ _ (f := fun _ (z : Triple) => z.2.1)
    fun _ => measurePreserving_fst.comp measurePreserving_snd

theorem second_marginal (n : ℕ) : MeasurePreserving
    (fun ω : Masks n => fun i => (ω i).2.2) (ν.auxiliary q n) (iid ν (Fin n)) :=
  measurePreserving_pi _ _ (f := fun _ (z : Triple) => z.2.2)
    fun _ => measurePreserving_snd.comp measurePreserving_snd

omit [IsProbabilityMeasure (maskLaw q)] in
theorem forcing_marginal [IsProbabilityMeasure (ν.lazyLaw q)] (n : ℕ) : MeasurePreserving
    (fun ω : Masks n => fun i => forcing ω i) (ν.auxiliary q n) (productLaw (ν.lazyLaw q) (Fin n)) :=
  measurePreserving_pi _ _ (f := fun _ => masked) fun _ => ν.mask_pushforward
end EntryLaw
end TwoPoint
