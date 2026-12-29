import TwoPoint.AveragePhase

/-! The pointwise estimate before integration in Lemma 3.3. All error
terms are retained explicitly, including the bad auxiliary set. -/
noncomputable section
open MeasureTheory Real Filter
open scoped RealInnerProductSpace
namespace TwoPoint
variable {B q K C c : ℝ} {n : ℕ} {p : Tolerances}

def columnRate (B : ℝ) (p : Tolerances) := smallConst B*(p.γ*p.ρ)^2
theorem columnRate_pos (B : ℝ) (p : Tolerances) : 0 < columnRate B p := by
  have := (smallConst_bounds B).1
  have := p.positive.2.2.1
  have := p.positive.2.1
  unfold columnRate
  positivity

def damping (d : ℝ) (R : Operator n) (v : Vec n) := exp (-d*‖R v‖^2)

theorem damping_measurable (d : ℝ) (R : Operator n) : Measurable (damping d R) :=
  (measurable_const.mul (R.continuous_of_finiteDimensional.measurable.norm.pow_const 2)).exp

theorem damping_bounds {d : ℝ} (hd : 0 ≤ d) (R : Operator n) (v : Vec n) :
    0 ≤ damping d R v ∧ damping d R v ≤ 1 :=
  ⟨(exp_pos _).le,exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hd)
    (sq_nonneg _))⟩

def kernelF (ν : EntryLaw B) (q d : ℝ) (R : Operator n) :=
  ∫ x, damping d R (column x) ∂productLaw (ν.lazyLaw q) (Fin n)

theorem kernel_nonneg (ν : EntryLaw B) (q d : ℝ) (R : Operator n) :
    0 ≤ kernelF ν q d R := integral_nonneg fun _ => (exp_pos _).le

theorem kernel_integral (ν : EntryLaw B) (hq : 0 ≤ q) (hq' : q ≤ 1) (d : ℝ) (R : Operator n) :
    (∫ z, damping d R (forcing (assemble z)) ∂ν.splitLaw q n) = kernelF ν q d R := by
  let := mask_probability hq hq'
  let := ν.lazy_probability hq hq'
  have h := (ν.forcing_marginal (q := q) n).comp (ν.assemble_law n)
  have hc : Measurable (column (n := n)) := (PiLp.continuous_toLp 2 (fun _ => ℝ)).measurable
  exact push_integral h ((damping_measurable d R).comp hc).stronglyMeasurable

theorem integrate_exception {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {f g : X → ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    (hf' : ∀ x, f x ≤ 1) (hg' : ∀ x, 0 ≤ g x)
    {E : Set X} {a b : ℝ} (ha : 0 ≤ a) (hb : μ.real E ≤ b)
    (h : ∀ x ∉ E, f x ≤ g x+a) :
    (∫ x, f x ∂μ) ≤ (∫ x, g x ∂μ)+a+b := by
  let D := toMeasurable μ E
  have hm : MeasurableSet D := measurableSet_toMeasurable μ E
  have hc : Integrable (fun _ => a) μ := integrable_const _
  have hi : Integrable (D.indicator (1 : X → ℝ)) μ := (integrable_const (1:ℝ)).indicator hm
  apply (integral_mono hf ((hg.add hc).add hi) ?_).trans
  · rw [integral_add' (hg.add hc) hi,integral_add' hg hc,integral_indicator_one hm,
      integral_const,probReal_univ,one_smul]
    apply add_le_add le_rfl
    rw [Measure.real_def,show D = toMeasurable μ E from rfl,measure_toMeasurable]
    exact hb
  · intro x
    simp only [Pi.add_apply]
    by_cases hx : x ∈ D
    · rw [Set.indicator_of_mem hx,Pi.one_apply]
      exact (hf' x).trans (le_add_of_nonneg_left (add_nonneg (hg' x) ha))
    · rw [Set.indicator_of_notMem hx,add_zero]
      exact h x (fun he => hx (subset_toMeasurable μ E he))

namespace Sample
variable (s : Sample B) (ω : s.Ω)
def admissiblePhase (p : Tolerances) (K q : ℝ) (R : Operator s.n) :=
  ∀ y, s.auxGood ω p K q y → ∃ L : Submodule ℝ (Vec s.n), Regular p L ∧
    R (forcing y) ∈ L ∧ 4*upperScale B*‖R (forcing y)‖ ≤ exp (p.b*s.N)

theorem modulus_bound (hg : s.goodMinor p K q C c ω)
    (hq : 0 < q) (hq' : q ≤ 1) (hμ : q ≤ p.μ)
    {R : Operator s.n} (hr : s.admissiblePhase ω p K q R) :
    (∫ z, modulus s.law R z ∂s.law.splitLaw q s.n) ≤
      kernelF s.law q (columnRate B p) R + err (flatRate p (smallConst B)) s.N + C*err c s.N := by
  let := mask_probability hq.le hq'
  let E := {y | ¬ s.auxGood ω p K q y}
  have hp := (preimage_prob (s.law.assemble_law (q := q) s.n) E (measure_ne_top _ _)).trans hg.2
  let g := fun z : Split s.n => damping (columnRate B p) R (forcing (assemble z))
  have hm : Measurable g := (damping_measurable _ _).comp
    ((forcing_measurable _).comp (s.law.assemble_law (q := q) s.n).measurable)
  have hgb : ∀ z, 0 ≤ g z ∧ g z ≤ 1 := fun _ => damping_bounds (columnRate_pos _ _).le _ _
  rw [← kernel_integral _ hq.le hq']
  apply integrate_exception (modulus_integrable _ _) (bounded_integrable hm.stronglyMeasurable hgb)
    (fun z => (innerChar_bound _ _ _ _).2) (fun z => (hgb z).1) (err_pos _ _).le hp
  intro z hz
  have hy : s.auxGood ω p K q (assemble z) := not_not.mp hz
  obtain ⟨L,hL,hz',ht⟩ := hr _ hy
  have hi : ((enabled z.1).card:ℝ) ≤ 2*p.μ*s.n :=
    hy.1.trans (mul_le_mul_of_nonneg_right (by linarith) s.positive.le)
  unfold g damping
  rw [forcing_assemble] at hz' ht ⊢
  exact innerChar_regular s.law R z.1 hL hz' hi ht
end Sample
end TwoPoint
