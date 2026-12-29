import TwoPoint.SpanBorel

/-! Lemma 3.2, the exchange of the exceptional probability with the
independent right-hand side. No finite support assumption is necessary. -/
noncomputable section
open MeasureTheory Set Filter Real
namespace TwoPoint

theorem exchange_bound {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {S : Set (X × Y)} (hs : MeasurableSet S) {A : ℝ} (hA : 0 ≤ A)
    (h : ∀ y, μ.real ((fun x => (x,y)) ⁻¹' S) ≤ A) (t : ℝ) :
    t*μ.real {x | t ≤ ν.real (Prod.mk x ⁻¹' S)} ≤ A := by
  have hp : (μ.prod ν).real S ≤ A := by
    rw [Measure.real_def,← Measure.prod_swap (μ := ν) (ν := μ),
      Measure.map_apply measurable_swap hs]
    exact product_probability (hs.preimage measurable_swap) hA h
  let f := S.indicator (1 : X × Y → ℝ)
  have hi : Integrable f (μ.prod ν) := (integrable_const (1:ℝ)).indicator hs
  have he : ∀ x, ν.real (Prod.mk x ⁻¹' S) = ∫ y, f (x,y) ∂ν := by
    intro x
    have hx : MeasurableSet (Prod.mk x ⁻¹' S) := hs.preimage (by fun_prop)
    exact (integral_indicator_one hx).symm
  simp_rw [he]
  apply (mul_meas_ge_le_integral_of_nonneg _ hi.integral_prod_left t).trans
  · rw [← integral_prod f hi,integral_indicator_one hs]
    exact hp
  · exact Eventually.of_forall fun x => integral_nonneg fun y =>
      Set.indicator_nonneg (fun _ _ => zero_le_one) _

variable {B K : ℝ}
def unitDirection {n : ℕ} (z : Vec n) := ‖z‖⁻¹ • z
theorem measurable_unitDirection {n : ℕ} : Measurable (unitDirection (n := n)) := by
  unfold unitDirection
  fun_prop

theorem unitDirection_norm {n : ℕ} {z : Vec n} (hz : z ≠ 0) :
    ‖unitDirection z‖ = 1 := by
  unfold unitDirection
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]

def Sample.badForcing (s : Sample B) (p : Tolerances) (K : ℝ) (ω : s.Ω) (z : Vec s.n) :=
  z ≠ 0 ∧ ¬ GoodSpans p (s.normalized ω) (unitDirection z) K

theorem exchange_spans (h : Theorem31 B K) :
    ∃ p : Tolerances, ∃ C c : ℝ, 1 ≤ C ∧ 0 < c ∧
      ∀ s : Sample B, ∀ {Y : Type} [MeasurableSpace Y] (ν : Measure Y) [IsProbabilityMeasure ν]
        (Z : Y → Vec s.n), Measurable Z →
      s.μ.real {ω | ¬ GoodSpans p (s.normalized ω) s.probe K ∨
        err c s.N ≤ ν.real {y | s.badForcing p K ω (Z y)}} ≤ C*err c s.N := by
  obtain ⟨p,U,hU,d,hd,hp⟩ := h
  have hc : 0 < d/2 := by positivity
  refine ⟨p,2*U,d/2,by linarith,hc,?_⟩
  intro s Y _ ν _ Z hz
  let S := {q : s.Ω × Y | s.badForcing p K q.1 (Z q.2)}
  have hm : MeasurableSet S := by
    have hZ : Measurable (fun q : s.Ω × Y => Z q.2) := hz.comp measurable_snd
    have hπ : Measurable (fun q : s.Ω × Y => q.1) := measurable_fst
    have hG := hπ.prodMk (measurable_unitDirection.comp hZ)
    have h₁ := (measurableSet_eq_fun hZ (measurable_const (a := (0 : Vec s.n)))).compl
    have h₂ := (s.span_bad_measurable p K).preimage hG
    have h₃ := h₁.inter h₂
    exact h₃
  have hU' : 0 < U := by linarith
  have ht := err_pos d s.N
  have hfixed : ∀ y, s.μ.real ((fun ω => (ω,y)) ⁻¹' S) ≤ U*err d s.N := by
    intro y
    by_cases hy : Z y = 0
    · have he : (fun ω => (ω,y)) ⁻¹' S = ∅ := by
        ext ω
        simp [S,Sample.badForcing,hy]
      rw [he,measureReal_empty]
      positivity
    have hh := hp s _ 0 ⟨unitDirection (Z y),unitDirection_norm hy,rfl,rfl⟩
    rw [zero_add] at hh
    apply le_trans _ hh
    exact measureReal_mono (fun _ hω => hω.2) (measure_ne_top _ _)
  let t := err (d/2) s.N
  have h0 : 0 < t := err_pos _ _
  have hg := exchange_bound s.μ ν hm (by positivity) hfixed t
  have he : err d s.N = t*t := by
    unfold t err
    rw [← Real.exp_add]
    congr 1
    ring
  rw [he,← mul_assoc,mul_comm (U*t)] at hg
  have h₂ := le_of_mul_le_mul_left hg h0
  have h₁ := hp s _ 0 ⟨s.probe,s.probe_unit,rfl,rfl⟩
  rw [zero_add] at h₁
  have h₁' := h₁.trans (mul_le_mul_of_nonneg_left
    (err_mono (show d/2 ≤ d by linarith) s.positive.le) hU'.le)
  apply (measureReal_union_le _ _).trans
  apply (add_le_add h₁' h₂).trans
  unfold t
  exact le_of_eq (by ring)
end TwoPoint
