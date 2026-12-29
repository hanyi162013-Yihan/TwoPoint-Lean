import TwoPoint.BesselDamping

/-! Moment and anti-concentration inputs for the masked difference
law used to prove the projection estimate (5.8). -/
noncomputable section
open MeasureTheory Real Set Filter
namespace TwoPoint
variable {B q d a : ℝ}
namespace EntryLaw
variable (ν : EntryLaw B)

theorem difference_mgf (t : ℝ) :
    Integrable (fun x => exp (t*x)) ν.difference ∧
      (∫ x, exp (t*x) ∂ν.difference) ≤ exp (8*B^2*t^2) := by
  obtain ⟨hp,hp'⟩ := ν.exp_integral t
  obtain ⟨hn,hn'⟩ := ν.exp_integral (-t)
  have hf : Measurable (fun z : ℝ × ℝ => z.1-z.2) := by fun_prop
  have hg : Measurable (fun x => exp (t*x)) := by fun_prop
  have he : ∀ z : ℝ × ℝ, exp (t*(z.1-z.2)) = exp (t*z.1)*exp (-t*z.2) := by
    intro z
    rw [← exp_add]
    congr 1
    ring
  unfold difference
  rw [integrable_map_measure hg.aestronglyMeasurable hf.aemeasurable,
    integral_map hf.aemeasurable hg.aestronglyMeasurable]
  simp only [Function.comp_def,he]
  refine ⟨hp.mul_prod hn,?_⟩
  unfold copies
  rw [integral_prod_mul (fun x => exp (t*x)) (fun y => exp (-t*y))]
  apply (mul_le_mul hp' hn' (integral_nonneg fun _ => (exp_pos _).le) (exp_pos _).le).trans
  rw [← exp_add,show 4*B^2*t^2+4*B^2*(-t)^2 = 8*B^2*t^2 by ring]

theorem lazy_mgf (hq : 0 ≤ q) (hq' : q ≤ 1) (t : ℝ) :
    Integrable (fun x => exp (t*x)) (ν.lazyLaw q) ∧
      (∫ x, exp (t*x) ∂ν.lazyLaw q) ≤ exp (8*B^2*t^2) := by
  obtain ⟨hi,he⟩ := ν.difference_mgf t
  have h₁ : Integrable (fun x => exp (t*x)) (ENNReal.ofReal (1-q) • Measure.dirac (0:ℝ)) :=
    (integrable_dirac (by finiteness)).smul_measure ENNReal.ofReal_ne_top
  have h₂ := hi.smul_measure (ENNReal.ofReal_ne_top (r := q))
  refine ⟨h₁.add_measure h₂,?_⟩
  unfold lazyLaw
  rw [integral_add_measure h₁ h₂,integral_smul_measure,integral_smul_measure,integral_dirac,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hq'),ENNReal.toReal_ofReal hq,
    smul_eq_mul,smul_eq_mul,mul_zero,exp_zero]
  have hh := one_le_exp_iff.mpr (show 0 ≤ 8*B^2*t^2 by positivity)
  linarith [mul_le_mul_of_nonneg_left he hq,
    mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr hq')]

theorem lazy_away (hq : 0 ≤ q) (hq' : q ≤ 1) :
    q*smallConst B ≤ (ν.lazyLaw q).real {x | 1/2 < |x|} := by
  let := ν.lazy_probability hq hq'
  let S := {x : ℝ | |x| ≤ 1/2}
  have hm : MeasurableSet S := measurableSet_le (by fun_prop) measurable_const
  have hd : ν.difference.real S ≤ 1-smallConst B := by
    rw [Measure.real_def,difference,Measure.map_apply (by fun_prop) hm]
    apply product_probability (hm.preimage (by fun_prop)) (by linarith [(smallConst_bounds B).2])
    intro x
    change ν.μ.real {y | |x-y| ≤ 1/2} ≤ _
    simp_rw [abs_sub_comm x]
    exact ν.atom_interval x
  have hs : {x : ℝ | 1/2 < |x|} = Sᶜ := by ext; simp [S]
  have h0 : (0:ℝ) ∈ S := by change |(0:ℝ)| ≤ 1/2; norm_num
  rw [hs,measureReal_compl hm,probReal_univ,Measure.real_def,lazyLaw,
    Measure.add_apply,Measure.smul_apply,Measure.smul_apply,smul_eq_mul,smul_eq_mul,
    Measure.dirac_apply_of_mem h0,mul_one,ENNReal.toReal_add ENNReal.ofReal_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)),ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hq,ENNReal.toReal_ofReal (sub_nonneg.mpr hq')]
  rw [Measure.real_def] at hd
  linarith [mul_le_mul_of_nonneg_left hd hq]
end EntryLaw

theorem diagonal_damping (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {r : ℝ} (hr : r ≤ μ.real {x | 1/2 < |x|}) (hd : 0 ≤ d) (hd' : d ≤ 1)
    (ha : 0 ≤ a) (ha' : a ≤ 1) :
    Integrable (fun x => exp (-2*d*a*x^2)) μ ∧
    (∫ x, exp (-2*d*a*x^2) ∂μ) ≤ exp (-2*(r*d/8)*a) := by
  let S := {x : ℝ | 1/2 < |x|}
  have hs : MeasurableSet S := measurableSet_lt measurable_const (by fun_prop)
  let f := fun x : ℝ => exp (-2*d*a*x^2)
  have hf : ∀ x, f x ≤ 1 := fun x => exp_le_one_iff.mpr (by
    rw [neg_mul,neg_mul,neg_mul]; exact neg_nonpos.mpr (by positivity))
  have hi : Integrable f μ := bounded_integrable (by unfold f; fun_prop)
    (fun x => ⟨(exp_pos _).le,hf x⟩)
  refine ⟨hi,?_⟩
  have hg : Integrable (S.indicator (1 : ℝ → ℝ)) μ := (integrable_const (1:ℝ)).indicator hs
  let t := d*a/4
  have ht : 0 ≤ t := by unfold t; positivity
  apply (integral_mono hi ((integrable_const (1:ℝ)).sub (hg.const_mul t)) ?_).trans
  · rw [integral_sub' (integrable_const _) (hg.const_mul t),integral_const_mul,
      integral_indicator_one hs,integral_const,probReal_univ,one_smul]
    apply le_trans _ (add_one_le_exp _)
    have hh := mul_le_mul_of_nonneg_left hr ht
    unfold t S at *
    linarith
  · intro x
    simp only [Pi.sub_apply]
    by_cases hx : x ∈ S
    · rw [indicator_of_mem hx,Pi.one_apply,mul_one]
      have hx' : 1/4 ≤ x^2 := by
        change 1/2 < |x| at hx
        nlinarith [sq_abs x]
      have ht' : t ≤ 1/4 := by unfold t; nlinarith
      apply le_trans _ ((negative_exp_majorant (show 0 ≤ 2*t by positivity)).trans
        (by nlinarith : 1-2*t+(2*t)^2 ≤ 1-t))
      apply exp_le_exp.mpr
      unfold t
      linarith [mul_le_mul_of_nonneg_left hx' (show 0 ≤ d*a by positivity)]
    · rw [indicator_of_notMem hx,mul_zero,sub_zero]
      exact hf x
end TwoPoint
