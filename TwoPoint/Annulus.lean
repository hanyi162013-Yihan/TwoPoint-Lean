import TwoPoint.BlockLaw

/-! The interval of dilation factors in (3.5) and (11.1). -/
noncomputable section
open Real MeasureTheory Filter
namespace TwoPoint
variable {B : ℝ}

def upperScale (B : ℝ) := √(4/smallConst B)
def dilationSet (B : ℝ) : Set (ℝ × ℝ) :=
  {z | 1/2 ≤ |z.1-z.2| ∧ |z.1-z.2| ≤ 2*upperScale B}

theorem dilation_measurable (B : ℝ) : MeasurableSet (dilationSet B) :=
  by
    change MeasurableSet ({z : ℝ × ℝ | 1/2 ≤ |z.1-z.2|} ∩
      {z : ℝ × ℝ | |z.1-z.2| ≤ 2*upperScale B})
    exact (measurableSet_le measurable_const (by fun_prop)).inter
      (measurableSet_le (by fun_prop) measurable_const)

namespace EntryLaw
variable (ν : EntryLaw B)
abbrev copies := ν.μ.prod ν.μ

theorem atom_interval (a : ℝ) : ν.μ.real {x | |x-a| ≤ 1/2} ≤ 1-smallConst B := by
  have h := row_small_ball ν (u := fun _ : Unit => (1:ℝ)) (by simp) a
  let S := {x : ℝ | |x-a| ≤ 1/2}
  have hs : MeasurableSet S := measurableSet_le (by fun_prop) measurable_const
  have he := (measurePreserving_eval (fun _ : Unit => ν.μ) ()).measure_preimage hs.nullMeasurableSet
  change (ν.μ S).toReal ≤ _
  rw [← he]
  simpa [Measure.real,iid,Function.eval,Set.preimage,S,rowForm] using h

theorem remote : ν.μ.real {x | upperScale B ≤ |x|} ≤ smallConst B/4 := by
  have hc := (smallConst_bounds B).1
  have h₂ : Integrable (fun x => x^2) ν.μ := (ν.even_moment 1).1
  have ht := mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall (fun x : ℝ => sq_nonneg x)) h₂ (4/smallConst B)
  rw [ν.variance,div_mul_eq_mul_div,div_le_iff₀ hc,one_mul] at ht
  have hsub : {x : ℝ | upperScale B ≤ |x|} ⊆ {x | 4/smallConst B ≤ x^2} := by
    intro x hx
    have h := pow_le_pow_left₀ (sqrt_nonneg _) (show √(4/smallConst B) ≤ |x| from hx) 2
    rw [Real.sq_sqrt (by positivity),sq_abs] at h
    exact h
  apply (measureReal_mono hsub (measure_ne_top _ _)).trans
  linarith

theorem dilation_mass : smallConst B/2 ≤ ν.copies.real (dilationSet B) := by
  let S := {z : ℝ × ℝ | |z.1-z.2| ≤ 1/2}
  let R := {x : ℝ | upperScale B ≤ |x|}
  have hs : ν.copies.real S ≤ 1-smallConst B := by
    have h := (smallConst_bounds B).2
    apply product_probability (measurableSet_le (by fun_prop) measurable_const) (by linarith)
    intro x
    change ν.μ.real {y | |x-y| ≤ 1/2} ≤ _
    simp_rw [abs_sub_comm x]
    exact ν.atom_interval x
  have ht : ν.copies.real (Prod.fst ⁻¹' R) ≤ smallConst B/4 :=
    (preimage_prob measurePreserving_fst R (measure_ne_top _ _)).trans ν.remote
  have hu : ν.copies.real (Prod.snd ⁻¹' R) ≤ smallConst B/4 :=
    (preimage_prob measurePreserving_snd R (measure_ne_top _ _)).trans ν.remote
  have hw : (dilationSet B)ᶜ ⊆ S ∪ ((Prod.fst ⁻¹' R) ∪ (Prod.snd ⁻¹' R)) := by
    intro z hz
    by_contra h
    have h₁ : 1/2 < |z.1-z.2| := lt_of_not_ge fun h' => h (Or.inl h')
    have h₂ : |z.1| < upperScale B := lt_of_not_ge fun h' => h (Or.inr (Or.inl h'))
    have h₃ : |z.2| < upperScale B := lt_of_not_ge fun h' => h (Or.inr (Or.inr h'))
    exact hz ⟨h₁.le,by linarith [abs_sub z.1 z.2]⟩
  have hp := (measureReal_mono (μ := ν.copies) hw (measure_ne_top _ _)).trans
    ((measureReal_union_le _ _).trans (add_le_add hs ((measureReal_union_le _ _).trans
      (add_le_add ht hu))))
  rw [measureReal_compl (dilation_measurable B),probReal_univ] at hp
  linarith
end EntryLaw
end TwoPoint
