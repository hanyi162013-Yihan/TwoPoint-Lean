import TwoPoint.CubeMass

/-! A bounded truncation for the thickening step. Cap the new integrand
at a fixed multiple of the old one and integrate in the opposite order. -/
noncomputable section
open MeasureTheory Real Filter
namespace TwoPoint
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
variable {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

theorem retain_half {f : X → ℝ} {g : X × Y → ℝ} (hf : Measurable f) (hg : Measurable g)
    (h₁ : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (h₂ : ∀ z, 0 ≤ g z ∧ g z ≤ 1)
    {a : ℝ} (ha : 0 < a) (hp : 0 < ∫ x, f x ∂μ)
    {E : Set X} (hE : MeasurableSet E) (he : μ.real E ≤ (∫ x, f x ∂μ)/8)
    (h : ∀ x ∉ E, 3/4 ≤ ν.real {y | a*f x ≤ g (x,y)}) :
    1/2 ≤ ν.real {y | a*(∫ x, f x ∂μ)/8 ≤ ∫ x, g (x,y) ∂μ} := by
  let F := fun z : X × Y => min (a*f z.1) (g z)
  let T := a*(∫ x, f x ∂μ)
  have hT : 0 < T := mul_pos ha hp
  have hF : ∀ z, 0 ≤ F z ∧ F z ≤ 1 := fun z =>
    ⟨le_min (mul_nonneg ha.le (h₁ z.1).1) (h₂ z).1,(min_le_right _ _).trans (h₂ z).2⟩
  have hm : Measurable F := (measurable_const.mul (hf.comp measurable_fst)).min hg
  have hi : Integrable F (μ.prod ν) := bounded_integrable hm.stronglyMeasurable hF
  have hx (x) : Integrable (fun y => F (x,y)) ν :=
    bounded_integrable (hm.comp measurable_prodMk_left).stronglyMeasurable (fun y => hF (x,y))
  have hy (y) : Integrable (fun x => F (x,y)) μ :=
    bounded_integrable (hm.comp measurable_prodMk_right).stronglyMeasurable (fun x => hF (x,y))
  have hif : Integrable f μ := bounded_integrable hf.stronglyMeasurable h₁
  have hlow : 3/4*T ≤ (∫ x, ∫ y, F (x,y) ∂ν ∂μ) + μ.real E*a := by
    have hb := integral_mono (hif.const_mul (3/4*a))
      (hi.integral_prod_left.add ((integrable_const a).indicator hE)) (by
        intro x
        change 3/4*a*f x ≤ (∫ y, F (x,y) ∂ν) + E.indicator (fun _ => a) x
        by_cases hex : x ∈ E
        · rw [Set.indicator_of_mem hex]
          have h0 : 0 ≤ ∫ y, F (x,y) ∂ν := integral_nonneg fun y => (hF (x,y)).1
          linarith [mul_le_of_le_one_right ha.le (h₁ x).2]
        rw [Set.indicator_of_notMem hex,add_zero]
        let S := {y | a*f x ≤ g (x,y)}
        have hs : MeasurableSet S := measurableSet_le measurable_const
          (hg.comp measurable_prodMk_left)
        have hb := integral_mono ((integrable_const (a*f x)).indicator hs) (hx x) (by
          intro y
          by_cases hy' : y ∈ S
          · rw [Set.indicator_of_mem hy']
            exact le_min le_rfl hy'
          · rw [Set.indicator_of_notMem hy']
            exact (hF _).1)
        rw [integral_indicator_const _ hs,smul_eq_mul] at hb
        rw [mul_assoc]
        exact (mul_le_mul_of_nonneg_right (h x hex) (mul_nonneg ha.le (h₁ x).1)).trans hb)
    rw [integral_const_mul,integral_add' hi.integral_prod_left ((integrable_const a).indicator hE),
      integral_indicator_const _ hE,smul_eq_mul,mul_assoc] at hb
    exact hb
  let S := {y | T/8 ≤ ∫ x, g (x,y) ∂μ}
  have hg' : StronglyMeasurable (Function.uncurry (fun x y => g (x,y))) := hg.stronglyMeasurable
  have hs : MeasurableSet S := measurableSet_le measurable_const
    (hg'.integral_prod_left (μ := μ)).measurable
  have hup := integral_mono hi.integral_prod_right
    ((integrable_const (T/8)).add ((integrable_const T).indicator hs)) (by
      intro y
      change (∫ x, F (x,y) ∂μ) ≤ T/8 + S.indicator (fun _ => T) y
      by_cases hsy : y ∈ S
      · rw [Set.indicator_of_mem hsy]
        have hb := integral_mono (hy y) (hif.const_mul a) (fun x => min_le_left _ _)
        rw [integral_const_mul] at hb
        exact hb.trans (le_add_of_nonneg_left (by positivity : 0 ≤ T/8))
      · rw [Set.indicator_of_notMem hsy,add_zero]
        apply le_trans _ (le_of_not_ge hsy)
        exact integral_mono (hy y) (bounded_integrable
          (hg.comp measurable_prodMk_right).stronglyMeasurable (fun x => h₂ (x,y)))
          (fun x => min_le_right _ _))
  rw [integral_add' (integrable_const _) ((integrable_const T).indicator hs),
    integral_indicator_const _ hs,smul_eq_mul,integral_const,probReal_univ,one_smul,
    ← integral_prod_symm _ hi,integral_prod _ hi] at hup
  change 1/2 ≤ ν.real S
  apply le_of_mul_le_mul_right _ hT
  have hsm : μ.real E*a ≤ T/8 := by
    unfold T
    linarith [mul_le_mul_of_nonneg_right he ha.le]
  linarith
end TwoPoint
