import TwoPoint.TranslationBound

/-! The same dilation parameter is used for all linear and projection
coordinates. First integrate the Gaussian projection. -/
noncomputable section
open MeasureTheory ProbabilityTheory Real Filter Finset
open scoped RealInnerProductSpace
namespace TwoPoint
variable {B : ℝ} {n k : ℕ}

def fourierUnit := √2/(2*π)
theorem fourierUnit_pos : 0 < fourierUnit := by unfold fourierUnit; positivity

def jointRate (B : ℝ) :=
  translationRate (smallConst B) (2*(1/2*fourierUnit)) (2*(2*upperScale B*fourierUnit))

theorem jointRate_pos (B : ℝ) : 0 < jointRate B := by
  have := (smallConst_bounds B).1
  have := fourierUnit_pos
  unfold jointRate upperScale
  exact translationRate_pos (smallConst_bounds B).1 (by positivity) (by
    have hc := (smallConst_bounds B).1
    positivity)

theorem torSq_continuous (n : ℕ) : Continuous (torSq (ι := Fin n)) := by
  unfold torSq
  exact continuous_finsetSum _ fun i _ => (tor_lipschitz.continuous.comp (continuous_apply i)).pow 2

theorem torWeight_integrable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ] {f : X → Col n}
    (hf : Continuous f) {c : ℝ} (hc : 0 < c) :
    Integrable (fun x => err c (torSq (f x))) μ := by
  apply bounded_integrable
  · exact (continuous_exp.comp (continuous_const.mul ((torSq_continuous _).comp hf))).stronglyMeasurable
  · exact fun _ => ⟨(err_pos _ _).le,err_le_one hc.le (sum_nonneg fun _ _ => sq_nonneg _)⟩

def dilate (z : ℝ × ℝ) (y : Col n) : Col n := fun i => |z.1-z.2| * y i

namespace EntryLaw
variable (ν : EntryLaw B)
def phaseAverage (U : Fin n → Vec k) (y : Col n) :=
  ∫ g, ∏ i, ν.lazyChar (1/4) (shiftRow y U fourierUnit g i) ∂stdGaussian (Vec k)

set_option maxHeartbeats 750000 in
theorem mix_phase (U : Fin n → Vec k) (hU : TestRows U) (y : Col n) :
    ν.copies.real (dilationSet B)*ν.phaseAverage U y ≤
      ∫ z in dilationSet B, err (jointRate B) k * err (jointRate B) (torSq (dilate z y))
        ∂ν.copies := by
  let μ := ν.copies.restrict (dilationSet B)
  let f := fun (g : Vec k) z => err (smallConst B) (torSq (dilate z (shiftRow y U fourierUnit g)))
  have hi : Integrable (Function.uncurry f) ((stdGaussian (Vec k)).prod μ) :=
    torWeight_integrable (f := fun p : Vec k × (ℝ × ℝ) =>
      dilate p.2 (shiftRow y U fourierUnit p.1)) (by unfold dilate shiftRow; fun_prop)
      (smallConst_bounds B).1
  have hm := torWeight_integrable (μ := μ) (f := fun z => dilate z y)
    (by unfold dilate; fun_prop) (jointRate_pos B)
  unfold phaseAverage
  rw [← integral_const_mul]
  have hp := ν.lazyProd_integrable (μ := stdGaussian (Vec k)) (by norm_num : (0:ℝ) ≤ 1/4)
    (by norm_num) (u := shiftRow y U fourierUnit) (by unfold shiftRow; fun_prop)
  apply (integral_mono (hp.const_mul _) hi.integral_prod_left
    (fun g => ν.common_dilation (shiftRow y U fourierUnit g))).trans
  rw [← integral_prod _ hi,integral_prod_symm _ hi]
  apply integral_mono_ae hi.integral_prod_right (hm.const_mul _)
  filter_upwards [ae_restrict_mem (μ := ν.copies) (dilation_measurable B)] with z hz
  have he (g : Vec k) : dilate z (shiftRow y U fourierUnit g) =
      shiftRow (dilate z y) U (|z.1-z.2| *fourierUnit) g := by
    funext i
    simp only [dilate,shiftRow]
    ring
  simp only [Function.uncurry,f,he]
  have hb := fourierUnit_pos
  have ht := lemma111 (smallConst_bounds B).1 (by positivity : 0 < 1/2*fourierUnit)
    (mul_le_mul_of_nonneg_right hz.1 hb.le) (mul_le_mul_of_nonneg_right hz.2 hb.le) U hU (dilate z y)
  simpa only [err,mul_add,exp_add,jointRate] using ht
end EntryLaw
end TwoPoint
