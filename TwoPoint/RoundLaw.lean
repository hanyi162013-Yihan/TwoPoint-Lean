import TwoPoint.Mask

/-! Stochastic rounding on a unit grid. The independent coordinates
need not have identical fractional parts. -/
noncomputable section
open MeasureTheory Real Finset
namespace TwoPoint
namespace Rounding

def edge (z : ℝ) (b : Bool) : ℤ := ⌊z⌋ + if b then 1 else 0
def diff (z : ℝ) (b : Bool) := (edge z b:ℝ)-z

theorem diff_false (z : ℝ) : diff z false = -Int.fract z := by
  simp [diff,edge,Int.fract,-Int.self_sub_floor]
theorem diff_true (z : ℝ) : diff z true = 1-Int.fract z := by
  simp [diff,edge,Int.fract,-Int.self_sub_floor]
  ring

theorem diff_abs (z : ℝ) (b : Bool) : |diff z b| ≤ 1 := by
  have h₁ := Int.fract_nonneg z
  have h₂ := Int.fract_lt_one z
  cases b <;> simp only [diff_false,diff_true,abs_le] <;> constructor <;> linarith

theorem exp_chord (x t : ℝ) (hx : |x| ≤ 1) :
    exp (t*x) ≤ cosh t + (exp t - exp (-t))/2*x := by
  have h := convexOn_exp.2 (Set.mem_univ t) (Set.mem_univ (-t))
    (show 0 ≤ (1+x)/2 by linarith [(abs_le.mp hx).1])
    (show 0 ≤ (1-x)/2 by linarith [(abs_le.mp hx).2]) (by ring)
  simp only [smul_eq_mul] at h
  rw [show (1+x)/2*t+(1-x)/2*(-t) = t*x by ring] at h
  rw [cosh_eq]
  linarith

def bitLaw (z : ℝ) := maskLaw (Int.fract z)
instance bit_probability (z : ℝ) : IsProbabilityMeasure (bitLaw z) :=
  mask_probability (Int.fract_nonneg z) (Int.fract_lt_one z).le

theorem exp_diff (z t : ℝ) :
    (∫ b, exp (t*diff z b) ∂bitLaw z) ≤ exp (t^2/2) := by
  have hp := Int.fract_nonneg z
  have hl := (Int.fract_lt_one z).le
  unfold bitLaw maskLaw
  rw [integral_add_measure ((integrable_dirac (by finiteness)).smul_measure ENNReal.ofReal_ne_top)
    ((integrable_dirac (by finiteness)).smul_measure ENNReal.ofReal_ne_top),integral_smul_measure,
    integral_smul_measure,integral_dirac,integral_dirac,
    ENNReal.toReal_ofReal hp,ENNReal.toReal_ofReal (sub_nonneg.mpr hl),smul_eq_mul,smul_eq_mul]
  apply le_trans _ (cosh_le_exp_half_sq t)
  apply (add_le_add
    (mul_le_mul_of_nonneg_left (exp_chord _ t (diff_abs z false)) (sub_nonneg.mpr hl))
    (mul_le_mul_of_nonneg_left (exp_chord _ t (diff_abs z true)) hp)).trans
  rw [diff_false,diff_true]
  exact le_of_eq (by ring)

variable {ι : Type*} [Fintype ι] (z u : ι → ℝ)
abbrev law := Measure.pi (fun i => bitLaw (z i))
def linear (b : ι → Bool) := ∑ i, u i * diff (z i) (b i)

theorem linear_mgf (t : ℝ) :
    (∫ b, exp (t*linear z u b) ∂law z) ≤ exp (t^2/2 * ∑ i, u i^2) := by
  let f := fun i b => exp (t*u i*diff (z i) b)
  have he : (fun b => exp (t*linear z u b)) = (fun b => ∏ i, f i (b i)) := by
    funext b
    simp only [linear,mul_sum,← mul_assoc,exp_sum,f]
  rw [he,law,integral_fintype_prod_eq_prod f,mul_sum,exp_sum]
  refine prod_le_prod₀ (fun _ _ => integral_nonneg fun _ => (exp_pos _).le) ?_
  intro i _
  apply (exp_diff (z i) (t*u i)).trans
  exact le_of_eq (by congr 1; ring)
end Rounding
end TwoPoint
