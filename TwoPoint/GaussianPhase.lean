import TwoPoint.Projection
import TwoPoint.Gaussian

/-! Gaussian Fourier duality for the product of lazy characteristic
functions. Reversing the order of integration gives a damped cosine. -/
noncomputable section
open MeasureTheory ProbabilityTheory Real Finset
open scoped RealInnerProductSpace
namespace TwoPoint
variable {B q : ℝ} {n k : ℕ}

theorem EntryLaw.cos_product (ν : EntryLaw B) (hq : 0 ≤ q) (hq' : q ≤ 1) (u : Col n) :
    (∫ x, cos (2*π*rowForm u x) ∂productLaw (ν.lazyLaw q) (Fin n)) =
      ∏ i, ν.lazyChar q (u i) := by
  let := ν.lazy_probability hq hq'
  rw [cos_average (by unfold rowForm; fun_prop)]
  let f := fun i (x : ℝ) => wave (2*π*u i*x)
  have he : ∀ x, wave (2*π*rowForm u x) = ∏ i, f i (x i) := by
    intro x
    simp only [rowForm,mul_sum,← mul_assoc,f,wave,Complex.ofReal_sum,sum_mul,Complex.exp_sum]
  simp_rw [he]
  unfold productLaw
  rw [integral_fintype_prod_eq_prod f]
  simp only [f,ν.lazy_char hq hq',← Complex.ofReal_prod,Complex.ofReal_re]

def shiftRow (y : Col n) (w : Fin n → Vec k) (b : ℝ) (g : Vec k) : Col n :=
  fun i => y i + b*⟪g,w i⟫

theorem shiftRow_form (y : Col n) (w : Fin n → Vec k) (b : ℝ) (g : Vec k) (X : Col n) :
    rowForm (shiftRow y w b g) X = rowForm y X + b*⟪g,synthesis w X⟫ := by
  unfold rowForm shiftRow synthesis
  rw [inner_sum,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [real_inner_smul_right]
  ring

set_option maxHeartbeats 700000 in
theorem EntryLaw.gaussian_phase (ν : EntryLaw B) (hq : 0 ≤ q) (hq' : q ≤ 1)
    (y : Col n) (w : Fin n → Vec k) (b : ℝ) :
    (∫ g, ∏ i, ν.lazyChar q (shiftRow y w b g i) ∂stdGaussian (Vec k)) =
      ∫ X, exp (-(2*π^2*b^2*‖synthesis w X‖^2))*cos (2*π*rowForm y X)
        ∂productLaw (ν.lazyLaw q) (Fin n) := by
  let := ν.lazy_probability hq hq'
  let f := fun g X => cos (2*π*rowForm (shiftRow y w b g) X)
  have hi : Integrable (Function.uncurry f) ((stdGaussian (Vec k)).prod
      (productLaw (ν.lazyLaw q) (Fin n))) :=
    cos_integrable (f := fun z : Vec k × Col n => 2*π*rowForm (shiftRow y w b z.1) z.2)
      (by unfold rowForm shiftRow; fun_prop) _
  simp_rw [← ν.cos_product hq hq']
  rw [integral_integral_swap hi]
  apply integral_congr_ae
  filter_upwards with X
  simp only [f,shiftRow_form]
  exact gaussian_shift_cos _ _ _
end TwoPoint
