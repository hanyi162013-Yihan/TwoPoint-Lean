import TwoPoint.HansonWright
import TwoPoint.LocalLaw

/-! The Cauchy kernel at height v, where v is in eigenvalue-spacing
units. Its imaginary part is the Poisson kernel. -/
noncomputable section
open Real MeasureTheory Finset
open scoped RealInnerProductSpace
namespace TwoPoint
variable {v a C B : ℝ} {n : ℕ}

def green (t v : ℝ) : ℂ := ⟨t/(t^2+v^2),poisson v t⟩

theorem green_mul (t : ℝ) (hv : 0 < v) :
    ((t:ℂ)-v*Complex.I)*green t v = 1 := by
  have h : 0 < t^2+v^2 := by positivity
  apply Complex.ext <;> simp [green,poisson,Complex.mul_re,Complex.mul_im] <;> field_simp
  ring

theorem green_diff (x y : ℝ) (hv : 0 < v) :
    ((x:ℂ)-y)*(green x v*green y v) = green y v-green x v := by
  linear_combination green y v * green_mul x hv - green x v * green_mul y hv

theorem green_sq (t : ℝ) (hv : 0 < v) :
    ‖green t v‖^2 = poisson v t/v := by
  have h : 0 < t^2+v^2 := by positivity
  rw [Complex.sq_norm,Complex.normSq_apply]
  simp only [green,poisson]
  field_simp

theorem green_bound (t : ℝ) (hv : 0 < v) : ‖green t v‖ ≤ 1/v := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [green_sq t hv,show (1/v)^2 = (1/v)/v by ring]
  exact div_le_div_of_nonneg_right (poisson_ceiling hv t) hv.le

def transform (t : Fin n → ℝ) (v : ℝ) := ∑ i, green (t i) v

def resolventForm (e : OrthonormalBasis (Fin n) ℝ (Vec n)) (t : Fin n → ℝ) (v : ℝ)
    (x : Vec n) := ∑ i, green (t i) v*(↑(⟪e i,x⟫^2) : ℂ)

theorem transform_im (t : Fin n → ℝ) (v : ℝ) :
    (transform t v).im = ∑ i, poisson v (t i) := Complex.im_sum _ _

theorem form_im (e : OrthonormalBasis (Fin n) ℝ (Vec n)) (t : Fin n → ℝ) (v : ℝ)
    (x : Vec n) : (resolventForm e t v x).im = ∑ i, poisson v (t i)*⟪e i,x⟫^2 := by
  simp [-Complex.ofReal_pow,resolventForm,Complex.im_sum,green]

theorem form_im_nonneg (e : OrthonormalBasis (Fin n) ℝ (Vec n)) (t : Fin n → ℝ)
    (hv : 0 < v) (x : Vec n) : 0 ≤ (resolventForm e t v x).im := by
  rw [form_im]
  exact sum_nonneg fun _ _ => mul_nonneg (poisson_nonneg hv _) (sq_nonneg _)

theorem form_trace (e : OrthonormalBasis (Fin n) ℝ (Vec n)) (t : Fin n → ℝ) (v : ℝ) :
    ∑ j, resolventForm e t v (axis j) = transform t v := by
  unfold transform resolventForm
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  simp_rw [inner_axis,← mul_sum,← Complex.ofReal_sum,coord_energy,e.norm_eq_one,one_pow,
    Complex.ofReal_one,mul_one]

theorem green_fluctuation (ν : EntryLaw B) (e : OrthonormalBasis (Fin n) ℝ (Vec n))
    (t : Fin n → ℝ) (hv : 0 < v) (hC : 0 < C) (ha : 0 < a)
    (hs : (transform t v).im ≤ C) :
    (iid ν (Fin n)).real {x | a ≤ ‖resolventForm e t v (column x)-transform t v‖} ≤
      4*err (hwRate B C (a/2)) v := by
  let f := fun i => (green (t i) v).re
  let g := fun i => (green (t i) v).im
  have h₁ (u : Fin n → ℝ) (h : ∀ i, |u i| ≤ ‖green (t i) v‖) :
      (iid ν (Fin n)).real {x | a/2 ≤ |fluct e u x|} ≤
        2*err (hwRate B C (a/2)) v := by
    apply hanson_wright ν e hC (by positivity) hv (fun i => (h i).trans (green_bound _ hv))
    apply le_trans _ (div_le_div_of_nonneg_right hs hv.le)
    rw [transform_im,sum_div]
    exact sum_le_sum fun i _ => by
      rw [← green_sq _ hv,← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (h _) 2
  have hsub : {x | a ≤ ‖resolventForm e t v (column x)-transform t v‖} ⊆
      {x | a/2 ≤ |fluct e f x|} ∪ {x | a/2 ≤ |fluct e g x|} := by
    intro x hx
    have he := le_trans hx (Complex.norm_le_abs_re_add_abs_im _)
    have hr : (resolventForm e t v (column x)-transform t v).re = fluct e f x := by
      simp [-Complex.ofReal_pow,resolventForm,transform,fluct,f,Complex.re_sum,mul_sub,sum_sub_distrib]
    have hi : (resolventForm e t v (column x)-transform t v).im = fluct e g x := by
      simp [-Complex.ofReal_pow,resolventForm,transform,fluct,g,Complex.im_sum,mul_sub,sum_sub_distrib]
    rw [hr,hi] at he
    change a/2 ≤ |fluct e f x| ∨ a/2 ≤ |fluct e g x|
    by_contra! h
    linarith
  apply (measureReal_mono hsub (measure_ne_top _ _)).trans
  apply (measureReal_union_le _ _).trans
  exact (add_le_add (h₁ f (fun _ => Complex.abs_re_le_norm _))
    (h₁ g (fun _ => Complex.abs_im_le_norm _))).trans_eq (by ring)
end TwoPoint
