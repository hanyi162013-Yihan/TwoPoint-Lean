import TwoPoint.LaplaceBall

/-! Small-ball estimate at a fixed positive scale on a block of
coordinates. The coefficients carry fixed mass and are individually
small, so the characteristic function only needs the Gaussian region. -/
noncomputable section
open MeasureTheory Real Finset Set
namespace TwoPoint
variable {ι : Type*} [Fintype ι] {B a t s : ℝ} (ν : EntryLaw B)

def diffuseRate (B a : ℝ) := smallConst B*(a/4)
def diffuseCost (B a : ℝ) := 32*√(π/diffuseRate B a)

theorem diffuse_ball {v : ι → ℝ} (ha : 0 < a) (hv : a ≤ ∑ i, (v i)^2)
    (hs : 0 < s) (hd : ∀ i, upperScale B * |v i| ≤ s) (z : ℝ) :
    (iid ν ι).real {ω | |rowForm v ω-z| ≤ s} ≤ diffuseCost B a*s := by
  let f := fun (ω : ι → ℝ) (x : ℝ) => x*(rowForm v ω-z)
  have hm : Measurable (Function.uncurry f) := by unfold f Function.uncurry rowForm; fun_prop
  let S := {ω | |rowForm v ω-z| ≤ s}
  have hS : MeasurableSet S := by unfold S rowForm; exact measurableSet_le (by fun_prop) measurable_const
  have hp : 0 < volume.real (bandBox s) := by rw [band_volume hs]; positivity
  let g := fun x : ℝ => exp (-diffuseRate B a*x^2)
  have hc : 0 < diffuseRate B a := mul_pos (smallConst_bounds B).1 (by positivity)
  have hh : ∀ x ∈ bandBox s, ∀ y ∈ bandBox s,
      (∫ ω, cos (2*π*(f ω x-f ω y)) ∂iid ν ι) ≤ g (x-y)+0 := by
    intro x hx y hy
    let u := fun i => (x-y)*v i
    have hr : ∀ b : ℝ, 1/2 ≤ b → b ≤ 2*upperScale B →
        a/4*(x-y)^2 ≤ torSq (fun i => b*u i) := by
      intro b hb hb'
      have hb₀ : 0 < b := by linarith
      have hu (i : ι) : tor (b*u i) = |b*u i| := by
        apply tor_small
        unfold u
        rw [abs_mul,abs_mul,abs_of_pos hb₀,mul_left_comm]
        have hxy := (abs_sub x y).trans (add_le_add (band_abs hx) (band_abs hy))
        have hbi : b * |v i| ≤ 2*s := by
          linarith [mul_le_mul_of_nonneg_right hb' (abs_nonneg (v i)),hd i]
        apply (mul_le_mul hxy hbi (by positivity) (by positivity)).trans
        field_simp
        norm_num
      simp only [torSq,hu,sq_abs,u,mul_pow,← mul_sum]
      have h₁ : (1:ℝ)/4 ≤ b^2 := by nlinarith
      have h₂ := mul_le_mul h₁ hv ha.le (sq_nonneg _)
      linarith [mul_le_mul_of_nonneg_left h₂ (sq_nonneg (x-y))]
    have he (ω) : f ω x-f ω y = rowForm u ω-(x-y)*z := by
      simp only [f,u,rowForm,mul_assoc,← mul_sum]
      ring
    simp_rw [he]
    rw [cos_average (by unfold rowForm; fun_prop),add_zero]
    apply (Complex.re_le_norm _).trans
    simp_rw [mul_sub,sub_eq_add_neg,wave_add]
    rw [integral_mul_const,norm_mul,wave_norm,mul_one]
    exact (ν.vector_decay u (by positivity) hr).trans_eq (by unfold g diffuseRate; ring_nf)
  have h := smoothing (iid ν ι) volume (bandBox s) measurableSet_Ioc
    (by rw [bandBox,Real.volume_Ioc]; finiteness) hp f hm hS
    (fun _ hx _ ht => (phase_close hs ht hx).trans (by norm_num))
    (integrable_exp_neg_mul_sq hc) (fun _ => (exp_pos _).le) hh
  rw [band_volume hs,integral_gaussian] at h
  exact h.trans_eq (by unfold diffuseCost; field_simp; ring)

def diffuseMoment (B a : ℝ) :=
  2+(∑' j, lapCost 1 j)*(3*diffuseCost B a)

theorem diffuseMoment_pos (B a : ℝ) : 0 < diffuseMoment B a :=
  add_pos_of_pos_of_nonneg (by norm_num) (mul_nonneg
    (tsum_nonneg fun _ => by unfold lapCost; positivity) (by unfold diffuseCost; positivity))

theorem diffuse_laplace {v : ι → ℝ} (ha : 0 < a) (hv : a ≤ ∑ i, (v i)^2)
    (ht : 0 < t) (hd : ∀ i, upperScale B * |v i| ≤ t) (z : ℝ) :
    (∫ ω, exp (-1*(t⁻¹)^2*(rowForm v ω-z)^2) ∂iid ν ι) ≤ diffuseMoment B a*t := by
  have hA : 0 ≤ diffuseCost B a := by unfold diffuseCost; positivity
  have hM : 0 ≤ ∑' j, lapCost 1 j := tsum_nonneg fun _ => by unfold lapCost; positivity
  have h := laplace_from_linear (iid ν ι) (f := fun ω => rowForm v ω-z)
    (by unfold rowForm; fun_prop) hA (mul_nonneg hA ht.le) (by
      intro r hr
      rw [← mul_add]
      apply le_trans _ (diffuse_ball ν ha hv (add_pos_of_nonneg_of_pos hr ht)
        (fun i => (hd i).trans (le_add_of_nonneg_left hr)) z)
      exact measureReal_mono (fun _ hx => le_trans hx (le_add_of_nonneg_right ht.le))
        (measure_ne_top _ _)) one_pos t⁻¹
  have h₁ : 2/(1+|t⁻¹|) ≤ 2*t := by
    rw [abs_of_pos (by positivity : 0 < t⁻¹),div_le_iff₀ (by positivity),mul_add,
      mul_one,mul_assoc,mul_inv_cancel₀ ht.ne']
    linarith
  have h₂ : 2*diffuseCost B a/(1+|t⁻¹|) ≤ 2*diffuseCost B a*t := by
    convert mul_le_mul_of_nonneg_left h₁ hA using 1 <;> ring
  unfold diffuseMoment
  linarith [mul_le_mul_of_nonneg_left h₂ hM]
end TwoPoint
