import TwoPoint.Smoothing

/-! Equation (3.3) for both column laws on any regular line.
The cutoff remains explicit so the zero-radius case is covered. -/
noncomputable section
open MeasureTheory Real Set Finset
namespace TwoPoint
variable {B c s : ℝ} {n : ℕ} {p : Tolerances}

def bandBox (s : ℝ) := Ioc (-(1/(16*s))) (1/(16*s))

theorem band_volume (hs : 0 < s) : volume.real (bandBox s) = 1/(8*s) := by
  rw [bandBox,Real.volume_real_Ioc,max_eq_left (by linarith [show 0 < 1/(16*s) by positivity])]
  ring

theorem band_abs {t : ℝ} (ht : t ∈ bandBox s) : |t| ≤ 1/(16*s) :=
  abs_le.mpr ⟨ht.1.le,ht.2⟩

theorem phase_close {t x : ℝ} (hs : 0 < s) (ht : t ∈ bandBox s) (hx : |x| ≤ s) :
    |2*π*(t*x)| ≤ 1/2 := by
  rw [abs_mul,abs_of_pos (by positivity : 0 < 2*π),abs_mul t]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul (band_abs ht) hx
    (abs_nonneg _) (by positivity)) (by positivity : 0 ≤ 2*π)).trans
  rw [show 1/(16*s)*s = 1/16 by field_simp]
  linarith [pi_lt_four]

theorem scale_pos (B : ℝ) : 0 < upperScale B := by
  have := (smallConst_bounds B).1
  unfold upperScale
  positivity

theorem in_regular_range {t u : ℝ} (hs : 0 < s)
    (hcut : upperScale B*err p.b n ≤ s) (ht : t ∈ bandBox s) (hu : u ∈ bandBox s) :
    2*upperScale B*|t-u| ≤ exp (p.b*n)/2 := by
  have hb := scale_pos B
  unfold err at hcut
  rw [neg_mul,Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)] at hcut
  apply (mul_le_mul_of_nonneg_left ((abs_sub t u).trans (add_le_add
    (band_abs ht) (band_abs hu))) (by positivity : 0 ≤ 2*upperScale B)).trans
  field_simp
  linarith

theorem row_smul (u : Vec n) (r : ℝ) (ω : Fin n → ℝ) :
    rowForm (r • u) ω = r*rowForm u ω := by
  change (∑ i, (r*u i)*ω i) = _
  simp only [rowForm,mul_sum,← mul_assoc]

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {L : Submodule ℝ (Vec n)}

theorem linear_ball_cut (h : TorusBound μ B c) (hc : 0 < c) (hr : Regular p L)
    {v : Vec n} (hL : v ∈ L) (hv : ‖v‖ = 1) (a : ℝ)
    (hs : 0 < s) (hcut : upperScale B * err p.b n ≤ s) :
    (productLaw μ (Fin n)).real {ω | |rowForm v ω-a| ≤ s} ≤
      32*√(π/gaussRate p c)*s + 4*err (flatRate p c) n := by
  let f := fun (ω : Fin n → ℝ) (t : ℝ) => t*(rowForm v ω-a)
  have hm : Measurable (Function.uncurry f) := by unfold f Function.uncurry rowForm; fun_prop
  let S := {ω | |rowForm v ω-a| ≤ s}
  have hS : MeasurableSet S := by unfold S rowForm; exact measurableSet_le (by fun_prop) measurable_const
  have hp : 0 < volume.real (bandBox s) := by rw [band_volume hs]; positivity
  let g := fun t : ℝ => exp (-gaussRate p c*t^2)
  have hh : ∀ t ∈ bandBox s, ∀ r ∈ bandBox s,
      (∫ ω, cos (2*π*(f ω t-f ω r)) ∂productLaw μ (Fin n)) ≤ g (t-r)+err (flatRate p c) n := by
    intro t ht r hr'
    have htr : ‖(t-r) • v‖ = |t-r| := by rw [norm_smul,Real.norm_eq_abs,hv,mul_one]
    have ht' : 2*upperScale B*‖(t-r) • v‖ ≤ exp (p.b*n) := by
      rw [htr]
      linarith [in_regular_range hs hcut ht hr',exp_pos (p.b*n)]
    have h' := shifted_cos h hc hr (L.smul_mem (t-r) hL) ht' ((t-r)*a)
    rw [htr,sq_abs] at h'
    have he : ∀ ω, f ω t-f ω r = rowForm ((t-r) • v) ω-(t-r)*a := by
      intro ω
      rw [row_smul]
      unfold f
      ring
    simp_rw [he]
    exact h'
  have hsmooth := smoothing (productLaw μ (Fin n)) volume (bandBox s) measurableSet_Ioc
    (by rw [bandBox,Real.volume_Ioc]; finiteness) hp f hm hS
    (fun _ hx _ ht => (phase_close hs ht hx).trans (by norm_num))
    (integrable_exp_neg_mul_sq (gaussRate_pos p hc)) (fun _ => (exp_pos _).le) hh
  rw [band_volume hs,integral_gaussian] at hsmooth
  apply hsmooth.trans
  exact le_of_eq (by field_simp; ring)

theorem linear_ball (h : TorusBound μ B c) (hc : 0 < c) (hr : Regular p L)
    {v : Vec n} (hL : v ∈ L) (hv : ‖v‖ = 1) (a : ℝ) (hs : 0 ≤ s) :
    (productLaw μ (Fin n)).real {ω | |rowForm v ω-a| ≤ s} ≤
      32*√(π/gaussRate p c)*(s+upperScale B*err p.b n) + 4*err (flatRate p c) n := by
  have ht : 0 < upperScale B*err p.b n := mul_pos (scale_pos _) (err_pos _ _)
  apply le_trans _ (linear_ball_cut h hc hr hL hv a (add_pos_of_nonneg_of_pos hs ht)
    (le_add_of_nonneg_left hs))
  exact measureReal_mono (fun _ hx => le_trans hx (le_add_of_nonneg_right ht.le))
    (measure_ne_top _ _)
end TwoPoint
