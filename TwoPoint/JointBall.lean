import TwoPoint.LinearBall

/-! The two-dimensional form of (3.6). The two radii may be unequal
and the translation is arbitrary. -/
noncomputable section
open MeasureTheory Real Set Finset
open scoped RealInnerProductSpace
namespace TwoPoint
variable {B c s t : ℝ} {n : ℕ} {p : Tolerances} {v w : Vec n}
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {L : Submodule ℝ (Vec n)}

theorem orthogonal_sq (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (hvw : ⟪v,w⟫ = 0) (x y : ℝ) :
    ‖x • v + y • w‖^2 = x^2 + y^2 := by
  have h : ⟪x • v,y • w⟫ = 0 := by rw [real_inner_smul_left,real_inner_smul_right,hvw]; ring
  rw [sq,norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ h,← sq,← sq,
    norm_smul,norm_smul,hv,hw,mul_one,mul_one,Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,sq_abs]

theorem row_add (v w : Vec n) (ω : Fin n → ℝ) :
    rowForm (v+w) ω = rowForm v ω + rowForm w ω := by
  change (∑ i, (v i+w i)*ω i) = _
  simp only [rowForm,add_mul,sum_add_distrib]

def twoBands (v w : Vec n) (a b s t : ℝ) : Set (Fin n → ℝ) :=
  {ω | |rowForm v ω-a| ≤ s ∧ |rowForm w ω-b| ≤ t}

theorem joint_ball_cut (h : TorusBound μ B c) (hc : 0 < c) (hr : Regular p L)
    (hvL : v ∈ L) (hwL : w ∈ L) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (hvw : ⟪v,w⟫ = 0)
    (a b : ℝ) (hs : 0 < s) (ht : 0 < t)
    (hs' : upperScale B*err p.b n ≤ s) (ht' : upperScale B*err p.b n ≤ t) :
    (productLaw μ (Fin n)).real (twoBands v w a b s t) ≤
      256*(√(π/gaussRate p c))^2*s*t + 4*err (flatRate p c) n := by
  let f := fun (ω : Fin n → ℝ) (z : ℝ × ℝ) =>
    z.1*(rowForm v ω-a) + z.2*(rowForm w ω-b)
  let D := bandBox s ×ˢ bandBox t
  let m := (volume : Measure ℝ).prod (volume : Measure ℝ)
  have hm : Measurable (Function.uncurry f) := by unfold f Function.uncurry rowForm; fun_prop
  have hS : MeasurableSet (twoBands v w a b s t) := by
    change MeasurableSet ({ω | |rowForm v ω-a| ≤ s} ∩ {ω | |rowForm w ω-b| ≤ t})
    unfold rowForm
    exact (measurableSet_le (by fun_prop) measurable_const).inter
      (measurableSet_le (by fun_prop) measurable_const)
  have hf : m D ≠ ⊤ := by
    unfold D m bandBox
    rw [Measure.prod_prod,Real.volume_Ioc,Real.volume_Ioc]
    finiteness
  have hmD : m.real D = 1/(8*s)*(1/(8*t)) := by
    rw [show m.real D = _ from measureReal_prod_prod (bandBox s) (bandBox t),
      band_volume hs,band_volume ht]
  have hp : 0 < m.real D := by rw [hmD]; positivity
  have hclose : ∀ ω ∈ twoBands v w a b s t, ∀ z ∈ D, |2*π*f ω z| ≤ 1 := by
    intro ω hω z hz
    unfold f
    rw [mul_add]
    apply (abs_add_le _ _).trans
    exact (add_le_add (phase_close hs hz.1 hω.1) (phase_close ht hz.2 hω.2)).trans (by norm_num)
  let g := fun r : ℝ => exp (-gaussRate p c*r^2)
  have hg : Integrable g := integrable_exp_neg_mul_sq (gaussRate_pos p hc)
  have hh : ∀ z ∈ D, ∀ r ∈ D,
      (∫ ω, cos (2*π*(f ω z-f ω r)) ∂productLaw μ (Fin n)) ≤
        g (z-r).1*g (z-r).2 + err (flatRate p c) n := by
    intro z hz r hr'
    let x := z.1-r.1
    let y := z.2-r.2
    have hx : 2*upperScale B*|x| ≤ exp (p.b*n)/2 := in_regular_range hs hs' hz.1 hr'.1
    have hy : 2*upperScale B*|y| ≤ exp (p.b*n)/2 := in_regular_range ht ht' hz.2 hr'.2
    have hN : 2*upperScale B*‖x • v+y • w‖ ≤ exp (p.b*n) := by
      have hle := norm_add_le (x • v) (y • w)
      rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,hv,hw,mul_one,mul_one] at hle
      linarith [mul_le_mul_of_nonneg_left hle (scale_pos B).le]
    have h' := shifted_cos h hc hr (L.add_mem (L.smul_mem x hvL) (L.smul_mem y hwL)) hN (a*x+b*y)
    rw [orthogonal_sq hv hw hvw,mul_add,Real.exp_add] at h'
    have he : ∀ ω, f ω z-f ω r = rowForm (x • v+y • w) ω-(a*x+b*y) := by
      intro ω
      rw [row_add,row_smul,row_smul]
      unfold f x y
      ring
    simp_rw [he]
    exact h'
  have h' := smoothing (productLaw μ (Fin n)) m D
    (measurableSet_Ioc.prod measurableSet_Ioc) hf hp f hm hS hclose
    (hg.mul_prod hg) (fun _ => mul_nonneg (exp_pos _).le (exp_pos _).le) hh
  unfold m at h' hmD
  rw [integral_prod_mul g g,hmD] at h'
  unfold g at h'
  rw [integral_gaussian] at h'
  exact h'.trans (le_of_eq (by field_simp; ring))

theorem joint_ball (h : TorusBound μ B c) (hc : 0 < c) (hr : Regular p L)
    (hvL : v ∈ L) (hwL : w ∈ L) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) (hvw : ⟪v,w⟫ = 0)
    (a b : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) (hs' : s ≤ 1) (ht' : t ≤ 1) :
    (productLaw μ (Fin n)).real (twoBands v w a b s t) ≤
      256*(√(π/gaussRate p c))^2*(s*t+(2*upperScale B+(upperScale B)^2)*err p.b n) +
      4*err (flatRate p c) n := by
  let r := upperScale B*err p.b n
  have hr' : 0 < r := mul_pos (scale_pos B) (err_pos _ _)
  have h' := joint_ball_cut h hc hr hvL hwL hv hw hvw a b
    (add_pos_of_nonneg_of_pos hs hr') (add_pos_of_nonneg_of_pos ht hr')
    (le_add_of_nonneg_left hs) (le_add_of_nonneg_left ht)
  have he := err_le_one p.positive.2.2.2.2.le (Nat.cast_nonneg (α := ℝ) n)
  have he' := err_pos p.b n
  have hr2 : r^2 ≤ upperScale B^2*err p.b n := by
    unfold r
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg _)
  have hst : (s+r)*(t+r) ≤ s*t+(2*upperScale B+(upperScale B)^2)*err p.b n := by
    apply le_trans (b := s*t+2*r+upperScale B^2*err p.b n) (by nlinarith)
    unfold r
    exact le_of_eq (by ring)
  apply le_trans _ (h'.trans ?_)
  · exact measureReal_mono (fun _ hx => ⟨le_trans hx.1 (le_add_of_nonneg_right hr'.le),
      le_trans hx.2 (le_add_of_nonneg_right hr'.le)⟩) (measure_ne_top _ _)
  rw [mul_assoc _ (s+r)]
  exact add_le_add (mul_le_mul_of_nonneg_left hst (by positivity)) le_rfl
end TwoPoint
