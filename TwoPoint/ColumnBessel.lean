import TwoPoint.TranslatedBessel
/-! Damping in terms of the squared spectral coefficients. This
argument uses only the entry law and works after any fixed shift. -/
noncomputable section
open MeasureTheory Real Filter Finset
open scoped RealInnerProductSpace
namespace TwoPoint.Uniform
variable {B d c : ℝ} {n : ℕ}

theorem scalar_damping (ν : EntryLaw B) (hd : 0 < d) (hd' : d ≤ projectionScale B) :
    DampingLaw ν.μ d (smallConst B*d/8) := by
  have hc := (smallConst_bounds B).1
  have h₁ : d ≤ 1 := hd'.trans (inv_le_one_of_one_le₀ (by linarith [sq_nonneg B]))
  have hh : smallConst B ≤ ν.μ.real {x | 1/2 < |x|} := by
    have h := ν.atom_interval 0
    simp only [sub_zero] at h
    rw [show {x : ℝ | 1/2 < |x|} = {x : ℝ | |x| ≤ 1/2}ᶜ by ext; simp,
      measureReal_compl (measurableSet_le (by fun_prop) measurable_const),probReal_univ]
    linarith
  refine ⟨hd,by positivity,?_,fun _ ha ha' => diagonal_damping _ hh hd.le h₁ ha ha'⟩
  intro t
  obtain ⟨hi,he⟩ := ν.exp_integral (-4*d*t)
  refine ⟨hi,he.trans (exp_le_exp.mpr ?_)⟩
  unfold projectionScale at hd'
  rw [← one_div,le_div_iff₀ (by positivity)] at hd'
  have h₂ : 64*B^2*d ≤ 1 := by linarith
  linarith [mul_le_mul_of_nonneg_right h₂ (show 0 ≤ d*t^2 by positivity),
    show 0 ≤ d*t^2 by positivity]

def columns (e : OrthonormalBasis (Fin n) ℝ (Vec n)) (f : Fin n → ℝ) (i : Fin n) :=
  multiplier e f (axis i)

variable (e : OrthonormalBasis (Fin n) ℝ (Vec n)) (f : Fin n → ℝ)

theorem columns_energy : energy (columns e f) = ∑ j, (f j)^2 := by
  simp_rw [energy,columns,multiplier_norm]
  exact mass_basis _ _

theorem columns_map (X : Col n) : synthesis (columns e f) X = multiplier e f (column X) := by
  have hx : ∑ i, X i • axis i = column X := by
    ext j
    rw [sum_coord]
    simp [axis,column]
  rw [synthesis,← hx,map_sum]
  simp only [columns,map_smul]

theorem columns_contract (h : ∀ j, |f j| ≤ 1) : BesselFamily (columns e f) := by
  intro y
  have he (i : Fin n) : ⟪columns e f i,y⟫ = multiplier e f y i := by
    rw [columns,← multiplier_symmetric,axis_inner]
  simp_rw [he,coord_energy]
  exact pow_le_pow_left₀ (norm_nonneg _) ((multiplier_bound e zero_le_one h y).trans_eq
    (one_mul _)) 2

def dampRate (B c : ℝ) := smallConst B*min c (projectionScale B)/8/3
theorem dampRate_pos (B : ℝ) (hc : 0 < c) : 0 < dampRate B c := by
  have := (smallConst_bounds B).1
  have := projectionScale_pos B
  unfold dampRate
  positivity

theorem column_damping (ν : EntryLaw B) (hc : 0 < c)
    (h : ∀ j, |f j| ≤ 1) (y : Vec n) :
    (∫ X, exp (-c*‖multiplier e f (column X)+y‖^2) ∂ν.cols n) ≤
      exp (-dampRate B c*(∑ j, (f j)^2)) := by
  have hp := lt_min hc (projectionScale_pos B)
  have hh := translated_bessel (scalar_damping ν hp (min_le_right _ _))
    (columns e f) (columns_contract e f h) y
  simp_rw [columns_map,columns_energy] at hh
  apply le_trans _ hh
  have ht := (multiplier e f).continuous_of_finiteDimensional.comp column_continuous
  apply integral_mono (damping_integrable (ht.add continuous_const) hc.le)
    (damping_integrable (ht.add continuous_const) hp.le)
  intro X
  exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) (sq_nonneg _))
end TwoPoint.Uniform
