import TwoPoint.LinearSelection

/-! A single measurable residual for both estimates on the same
deleted row. The auxiliary exceptional set need not be measurable. -/
noncomputable section
open MeasureTheory Real Set
namespace TwoPoint
variable {B : ℝ} (m : Sample B)

def Sample.columnSection (S : Set m.Data) (ω : m.Ω) (a : ℝ) : Set (Col m.n) :=
  {x | (ω,a,x) ∈ S}

theorem fiber_residual {S : Set m.Data} (hS : MeasurableSet S) (E : Set m.Ω)
    {G : m.Ω → ℝ} (hG : Integrable G m.μ) (h₀ : ∀ ω, 0 ≤ G ω) :
    ∃ F : m.Ω → ℝ, Integrable F m.μ ∧ (∀ ω, 0 ≤ F ω ∧ F ω ≤ 1) ∧
      m.dataLaw.real S ≤ m.μ.real E + (∫ ω, G ω ∂m.μ) + ∫ ω, F ω ∂m.μ ∧
      ∀ ω x, 0 ≤ x → (ω ∉ E → ∀ a, (m.law.cols m.n).real (m.columnSection S ω a) ≤ x+G ω) →
        F ω ≤ x := by
  let ν := m.law.μ.prod (m.law.cols m.n)
  let H := fun ω => ν.real (Prod.mk ω ⁻¹' S)
  let f := S.indicator (1 : m.Data → ℝ)
  have hi : Integrable f m.dataLaw := (integrable_const (1:ℝ)).indicator hS
  have heq : H = fun ω => ∫ y, f (ω,y) ∂ν := by
    funext ω
    exact (integral_indicator_one (μ := ν) (hS.preimage (measurable_const.prodMk measurable_id))).symm
  have hH : Integrable H m.μ := by rw [heq]; exact hi.integral_prod_left
  have htotal : m.dataLaw.real S = ∫ ω, H ω ∂m.μ := by
    rw [heq,← integral_prod f hi,integral_indicator_one hS]
  let V := toMeasurable m.μ E
  let Z := V.indicator (1 : m.Ω → ℝ)
  have hm := measurableSet_toMeasurable m.μ E
  have hZ : Integrable Z m.μ := (integrable_const (1:ℝ)).indicator hm
  have hz : ∀ ω, 0 ≤ Z ω := fun _ => indicator_nonneg (fun _ _ => zero_le_one) _
  have hv : (∫ ω, Z ω ∂m.μ) = m.μ.real E := by
    rw [integral_indicator_one hm,Measure.real_def,measure_toMeasurable]
    rfl
  let F := fun ω => max 0 (H ω-(Z ω+G ω))
  have hF : Integrable F m.μ := (integrable_const 0).sup (hH.sub (hZ.add hG))
  have h1 (ω : m.Ω) : H ω ≤ 1 := measureReal_le_one
  refine ⟨F,hF,fun ω => ⟨le_max_left _ _,max_le zero_le_one
    ((sub_le_self _ (add_nonneg (hz ω) (h₀ ω))).trans (h1 ω))⟩,?_,?_⟩
  · rw [htotal,← hv,← integral_add hZ hG,← integral_add (show Integrable (fun x => Z x + G x) m.μ from hZ.add hG) hF]
    apply integral_mono hH ((hZ.add hG).add hF)
    intro ω
    exact sub_le_iff_le_add'.mp (le_max_right 0 (H ω-(Z ω+G ω)))
  · intro ω x hx h
    refine max_le hx (sub_le_iff_le_add.mpr ?_)
    by_cases hw : ω ∈ E
    · have he : Z ω = 1 := indicator_of_mem (subset_toMeasurable m.μ E hw) _
      linarith [h1 ω,h₀ ω]
    have hm' : MeasurableSet (Prod.mk ω ⁻¹' S) :=
      hS.preimage (measurable_const.prodMk measurable_id)
    have hh : H ω ≤ x+G ω := product_probability hm' (add_nonneg hx (h₀ ω)) (h hw)
    linarith [hz ω]

theorem tested_fiber {S : Set m.Data} (hS : MeasurableSet S) (E : Set m.Ω)
    {G W U : m.Ω → ℝ} (hG : Integrable G m.μ) (h₀ : ∀ ω, 0 ≤ G ω)
    (hU : Integrable U m.μ) (hu : ∀ ω, 0 ≤ U ω) (hw : ∀ ω, 0 < W ω)
    {z A x bad : ℝ} (hx : 0 ≤ x) (hA : 4/3*(∫ ω, U ω ∂m.μ) ≤ A)
    (hz : z ≤ bad+4/3*m.dataLaw.real S)
    (h : ∀ ω ∉ E, ∀ a, (m.law.cols m.n).real (m.columnSection S ω a) ≤
        U ω*(x*W ω^(7/8:ℝ))+G ω ∧
      (m.law.cols m.n).real (m.columnSection S ω a) ≤ U ω*(W ω)⁻¹+G ω) :
    Tested m (z-(bad+4/3*(m.μ.real E+∫ ω, G ω ∂m.μ))) x A := by
  obtain ⟨F,hF,_,hf,hb⟩ := fiber_residual m hS E hG h₀
  refine ⟨fun ω => 4/3*F ω,fun ω => 4/3*U ω,W,hF.const_mul _,hU.const_mul _,?_,?_,?_⟩
  · rw [integral_const_mul]; exact hA
  · rw [integral_const_mul]; linarith
  intro ω
  have := hu ω
  have := hw ω
  refine ⟨by positivity,hw ω,?_,?_⟩
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hb ω _ (by positivity) (fun he a => (h ω he a).1))
      (by norm_num)
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hb ω _ (by positivity) (fun he a => (h ω he a).2))
      (by norm_num)
end TwoPoint
