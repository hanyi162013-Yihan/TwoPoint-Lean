import TwoPoint.FresnelPrice
/-! Tensorization, one selected eigenvector at a time. -/
noncomputable section
open Real MeasureTheory Filter Finset
open scoped RealInnerProductSpace
namespace TwoPoint.Uniform.Fresnel
variable {n p : ℕ} {B D c a b h U : ℝ} {z : ℂ} {μ : Measure (Col n)}
  {v w : Vec n} {F : Col n → ℂ}

def pick (v : Vec n) (X : Col n) : ℝ := ⟪v,column X⟫
theorem pick_cont (v : Vec n) : Continuous (pick v) :=
  continuous_const.inner (𝕜 := ℝ) column_continuous

def corr (μ : Measure (Col n)) (F : Col n → ℂ) (v : Vec n) :=
  ∫ X, F X * wave (pick v X) ∂μ

def insertPhase (w : Vec n) (z : ℂ) (h : ℝ) (p : ℕ) (y : ℝ) (X : Col n) :=
  ((h:ℂ)*((pick w X-y:ℝ):ℂ))^p * G z (pick w X-y)

theorem ft_shift (f : ℝ → ℂ) (y x : ℝ) :
    ft (fun t => f t*line (-y) t) x = ft f (x-y) := by
  unfold ft
  apply integral_congr_ae
  filter_upwards with t
  rw [mul_assoc,line,line,line,← wave_add,show t*(-y)+t*x = t*(x-y) by ring]

theorem corr_zero (μ : Measure (Col n)) (F : Col n → ℂ) :
    corr μ F 0 = ∫ X, F X ∂μ := by simp [corr,pick,wave]

theorem pick_shift (v w : Vec n) (t : ℝ) (X : Col n) :
    wave (pick (v+t • w) X) = wave (pick v X)*line (pick w X) t := by
  rw [pick,inner_add_left,real_inner_smul_left,wave_add]
  rfl

theorem int_corr (hF : Integrable F μ) (v : Vec n) :
    Integrable (fun X => F X * wave (pick v X)) μ := by
  have h : Continuous (fun X => wave (pick v X)) := by
    have := pick_cont v
    unfold wave
    fun_prop
  apply hF.norm.mono' (hF.aestronglyMeasurable.mul h.aestronglyMeasurable)
  exact Eventually.of_forall fun X => by simp [wave_norm]

theorem corr_fubini [IsFiniteMeasure μ] (hF : Integrable F μ)
    {f : ℝ → ℂ} (hi : Integrable f) (w v : Vec n) :
    Integrable (fun X => F X * ft f (pick w X)) μ ∧
    Integrable (fun t => f t*corr μ F (v+t • w)) ∧
    corr μ (fun X => F X * ft f (pick w X)) v = ∫ t, f t*corr μ F (v+t • w) := by
  let g := fun t X => f t*(F X*wave (pick (v+t • w) X))
  have h : Integrable (Function.uncurry g) (volume.prod μ) := by
    have he : Continuous (fun z : ℝ × Col n => wave (pick (v+z.1 • w) z.2)) := by
      unfold wave pick
      have := column_continuous (n := n)
      fun_prop
    have hj := hi.norm.mul_prod hF.norm
    have hg : Function.uncurry g = (fun z : ℝ × Col n => f z.1*F z.2) *
        (fun z => wave (pick (v+z.1 • w) z.2)) := by
      ext z
      simp [g,Function.uncurry,mul_assoc]
    rw [hg]
    apply hj.mono' ((hi.mul_prod hF).aestronglyMeasurable.mul he.aestronglyMeasurable)
    exact Eventually.of_forall fun z => by simp [wave_norm]
  have e₁ (t : ℝ) : (∫ X, g t X ∂μ) = f t*corr μ F (v+t • w) := by
    rw [corr,← integral_const_mul]
  have e₂ (X : Col n) : (∫ t, g t X) = F X*ft f (pick w X)*wave (pick v X) := by
    rw [ft,← integral_const_mul,← integral_mul_const]
    apply integral_congr_ae
    filter_upwards with t
    dsimp [g]
    rw [pick_shift]
    ring
  have hv := h.integral_prod_right
  have ht := h.integral_prod_left
  simp only [Function.uncurry_apply_pair,e₁,e₂] at hv ht
  refine ⟨?_,ht,?_⟩
  · have hi' := int_corr hv (-v)
    convert hi' using 1
    ext X
    unfold pick
    rw [mul_assoc,← wave_add,inner_neg_left,add_neg_cancel]
    simp [wave]
  unfold corr at e₁ ⊢
  simp_rw [← e₂,← e₁]
  exact (integral_integral_swap h).symm
end TwoPoint.Uniform.Fresnel
