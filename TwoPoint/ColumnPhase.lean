import TwoPoint.TiltedPhase

/-! Step 1 of Lemma 3.3 with the actual iid column measure and
the exact Fourier convention. -/
noncomputable section
open MeasureTheory Real Filter Finset
open scoped RealInnerProductSpace
namespace TwoPoint
variable {B : ℝ} {n : ℕ}

def scalarPhase (R : Operator n) (j : Bits n) (z : Col n × Col n) (x : Col n) :=
  2*⟪slice (opposite j) x, ((2*π) • R) (slice j z.1 - slice j z.2)⟫

def innerChar (ν : EntryLaw B) (R : Operator n) (j : Bits n) (z : Col n × Col n) :=
  ‖∫ x, wave (scalarPhase R j z x) ∂ν.cols n‖

def quadraticChar (ν : EntryLaw B) (R : Operator n) (v : Vec n) :=
  ‖∫ x, qWave ((2*π) • R) v x ∂ν.cols n‖

variable (ν : EntryLaw B) (R : Operator n) (j : Bits n)
theorem innerChar_bound (z : Col n × Col n) : 0 ≤ innerChar ν R j z ∧ innerChar ν R j z ≤ 1 := by
  refine ⟨norm_nonneg _,(norm_integral_le_integral_norm _).trans ?_⟩
  simp [wave_norm]

theorem innerChar_measurable : StronglyMeasurable (innerChar ν R j) := by
  have ha : Continuous (fun w : (Col n × Col n) × Col n => slice (opposite j) w.2) :=
    (slice_continuous _).comp continuous_snd
  have hb : Continuous (fun w : (Col n × Col n) × Col n => slice j w.1.1 - slice j w.1.2) :=
    ((slice_continuous j).comp (continuous_fst.comp continuous_fst)).sub
      ((slice_continuous j).comp (continuous_snd.comp continuous_fst))
  have hc := ((2*π) • R).continuous_of_finiteDimensional.comp hb
  have hs : Continuous (Function.uncurry (fun z x => wave (scalarPhase R j z x))) :=
    wave_continuous.comp (continuous_const.mul (ha.inner (𝕜 := ℝ) hc))
  exact hs.stronglyMeasurable.integral_prod_right.norm

theorem scalarPhase_eq (z : Col n × Col n) (x : Col n) :
    scalarPhase R j z x = 2*π*rowForm
      (doubled (enabled (opposite j)) (R (slice j z.1-slice j z.2))) x := by
  let w := R (slice j z.1-slice j z.2)
  change 2*⟪slice (opposite j) x,(2*π) • w⟫ = _
  rw [real_inner_smul_right,real_inner_comm,slice_inner,mul_left_comm]
  congr 1
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  change 2*(slice (opposite j) w.ofLp i*x i) = doubled (enabled (opposite j)) w i*x i
  cases h : opposite j i <;> simp [slice,h,doubled,enabled,mul_assoc]

theorem column_decoupling (hs : ∀ x y, ⟪x,R y⟫ = ⟪R x,y⟫)
    {v : Vec n} (hv : ‖v‖ ≤ 1) :
    (quadraticChar ν R v)^2 ≤ tiltBound B *
      ∫ z, doubleTilt v j z*innerChar ν R j z ∂ν.twins n := by
  let T := (2*π) • R
  have ht : ∀ x y, ⟪x,T y⟫ = ⟪T x,y⟫ := by
    intro x y
    simp only [T,LinearMap.smul_apply,real_inner_smul_left,real_inner_smul_right,hs]
  unfold quadraticChar
  rw [qWave_split ν _ _ j]
  apply (weighted_decoupling (ν.cols n) (ν.cols n) T ht (slice (opposite j)) (slice j)
    (blockTilt v (opposite j)) (blockTilt v j) (tilt_memLp _ _ _) (splitPhase_memLp _ _ _ _)
    (splitPhase_product _ _ _ _)).trans
  apply mul_le_mul_of_nonneg_right (tilt_moment ν v (opposite j) hv (by decide : 2 ≤ 4))
  exact integral_nonneg fun z => mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (norm_nonneg _)

theorem innerChar_regular {p : Tolerances} {L : Submodule ℝ (Vec n)} (hr : Regular p L)
    {z : Col n × Col n} (hz : R (slice j z.1-slice j z.2) ∈ L)
    (hi : ((enabled j).card:ℝ) ≤ 2*p.μ*n)
    (ht : 4*upperScale B*‖R (slice j z.1-slice j z.2)‖ ≤ exp (p.b*n)) :
    innerChar ν R j z ≤ exp (-(smallConst B*(p.γ*p.ρ)^2)*‖R (slice j z.1-slice j z.2)‖^2) +
      err (flatRate p (smallConst B)) n := by
  unfold innerChar
  simp_rw [scalarPhase_eq]
  exact restricted_decay ν.direct_torus hr hz (by rwa [opposite_enabled,compl_compl]) ht
end TwoPoint
