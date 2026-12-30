import TwoPoint.FixedMove
import TwoPoint.FramePacking
/-! The retained mass and the packing count, with a smaller cube
inside the same separation radius as in the two-column argument. -/
noncomputable section
open Real MeasureTheory Filter Finset
open scoped RealInnerProductSpace
namespace TwoPoint.Uniform.Many
variable {B C s α N K m t M R A : ℝ} {d l r : ℕ} {ι : Type*}

theorem regular_cube {X U : Fin d → Vec r} (hX : FrameRegular N K m X)
    (hu : ∀ i, ‖U i‖ ≤ 2) (hd : (d:ℝ) ≤ N)
    (ht : 0 < t) (ht' : t ≤ 1) (htm : 16*t^2 ≤ m) :
    FrameRegular N (K+2) (m/4) (X+t • U) := by
  have hn := (Nat.cast_nonneg (α := ℝ) d).trans hd
  constructor
  · intro i
    change ‖X i+t • U i‖ ≤ _
    apply (norm_add_le _ _).trans
    rw [norm_smul,Real.norm_of_nonneg ht.le]
    exact add_le_add (hX.1 i) ((mul_le_of_le_one_left (norm_nonneg _) ht').trans (hu i))
  · intro v
    have h (i) : ⟪X i,v⟫^2 ≤ 2*⟪(X+t • U) i,v⟫^2 + 8*t^2*‖v‖^2 := by
      have ha := (abs_real_inner_le_norm (U i) v).trans
        (mul_le_mul_of_nonneg_right (hu i) (norm_nonneg _))
      have hs := pow_le_pow_left₀ (abs_nonneg _) ha 2
      rw [sq_abs] at hs
      simp only [Pi.add_apply,Pi.smul_apply,inner_add_left,real_inner_smul_left]
      linarith [mul_le_mul_of_nonneg_left hs (sq_nonneg t),sq_nonneg (⟪X i,v⟫+2*t*⟪U i,v⟫)]
    have hh := (hX.2 v).trans (sum_le_sum fun i _ => h i)
    rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin] at hh
    linarith [mul_le_mul_of_nonneg_right hd (by positivity : 0 ≤ 8*t^2*‖v‖^2),
      mul_le_mul_of_nonneg_right htm (by positivity : 0 ≤ N*‖v‖^2)]

set_option maxHeartbeats 600000 in
theorem retained_mass (H : RectangleControl B C s α)
    (ν : EntryLaw B) (Z : RawFrame d l r) (hN : 0 < N) (ht : 0 < t) (ht' : t ≤ 1)
    (htm : 16*t^2 ≤ m) (he : (d:ℝ)+l = N) (hM : 0 < M)
    (hsmall : err 1 ((l:ℝ)*d) ≤ M/8) (hZ : CenterAt ν N K m t M Z) :
    localMass r d l (t/factor r) ≤ (frameLaw d l r).real (retainedCube ν C N K m t M Z) := by
  have hf := factor_pos r
  have hp : 0 < t/factor r := by positivity
  have hh := (div_le_self ht.le (factor_one r)).trans ht'
  apply cube_mass hp hh Z hZ.1 (retained_measurable _ _ _ _ _ _ _ _)
  apply (retained H ν Z hN ht he hM hsmall hZ.2.2).trans
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  filter_upwards [cube_moves d l r] with U hU
  intro h
  refine ⟨?_,?_,h⟩
  · rw [add_sub_cancel_left,frameSize_smul,div_pow,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    have hu := cubeSize_bound hU.1 hU.2
    rw [he] at hu
    have hl := hu.trans (mul_le_mul_of_nonneg_right (rank_square r) hN.le)
    linarith [mul_le_mul_of_nonneg_left hl (sq_nonneg t),
      show 0 ≤ N*t^2*(factor r)^2 by positivity]
  rw [div_eq_mul_inv t,← smul_smul,Prod.fst_add,Prod.smul_fst,Prod.smul_fst]
  apply regular_cube hZ.2.1 _ (by linarith [Nat.cast_nonneg (α := ℝ) l]) ht ht' htm
  intro i
  rw [Pi.smul_apply,norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_le_iff₀ hf]
  exact le_of_sq_le_sq ((cubeRow_bound (hU.1 i)).trans (by nlinarith [rank_square r])) (by positivity)

theorem frame_count (H : RectangleControl B C s α)
    (ν : EntryLaw B) (Z : ι → RawFrame d l r) (J : Finset ι)
    (hN : 0 < N) (ht : 0 < t) (ht' : t ≤ 1)
    (htm : 16*t^2 ≤ m) (he : (d:ℝ)+l = N) (hM : 0 < M)
    (hsmall : err 1 ((l:ℝ)*d) ≤ M/8)
    (hZ : ∀ i ∈ J, CenterAt ν N K m t M (Z i))
    (hsep : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → 16*N*t^2 < frameSize (Z i-Z j))
    {E : Set (Fin d → Vec r)} (hE : MeasurableSet E)
    (hbad : (gaussianColumns d r).real E ≤ err A N)
    (hsec : (∫ W in goodRegion l N (K+2) (m/4) E,
      rawWeight ν N (4*t) W ^ 2 ∂frameLaw d l r) ≤ R) :
    (J.card:ℝ) ≤ (err A N + R/(err (2*C) N*M/8)^2)/localMass r d l (t/factor r) := by
  let μ := frameLaw d l r
  let S := goodRegion l N (K+2) (m/4) E
  have hs : MeasurableSet S := goodRegion_measurable hE
  let G := S.indicator (rawWeight ν N (4*t))
  let F := fun W : RawFrame d l r => rawWeight ν N (4*t) W ^ 2
  have heq : (fun W => G W ^ 2) = S.indicator F := by
    funext W
    by_cases hw : W ∈ S
    · simp only [G,F,Set.indicator_of_mem hw]
    · simp [G,hw]
  let D := (Prod.fst : RawFrame d l r → _) ⁻¹' E
  let Q := fun i => retainedCube ν C N K m t M (Z i)
  apply frame_packing μ J Q D G (localMass_pos r d l (div_pos ht (factor_pos r)))
    (by have := err_pos (2*C) N; positivity)
  · exact fun i hi j hj hij => retained_disjoint _ _ _ _ _ _ _ (hsep i hi j hj hij)
  · exact fun _ _ => retained_measurable _ _ _ _ _ _ _ _
  · exact fun i hi => retained_mass H ν (Z i) hN ht ht' htm he hM hsmall (hZ i hi)
  · have hh : MeasurePreserving Prod.fst μ (gaussianColumns d r) := measurePreserving_fst
    unfold D
    rw [Measure.real_def,hh.measure_preimage hE.nullMeasurableSet]
    exact hbad
  · rw [heq]
    exact (rawWeight_square ν hN (4*t)).indicator hs
  · intro i _ W hW hw
    have hx : W ∈ S := ⟨hw,hW.2.1⟩
    rw [show G W = rawWeight ν N (4*t) W from Set.indicator_of_mem hx _]
    exact hW.2.2
  · change (∫ W, (fun V => G V ^ 2) W ∂μ) ≤ R
    rw [heq,integral_indicator hs]
    exact hsec
end TwoPoint.Uniform.Many
