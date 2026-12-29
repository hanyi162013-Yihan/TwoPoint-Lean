import TwoPoint.CubeWeight

/-! Regularity and separation in the unscaled Gaussian frame space. -/
noncomputable section
open Real MeasureTheory Finset Filter
open scoped RealInnerProductSpace
namespace TwoPoint
variable {n d l r : ℕ} {N K m t : ℝ}

theorem frameSize_continuous : Continuous (frameSize (d := d) (l := l) (r := r)) := by
  unfold frameSize energy
  fun_prop

theorem frameSize_sub (Z W : RawFrame d l r) :
    frameSize (Z-W) ≤ 2*frameSize Z + 2*frameSize W := by
  have h₁ := energy_perturb Z.1 W.1 (-1)
  have h₂ := energy_perturb Z.2 W.2 (-1)
  simp only [neg_one_smul,← sub_eq_add_neg,neg_sq,one_pow,mul_one] at h₁ h₂
  change energy (Z.1-W.1)+energy (Z.2-W.2) ≤ _
  unfold frameSize
  linarith

theorem frameSize_comm (Z W : RawFrame d l r) :
    frameSize (Z-W) = frameSize (W-Z) := by
  simp [frameSize,energy,norm_sub_rev]

theorem frameSize_smul (Z : RawFrame d l r) (t : ℝ) :
    frameSize (t • Z) = t^2*frameSize Z := by
  simp only [frameSize,energy,Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,norm_smul,
    Real.norm_eq_abs,mul_pow,sq_abs,← mul_sum,mul_add]

theorem frameSize_separation {Z W U : RawFrame d l r} {b : ℝ} (h₁ : frameSize (U-Z) ≤ b)
    (h₂ : frameSize (U-W) ≤ b) : frameSize (Z-W) ≤ 4*b := by
  have h := frameSize_sub (U-W) (U-Z)
  rw [sub_sub_sub_cancel_left] at h
  linarith

theorem cubeRow_bound {x : Vec r} (h : ∀ j, |x j| ≤ 1) : ‖x‖^2 ≤ r := by
  rw [← coord_energy]
  have he (j) : x j ^ 2 ≤ 1 := by
    rw [← sq_abs]
    exact pow_le_one₀ (abs_nonneg _) (h j)
  simpa using (sum_le_sum (s := univ) fun j _ => he j)

theorem cubeEnergy_bound {V : Fin n → Vec r} (h : ∀ i j, |V i j| ≤ 1) :
    energy V ≤ (n:ℝ)*r := by
  simpa [energy] using (sum_le_sum (s := univ) fun i _ => cubeRow_bound (h i))

theorem cubeSize_bound {U : RawFrame d l r} (h₁ : ∀ i j, |U.1 i j| ≤ 1)
    (h₂ : ∀ j i, |U.2 j i| ≤ 1) : frameSize U ≤ (r:ℝ)*(d+l) := by
  unfold frameSize
  linarith [cubeEnergy_bound h₁,cubeEnergy_bound h₂]

theorem regular_cube {X U : Fin d → Vec r} (hX : FrameRegular N K m X)
    (hU : ∀ i j, |U i j| ≤ 1) (hr : r ≤ 2) (hd : (d:ℝ) ≤ N)
    (ht : 0 < t) (ht' : t ≤ 1) (htm : 16*t^2 ≤ m) :
    FrameRegular N (K+2) (m/4) (X+t • U) := by
  have hn := (Nat.cast_nonneg (α := ℝ) d).trans hd
  have hr' : (r:ℝ) ≤ 2 := by exact_mod_cast hr
  have hu (i) : ‖U i‖ ≤ 2 := le_of_sq_le_sq
    ((cubeRow_bound (hU i)).trans (by linarith)) (by norm_num)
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
end TwoPoint
