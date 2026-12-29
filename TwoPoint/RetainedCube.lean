import TwoPoint.CubeGeometry

/-! The retained regions in Lemma 12.5. The regularity constants are
relaxed uniformly over the entire cube. -/
noncomputable section
open Real MeasureTheory Filter
namespace TwoPoint
variable {B C s α N K m t M : ℝ} {d l r : ℕ}

def retainedCube (ν : EntryLaw B) (C N K m t M : ℝ) (Z : RawFrame d l r) :=
  {W : RawFrame d l r | frameSize (W-Z) ≤ 4*N*t^2 ∧
    FrameRegular N (K+2) (m/4) W.1 ∧ err (2*C) N*M/8 ≤ rawWeight ν N (4*t) W}

theorem retained_measurable (ν : EntryLaw B) (C N K m t M : ℝ) (Z : RawFrame d l r) :
    MeasurableSet (retainedCube ν C N K m t M Z) := by
  unfold retainedCube
  simp only [Set.ofPred_and]
  exact (measurableSet_le (frameSize_continuous.comp
    (show Continuous (fun W => W-Z) by fun_prop)).measurable measurable_const).inter
    (((frameRegular_closed _ _ _).measurableSet.preimage measurable_fst).inter
      (measurableSet_le measurable_const (rawWeight_measurable ν N (4*t))))

def CenterAt (ν : EntryLaw B) (N K m t M : ℝ) (Z : RawFrame d l r) :=
  frameSize Z ≤ (r:ℝ)*(d+l) ∧ FrameRegular N K m Z.1 ∧ M ≤ rawWeight ν N (2*t) Z

def localMass (r d l : ℕ) (t : ℝ) := (cubePrice*exp (-1)*t)^(r*(d+l))/2

theorem localMass_pos (r d l : ℕ) (ht : 0 < t) : 0 < localMass r d l t := by
  have := cubePrice_pos
  unfold localMass
  positivity

set_option maxHeartbeats 600000 in
theorem RectangleControl.retained_mass (H : RectangleControl B C s α)
    (ν : EntryLaw B) (Z : RawFrame d l r) (hN : 0 < N) (ht : 0 < t) (ht' : t ≤ 1)
    (htm : 16*t^2 ≤ m) (he : (d:ℝ)+l = N) (hr : r ≤ 2) (hM : 0 < M)
    (hsmall : err 1 ((l:ℝ)*d) ≤ M/8) (hZ : CenterAt ν N K m t M Z) :
    localMass r d l t ≤ (frameLaw d l r).real (retainedCube ν C N K m t M Z) := by
  apply cube_mass ht ht' Z hZ.1 (retained_measurable _ _ _ _ _ _ _ _)
  apply (H.retain ν Z hN ht he hr hM hsmall hZ.2.2).trans
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  filter_upwards [cube_moves d l r] with U hU
  intro h
  refine ⟨?_,regular_cube hZ.2.1 hU.1 hr (by linarith [Nat.cast_nonneg (α := ℝ) l])
    ht ht' htm,h⟩
  rw [add_sub_cancel_left,frameSize_smul]
  have hr' : (r:ℝ) ≤ 2 := by exact_mod_cast hr
  have hu := cubeSize_bound hU.1 hU.2
  rw [he] at hu
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (hu.trans
    (mul_le_mul_of_nonneg_right (by linarith) hN.le)) (sq_nonneg _)

theorem retained_disjoint (ν : EntryLaw B) (C N K m t M : ℝ) {Z W : RawFrame d l r}
    (h : 16*N*t^2 < frameSize (Z-W)) :
    Disjoint (retainedCube ν C N K m t M Z) (retainedCube ν C N K m t M W) := by
  apply Set.disjoint_left.mpr
  intro U hz hw
  exact h.not_ge ((frameSize_separation hz.1 hw.1).trans (by exact le_of_eq (by ring)))

end TwoPoint
