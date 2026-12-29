import TwoPoint.RetainedCube

/-! Packing with one global exceptional set in (12.5). We allow the
centers to be indexed by any type, for reuse in the simultaneous cover. -/
noncomputable section
open MeasureTheory Real Finset Filter
namespace TwoPoint
variable {B C s α N K m t M R A : ℝ} {d l r : ℕ} {ι : Type*}

theorem RectangleControl.frame_count (H : RectangleControl B C s α)
    (ν : EntryLaw B) (Z : ι → RawFrame d l r) (J : Finset ι)
    (hN : 0 < N) (ht : 0 < t) (ht' : t ≤ 1)
    (htm : 16*t^2 ≤ m) (he : (d:ℝ)+l = N) (hr : r ≤ 2) (hM : 0 < M)
    (hsmall : err 1 ((l:ℝ)*d) ≤ M/8)
    (hZ : ∀ i ∈ J, CenterAt ν N K m t M (Z i))
    (hsep : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → 16*N*t^2 < frameSize (Z i-Z j))
    {E : Set (Fin d → Vec r)} (hE : MeasurableSet E)
    (hbad : (gaussianColumns d r).real E ≤ err A N)
    (hsec : (∫ W in goodRegion l N (K+2) (m/4) E,
      rawWeight ν N (4*t) W ^ 2 ∂frameLaw d l r) ≤ R) :
    (J.card:ℝ) ≤ (err A N + R/(err (2*C) N*M/8)^2)/localMass r d l t := by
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
  apply frame_packing μ J Q D G (localMass_pos r d l ht)
    (by have := err_pos (2*C) N; positivity)
  · exact fun i hi j hj hij => retained_disjoint _ _ _ _ _ _ _ (hsep i hi j hj hij)
  · exact fun _ _ => retained_measurable _ _ _ _ _ _ _ _
  · exact fun i hi => H.retained_mass ν (Z i) hN ht ht' htm he hr hM hsmall (hZ i hi)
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

theorem bounded_packing_cover (Z : ι → RawFrame d l r) {b : ℝ} (hb : 0 ≤ b)
    (hp : ∀ J : Finset ι,
      (∀ i ∈ J, ∀ j ∈ J, i ≠ j → b < frameSize (Z i - Z j)) → (J.card:ℝ) ≤ R) :
    ∃ J : Finset ι, (J.card:ℝ) ≤ R ∧ ∀ i, ∃ j ∈ J, frameSize (Z i-Z j) ≤ b := by
  classical
  by_contra! h
  have aux : ∀ k : ℕ, ∃ J : Finset ι, J.card = k ∧
      ∀ i ∈ J, ∀ j ∈ J, i ≠ j → b < frameSize (Z i-Z j) := by
    intro k
    induction k with
    | zero => exact ⟨∅,rfl,by simp⟩
    | succ k ih =>
      obtain ⟨J,hJ,hsep⟩ := ih
      obtain ⟨i,hi⟩ := h J (hp J hsep)
      have hx : i ∉ J := by
        intro hm
        have hh := hi i hm
        simp [frameSize,energy] at hh
        exact hh.not_ge hb
      refine ⟨insert i J,by rw [card_insert_of_notMem hx,hJ],?_⟩
      intro x hx' y hy' hxy
      rcases mem_insert.mp hx' with rfl|hx'' <;> rcases mem_insert.mp hy' with rfl|hy''
      · contradiction
      · exact hi _ hy''
      · rw [frameSize_comm]; exact hi _ hx''
      · exact hsep _ hx'' _ hy'' hxy
  obtain ⟨J,hJ,hsep⟩ := aux (⌊R⌋₊+1)
  have hle := hp J hsep
  rw [hJ,Nat.cast_add,Nat.cast_one] at hle
  exact (Nat.lt_floor_add_one _).not_ge hle
end TwoPoint
