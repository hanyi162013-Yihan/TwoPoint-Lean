import TwoPoint.TruncatedKernel
/-! All fixed positive moments in Lemma 2.4, including the twentieth
moment needed in the two-point argument. -/
noncomputable section
open MeasureTheory Real Finset Filter
namespace TwoPoint.Uniform
variable {B p : ℝ}

theorem lemma24_moment (B : ℝ) (hp : 0 < p) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ (s : Sample B) (N x y : ℝ), s.N ≤ N →
      Integrable (fun ω => kStar s N x y ω ^ p) s.μ ∧
      (∫ ω, kStar s N x y ω ^ p ∂s.μ) ≤ L := by
  obtain ⟨C,c,hC,hc,H⟩ := kStar_tail B
  have hCp : 0 < C := by linarith
  let d := ⌈p⌉₊
  let L := C * ∑' j, shellCost c d j
  refine ⟨max 1 L,le_max_left _ _,?_⟩
  intro s N x y hN
  let f := kStar s N x y
  let E := fun j : ℕ => {ω | (j:ℝ) ≤ f ω}
  have hm : Measurable f := kStar_measurable s N x y
  have hE (j) : MeasurableSet (E j) := measurableSet_le measurable_const hm
  let g := fun (j : ℕ) => (E j).indicator (fun _ => ((j:ℝ)+1)^(2*d))
  let J := range (s.n+3)
  let G := fun ω => ∑ j ∈ J, g j ω
  have hg (j) : Integrable (g j) s.μ := (integrable_const _).indicator (hE j)
  have hg₀ (j ω) : 0 ≤ g j ω := Set.indicator_nonneg (fun _ _ => by positivity) _
  have hG : Integrable G s.μ := integrable_finsetSum _ (fun j _ => hg j)
  have hbound (ω) : f ω ^ p ≤ G ω := by
    obtain ⟨hl,hu⟩ := kStar_bounds s N x y ω
    change 2 ≤ f ω at hl
    change f ω ≤ 2+s.N at hu
    let j := ⌊f ω⌋₊
    have hj : (j:ℝ) ≤ f ω := Nat.floor_le (by linarith)
    have hj' : j ∈ J := by
      apply mem_range.mpr
      have h : (j:ℝ) < (s.n:ℝ)+3 := by unfold Sample.N at *; linarith
      exact_mod_cast h
    apply le_trans _ (single_le_sum (f := fun l => g l ω) (fun l _ => hg₀ l ω) hj')
    unfold g
    rw [Set.indicator_of_mem (show ω ∈ E j from hj)]
    apply (Real.rpow_le_rpow (by linarith : 0 ≤ f ω) (Nat.lt_floor_add_one (f ω)).le hp.le).trans
    rw [← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le (by simp)
    have h : p ≤ (d:ℝ) := Nat.le_ceil p
    push_cast
    linarith
  have hi : Integrable (fun ω => f ω ^ p) s.μ := by
    apply hG.mono_nonneg (hm.pow_const _).aestronglyMeasurable _ (Eventually.of_forall hbound)
    exact Eventually.of_forall fun ω => rpow_nonneg
      (le_trans (by norm_num : (0:ℝ) ≤ 2) (kStar_bounds s N x y ω).1) _
  refine ⟨hi,(integral_mono hi hG hbound).trans (le_trans ?_ (le_max_right _ _))⟩
  have ht := (shell_summable hc d).sum_le_tsum J
    (fun j _ => mul_nonneg (by positivity) (err_pos _ _).le)
  apply le_trans _ (mul_le_mul_of_nonneg_left ht hCp.le)
  unfold G
  rw [integral_finsetSum _ (fun j _ => hg j),mul_sum]
  apply sum_le_sum
  intro j _
  unfold g
  rw [integral_indicator (hE j),setIntegral_const,smul_eq_mul]
  apply (mul_le_mul_of_nonneg_right (H s N x y j hN (by positivity)) (by positivity)).trans
  exact le_of_eq (by ac_rfl)

theorem twentieth_moment (B : ℝ) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ (s : Sample B) (N x y : ℝ), s.N ≤ N →
      Integrable (fun ω => kStar s N x y ω ^ (20:ℕ)) s.μ ∧
      (∫ ω, kStar s N x y ω ^ (20:ℕ) ∂s.μ) ≤ L := by
  simpa only [Real.rpow_natCast] using
    lemma24_moment B (p := ((20:ℕ):ℝ)) (by norm_num)
end TwoPoint.Uniform
