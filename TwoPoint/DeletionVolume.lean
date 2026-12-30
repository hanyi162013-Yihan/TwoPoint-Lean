import TwoPoint.EllipseBranch
/-! Lemma 4.1, k = 2. The volume constant depends only on the
deletion budget. P can be any bound for the product of two different
scale factors, in particular the product of the two largest. -/
noncomputable section
open MeasureTheory Real Finset
namespace TwoPoint.Uniform.Plane
variable {ι : Type*} [DecidableEq ι] (I : Finset ι) (f g : ι → ℝ) {δ W : ℝ}

def tree : ℕ → ℝ := Nat.rec 4 fun m t => 8+4*(m+1:ℝ)*t

theorem tree_zero : tree 0 = 4 := rfl
theorem tree_step (m : ℕ) : tree (m+1) = 8+4*(m+1:ℝ)*tree m := rfl

theorem tree_pos (m : ℕ) : 0 < tree m := by
  induction m with
  | zero => rw [tree_zero]; norm_num
  | succ m _ => rw [tree_step]; positivity

theorem ellipses_volume (hd : 0 < δ) (hw : 0 ≤ W) (m : ℕ) :
    volume (ellipses I f g m δ W) ≤ ENNReal.ofReal (tree m * W / δ) := by
  induction m generalizing I with
  | zero =>
    by_cases h : δ^2 ≤ det I f g
    · rw [tree_zero]
      apply le_trans _ (ellipse_volume I f g hd hw h)
      apply measure_mono
      rintro z ⟨J,hJ,hc,_,hz⟩
      have h' := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (Nat.eq_zero_of_le_zero hc))
      rwa [show I = J from Subset.antisymm h' hJ]
    have he : ellipses I f g 0 δ W = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      rintro z ⟨J,hJ,_,hj,_⟩
      exact h (hj.trans (det_mono I f g hJ))
    rw [he,measure_empty]
    exact zero_le
  | succ m ih =>
    by_cases h : δ^2 ≤ det I f g
    swap
    · have he : ellipses I f g (m+1) δ W = ∅ := by
        apply Set.eq_empty_of_forall_notMem
        rintro z ⟨J,hJ,_,hj,_⟩
        exact h (hj.trans (det_mono I f g hJ))
      rw [he,measure_empty]
      exact zero_le
    have h₀ : 0 < det I f g := lt_of_lt_of_le (by positivity) h
    let H := heavy I f g (m+1)
    have hT := tree_pos m
    have hu : volume (⋃ i ∈ H, ellipses (I.erase i) f g m δ W) ≤
        ENNReal.ofReal ((4*(m+1:ℝ))*(tree m*W/δ)) := by
      apply (measure_biUnion_finset_le H _).trans
      apply (sum_le_sum fun i _ => ih (I.erase i)).trans
      rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity),sum_const,nsmul_eq_mul]
      have hc : (H.card:ℝ) ≤ 4*(m+1:ℝ) := by
        simpa only [Nat.cast_add,Nat.cast_one] using heavy_card I f g h₀ (m+1)
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hc (by positivity))
    apply (measure_mono (branch I f g h₀ m δ W)).trans
    apply (measure_union_le _ _).trans
    apply (add_le_add (ellipse_volume I f g hd (by positivity : 0 ≤ 2*W) h) hu).trans
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),tree_step]
    exact le_of_eq (by congr 1; ring)

def exceptional (a : ι → ℝ) (m : ℕ) (V l : ℝ) : Set (ℝ × ℝ) :=
  {z | ∃ J : Finset ι, J ⊆ I ∧ (I \ J).card ≤ m ∧
    regular J (fun i => a i*f i) (fun i => a i*g i) l ∧ form J f g z ≤ V^2}

theorem lemma41 (a : ι → ℝ) (m : ℕ) (V : ℝ) {l P : ℝ} (hl : 0 < l) (hP : 0 < P)
    (h : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → |a i*a j| ≤ P) :
    volume (exceptional I f g a m V l) ≤ ENNReal.ofReal (tree m*V^2/l*P) := by
  rw [show tree m*V^2/l*P = tree m*V^2/(l/P) by field_simp]
  apply le_trans _ (ellipses_volume I f g (div_pos hl hP) (sq_nonneg V) m)
  apply measure_mono
  rintro z ⟨J,hJ,hc,hs,hz⟩
  exact ⟨J,hJ,hc,scaled_lower J f g a hl hP (fun i hi j hj => h i (hJ hi) j (hJ hj)) hs,hz⟩
end TwoPoint.Uniform.Plane
