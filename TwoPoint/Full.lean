import TwoPoint.Bulk
import TwoPoint.Powers

/-! The full-spectrum route through §§6 and 8. It does not use
the local semicircle estimate or the two-point product iteration. -/
noncomputable section
open MeasureTheory Set
namespace TwoPoint
variable {B K : ℝ}

theorem full_split (s : Sample B) (K v ε : ℝ) :
    s.gap univ ε ⊆ (s.outside K ∪ s.hit 0 v) ∪
      (s.closeEig ε ∪ s.affine (K*s.N) (2*v) 1 0 ε) := by
  rintro ω ⟨i,j,hij,_,_,hg⟩
  by_cases h : ω ∈ s.outside K ∪ s.hit 0 v
  · exact Or.inl h
  have hmem : ∀ i, |s.eig ω i| ∈ Icc v (K*s.N) := by
    intro l
    constructor
    · by_contra! he
      exact h (Or.inr ⟨l,by simpa using he.le⟩)
    · by_contra! he
      exact h (Or.inl ⟨l,he⟩)
  exact Or.inr (gap_subset s _ _ _ ⟨i,j,hij,hmem i,hmem j,hg⟩)

theorem grid_error {n u c d : ℝ} (hn : 1 ≤ n) (hu : 0 < u) (hu' : u ≤ 1)
    (hd : d ≤ c) : err c n ≤ n^2/u*err d n := by
  have h1 : 1 ≤ n^2/u := (le_div_iff₀ hu).mpr (by nlinarith)
  exact (err_mono hd (by linarith)).trans (le_mul_of_one_le_left (err_pos _ _).le h1)

theorem away_bound (hK : 0 ≤ K) (H : StartTwo B K) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ c : ℝ, 0 < c ∧ ∀ (s : Sample B), 3 ≤ s.N →
      ∀ ε u : ℝ, 0 < u → u ≤ 1 → ε ≤ u →
        s.μ.real (s.affine (K*s.N) (2*splitRadius u) 1 0 ε) ≤
          C*(gapMain s.N u + s.N^2/u*err c s.N) := by
  obtain ⟨C,hC,c,hc,h⟩ := H
  let F := (3 : ℝ)^(16/15 : ℝ)
  have hF : 1 ≤ F := Real.one_le_rpow (by norm_num) (by norm_num)
  have hC' : 0 < C := by linarith
  refine ⟨(2*K+1)*C*F,one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by linarith) hC) hF,c,hc,?_⟩
  intro s hn ε u hu hu1 he
  have hN := s.positive
  obtain ⟨huv,hv1⟩ := split_sandwich hu hu1
  have hv := hu.trans_le huv
  let t := (2+1)*(u/s.N)
  have ht : 0 < t := by unfold t; positivity
  have ht1 : t ≤ 1 := by
    unfold t
    rw [← mul_div_assoc, div_le_iff₀ hN]
    linarith
  let q := C*(s.N^(8/3 : ℝ)*(splitRadius u)⁻¹^2*t^(16/15 : ℝ) + err c s.N)
  have herr := err_pos c s.N
  have hq : 0 ≤ q := by unfold q; positivity
  refine (affine_cover s hK (by norm_num : |(1:ℝ)| ≤ 1) hu hu1 he hq ?_).trans ?_
  · intro x y hx hy hs
    have hsep : splitRadius u ≤ sep x y := le_min hv1 (by linarith)
    have hne : x ≠ y := sub_ne_zero.mp (abs_pos.mp (by linarith))
    have hi := (inv_le_inv₀ (hv.trans_le hsep) hv).mpr hsep
    have hip := pow_le_pow_left₀ (inv_nonneg.mpr (hv.trans_le hsep).le) hi 2
    refine (h s _ _ ⟨x,y,t,hx,hy,hne,ht.le,ht1,rfl,rfl⟩).trans ?_
    unfold q
    exact mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hip (by positivity))
        (by positivity)) le_rfl) hC'.le
  · calc
      _ = (2*K+1)*C*(s.N^2/u*(s.N^(8/3 : ℝ)*(splitRadius u)⁻¹^2*
            (3*(u/s.N))^(16/15 : ℝ)) + s.N^2/u*err c s.N) := by
        unfold q t
        rw [show (2:ℝ)+1 = 3 by norm_num]
        ring
      _ ≤ _ := by
        rw [away_power hN hu, mul_assoc ((2*K+1)*C), mul_add F]
        exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
          (le_mul_of_one_le_left (by positivity) hF)) (by positivity)

theorem full_gap (hK : 0 ≤ K) (N : NormBound B K) (L : LikeBound B)
    (O : StartOne B K) (T : StartTwo B K) : FullGap B := by
  obtain ⟨C,hC,c,hc,h⟩ := N
  obtain ⟨D,hD,d,hd,g⟩ := L
  obtain ⟨F,hF,f,hf,l⟩ := O
  obtain ⟨G,hG,k,hk,r⟩ := away_bound hK T
  let b := min (min c d) (min f k)
  have hb : 0 < b := by unfold b; positivity
  refine cutoff (a := 18/5) (b := 4/285) (C := C+F+(D+G)) (by linarith)
    hb (by norm_num) (by norm_num) ?_
  rintro s _ _ ⟨ε,hε,rfl,rfl⟩
  refine ⟨measureReal_le_one,ε,hε,rfl,?_⟩
  intro hn u hu hu1 he
  have hv := split_sandwich hu hu1
  have hz : |(0:ℝ)| ≤ K*s.N := by rw [abs_zero]; exact mul_nonneg hK s.positive.le
  have ge := fun m (hm : b ≤ m) => grid_error s.one hu hu1 hm
  have hbc : b ≤ c := (min_le_left _ _).trans (min_le_left _ _)
  have hbd : b ≤ d := (min_le_left _ _).trans (min_le_right _ _)
  have hbf : b ≤ f := (min_le_right _ _).trans (min_le_left _ _)
  have hbk : b ≤ k := (min_le_right _ _).trans (min_le_right _ _)
  have hM := gapMain_ge s.one hu hu1
  apply (measureReal_mono (full_split s K (splitRadius u) ε) (measure_ne_top _ _)).trans
  apply (measureReal_union_le _ _).trans
  apply (add_le_add (measureReal_union_le _ _) (measureReal_union_le _ _)).trans
  rw [add_mul, add_mul, add_mul D]
  refine add_le_add (add_le_add ?_ ?_) (add_le_add ?_ ?_)
  · exact (h s _ 0 ⟨rfl,rfl⟩).trans (mul_le_mul_of_nonneg_left
      (add_le_add (hu.le.trans hM) (ge c hbc)) (by linarith))
  · exact (l s _ _ ⟨0,splitRadius u,hz,hu.le.trans hv.1,hv.2,rfl,rfl⟩).trans
      (mul_le_mul_of_nonneg_left (add_le_add (origin_power s.one hu) (ge f hbf))
        (by linarith))
  · exact (g s _ ε ⟨hε,rfl⟩).trans (mul_le_mul_of_nonneg_left
      (add_le_add (he.trans hM) (ge d hbd)) (by linarith))
  · exact (r s hn ε u hu hu1 he).trans (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (err_mono hbk s.positive.le)
        (div_nonneg (sq_nonneg _) hu.le))) (by linarith))

theorem corollary15 (P : Theorem12 B) (hK : 0 ≤ K)
    (N : NormBound B K) (L : LikeBound B) (O : StartOne B K) (T : StartTwo B K) :
    Corollary15 B := by
  have H := full_gap hK N L O T
  exact ⟨fun κ a hκ hk ha => bulk_gap L (corollary16 (corollary13 P)
    κ (2*a) 1 hκ hk (by positivity) zero_le_one), H, simplicity H⟩

end TwoPoint
