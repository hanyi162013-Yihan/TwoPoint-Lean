import TwoPoint.Marginal
import TwoPoint.SmoothingCount
import TwoPoint.ArithmeticProof
import TwoPoint.ArithmeticLike

/-! It suffices to control disjoint windows of a single common exponentially
small radius. The exceptional set is allowed to depend on the sample law
and dimension but must be chosen before the two centers. -/
noncomputable section
open MeasureTheory Metric Set Real Filter
namespace TwoPoint.Uniform
variable {B a c C r : ℝ}

/-- The region describes the pairs being counted, in spacing coordinates.
The window centers can deviate from the region by at most one radius. -/
def WindowTest (B : ℝ) (R : Sample B → Set (ℝ × ℝ)) (a C c : ℝ) :=
  ∀ s : Sample B, ∃ E : Set s.Ω, s.μ.real E ≤ C*err c s.N ∧
    ∀ x y : ℝ, 2*err a s.N < |x-y| →
    (∃ p ∈ R s, dist p (x,y) ≤ err a s.N) →
    s.μ.real (s.pair x y (err a s.N) (err a s.N) \ E) ≤ C*(2*err a s.N)^2

theorem separated_labels (s : Sample B) (E : Set s.Ω) (_hr : 0 < r) :
    ∃ G : Set s.Ω, MeasurableSet G ∧ G ⊆ Eᶜ ∧
    s.μ.real Gᶜ ≤ s.μ.real E + s.μ.real (s.closeEig (4*r*s.N)) ∧
    ∀ ω ∈ G, ∀ i j, i ≠ j → 4*r < |s.eig ω i-s.eig ω j| := by
  let F := E ∪ s.closeEig (4*r*s.N)
  refine ⟨(toMeasurable s.μ F)ᶜ,(measurableSet_toMeasurable _ _).compl,
    fun _ hw he => hw (subset_toMeasurable _ F (Or.inl he)),?_,?_⟩
  · rw [compl_compl,measureReal_def,measure_toMeasurable]
    exact measureReal_union_le _ _
  intro ω hw i j hij
  by_contra! h
  apply hw
  apply subset_toMeasurable
  right
  exact ⟨i,j,hij,by rw [mul_div_cancel_right₀ _ s.positive.ne']; exact h⟩

theorem pair_separation (s : Sample B) {ω : s.Ω} (hr : 0 < r)
    (h : ∀ i j, i ≠ j → 4*r < |s.eig ω i-s.eig ω j|) (i j : PairLabel s)
    (hne : i ≠ j) : 2*r < dist (orderedPair s i ω) (orderedPair s j ω) := by
  simp only [Prod.dist_eq,orderedPair,Real.dist_eq,lt_max_iff]
  by_cases h₁ : i.val.1 = j.val.1
  · have h₂ : i.val.2 ≠ j.val.2 := fun he => hne (Subtype.ext (Prod.ext h₁ he))
    exact Or.inr (lt_trans (by linarith) (h _ _ h₂))
  exact Or.inl (lt_trans (by linarith) (h _ _ h₁))

theorem smooth_two (s : Sample B) (R : Set (ℝ × ℝ)) {U : Set (ℝ × ℝ)}
    (hU : MeasurableSet U) (hR : U ⊆ R) (hr : 0 < r) (hC : 0 ≤ C)
    {V : ℝ} (hV : 0 ≤ V) (hv : volume (cthickening r U) ≤ ENNReal.ofReal V)
    (E : Set s.Ω)
    (h : ∀ x y : ℝ, 2*r < |x-y| → (∃ p ∈ R, dist p (x,y) ≤ r) →
      s.μ.real (s.pair x y r r \ E) ≤ C*(2*r)^2) :
    α₂ s U ≤ C*V + s.N^2*(s.μ.real E + s.μ.real (s.closeEig (4*r*s.N))) := by
  obtain ⟨G,hm,hs,hg,hsep⟩ := separated_labels s E hr
  apply le_trans _ (add_le_add le_rfl (mul_le_mul (pair_card s) hg measureReal_nonneg (sq_nonneg _)))
  apply smooth_mass s.μ (orderedPair s) (measurable_orderedPair s) hU hm
    (show 0 < (2*r)^2 by positivity) hC hV hv (square_volume hr.le)
    (fun ω hw => pair_separation s hr (hsep ω hw))
  rintro ⟨x,y⟩
  let A := {ω | ω ∈ G ∧ ∃ i, orderedPair s i ω ∈ U ∧ dist (orderedPair s i ω) (x,y) ≤ r}
  change s.μ.real A ≤ _
  by_cases hn : A.Nonempty
  · obtain ⟨ω,hg',i,hi,hd⟩ := hn
    have hxy : 2*r < |x-y| := by
      have he := hsep ω hg' _ _ i.property
      simp only [Prod.dist_eq,orderedPair,Real.dist_eq,max_le_iff,abs_le] at hd
      by_contra! hh
      rw [abs_le] at hh
      rw [lt_abs] at he
      rcases he with he|he <;> linarith
    apply le_trans _ (h x y hxy ⟨_,hR hi,hd⟩)
    apply measureReal_mono _ (measure_ne_top _ _)
    rintro w ⟨hw,j,_,hj⟩
    simp only [Prod.dist_eq,orderedPair,Real.dist_eq,max_le_iff] at hj
    exact ⟨⟨⟨_,hj.1⟩,⟨_,hj.2⟩⟩,hs hw⟩
  rw [Set.not_nonempty_iff_eq_empty.mp hn,measureReal_empty]
  positivity

theorem like_bound (B : ℝ) : LikeBound B :=
  like_of_arithmetic (theorem31 B _ (by unfold threshold; positivity))

end TwoPoint.Uniform
