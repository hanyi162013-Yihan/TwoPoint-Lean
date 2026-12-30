import TwoPoint.SingleScale

/-! All polynomial losses from globally discarded configurations are
absorbed in the exponential error, independently of the Borel set. -/
noncomputable section
open MeasureTheory Metric Set Real Filter
namespace TwoPoint.Uniform
variable {B a c C : ℝ} {R : Sample B → Set (ℝ × ℝ)}

def Regional (B : ℝ) (R : Sample B → Set (ℝ × ℝ)) :=
  ∃ C a c : ℝ, 1 ≤ C ∧ 0 < a ∧ 0 < c ∧ ∀ (s : Sample B) (U : Set (ℝ × ℝ)),
    MeasurableSet U → U ⊆ R s → ∀ V : ℝ, 0 ≤ V →
    volume (cthickening (err a s.N) U) ≤ ENNReal.ofReal V →
    α₂ s U ≤ C*(V+err c s.N)

theorem regional_of_windows (ha : 0 < a) (hC : 1 ≤ C) (hc : 0 < c)
    (H : WindowTest B R a C c) : Regional B R := by
  obtain ⟨D,hD,d,hd,hl⟩ := like_bound B
  let q := min a (min c d)/2
  have hq : 0 < q := by unfold q; positivity
  have hqa : q < a := by unfold q; linarith [min_le_left a (min c d)]
  have hqc : q < c := by
    unfold q
    linarith [min_le_right a (min c d),min_le_left c d]
  have hqd : q < d := by
    unfold q
    linarith [min_le_right a (min c d),min_le_right c d]
  obtain ⟨M,hM⟩ := eventually_atTop.1 ((eventually_ge_atTop (1:ℝ)).and
    ((absorb 3 hqa).and ((absorb 2 hqc).and (absorb 2 hqd))))
  let Z := max 1 M
  have hZ : 1 ≤ Z := le_max_left _ _
  let L := max (C+5*D) (Z^2/err q Z)
  have hL : C+5*D ≤ L := le_max_left _ _
  have hCp : 0 < C := by linarith
  have hDp : 0 < D := by linarith
  refine ⟨L,a,q,by linarith,ha,hq,?_⟩
  intro s U hU hs V hV hv
  have hn := s.positive
  have he := err_pos q s.N
  rcases le_total s.N Z with hz|hz
  · have hm : α₂ s U ≤ s.N^2 := (mass_le_card s.μ (orderedPair s) U).trans (pair_card s)
    apply (hm.trans (pow_le_pow_left₀ hn.le hz 2)).trans
    rw [← div_le_iff₀ (by positivity : 0 < V+err q s.N)]
    have he' : err q Z ≤ err q s.N :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hz (by linarith))
    exact (div_le_div_of_nonneg_left (sq_nonneg _) (err_pos q Z)
      (he'.trans (le_add_of_nonneg_left hV))).trans (le_max_right _ _)
  obtain ⟨_,h₁,h₂,h₃⟩ := hM _ ((le_max_right 1 M).trans hz)
  norm_num at h₁ h₂ h₃
  obtain ⟨E,hE,h⟩ := H s
  have h₄ := hl s _ (4*err a s.N*s.N) ⟨by have := err_pos a s.N; positivity,rfl⟩
  apply (smooth_two s _ hU hs (err_pos a s.N) hCp.le hV hv E h).trans
  apply (add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add hE h₄) (sq_nonneg _))).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right hL (add_nonneg hV he.le))
  linarith [mul_le_mul_of_nonneg_left h₁ hDp.le,mul_le_mul_of_nonneg_left h₂ hCp.le,
    mul_le_mul_of_nonneg_left h₃ hDp.le, mul_nonneg hDp.le hV]

theorem factorial_of_second (h : Regional B (fun _ => Set.univ)) :
    Nonempty (FactorialBound B) := by
  obtain ⟨C,a,c,hC,ha,hc,H⟩ := h
  have H' : ∀ s : Sample B, VolumeBound (α₂ s) C (err a s.N) (err c s.N) :=
    fun s U hU => H s U hU (subset_univ _)
  obtain ⟨D,hD,d,hd,hN⟩ := norm_bound B
  have ht : ∀ s : Sample B, s.μ.real (s.outside (2*threshold B)) ≤ D*err d s.N := by
    intro s
    simpa only [zero_add] using hN s _ _ ⟨rfl,rfl⟩
  obtain ⟨L,q,hL,hq,hqc,h₁⟩ :=
    first_from_second (by unfold threshold; positivity) hC ha hc H' hD hd ht
  refine ⟨⟨L,a,q,hC.trans hL,ha,hq,h₁,?_⟩⟩
  intro s U hU V hV hv
  exact (H' s U hU V hV hv).trans (mul_le_mul hL (add_le_add le_rfl
    (err_mono hqc s.positive.le)) (add_nonneg hV (err_pos _ _).le) (by linarith))

def DisjointWindows (B : ℝ) := ∃ a C c : ℝ, 0 < a ∧ 1 ≤ C ∧ 0 < c ∧
  WindowTest B (fun _ => Set.univ) a C c

theorem factorial_of_windows (h : DisjointWindows B) : Nonempty (FactorialBound B) := by
  obtain ⟨a,C,c,ha,hC,hc,h⟩ := h
  exact factorial_of_second (regional_of_windows ha hC hc h)
end TwoPoint.Uniform
