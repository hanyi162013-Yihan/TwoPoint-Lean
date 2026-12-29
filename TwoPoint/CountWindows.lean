import TwoPoint.ScaleMoment

/-! Form of Lemma 4.1 in rescaled coordinates and its use at the
three centers for one shift. Small radii may be included by increasing
the prefactor of the exponential bound. -/
noncomputable section
open MeasureTheory Real Finset
namespace TwoPoint
variable {B K M x t c C r : ℝ}

def CountRange {ι : Type*} [Fintype ι] (f : ι → ℝ) (x t c C : ℝ) :=
  c*t ≤ (pointCount f x t:ℝ) ∧ (pointCount f x t:ℝ) ≤ C*t

def LocalCounts (B : ℝ) := ∀ K : ℝ, 0 < K → K < 2 →
  ∃ r c C : ℝ, 0 < r ∧ 0 < c ∧ 1 ≤ C ∧ ∀ (s : Sample B) (x t : ℝ),
    |x| ≤ K*s.N → 0 < t → t ≤ r*s.N →
    s.μ.real {ω | ¬ CountRange (s.eig ω) x t c C} ≤ C*err c t

def CountWindow {ι : Type*} [Fintype ι] (f : ι → ℝ) (x t c C : ℝ) :=
  (pointCount f x t:ℝ) ≤ C*t ∧ Sides f x t c

theorem three_centers {ι : Type*} [Fintype ι] {f : ι → ℝ} (ht : 0 < t)
    (h : CountRange f x t c C) (hl : CountRange f (x-3*t/4) (t/4) c C)
    (hr : CountRange f (x+3*t/4) (t/4) c C) : CountWindow f x t (c/4) C := by
  refine ⟨h.2,?_⟩
  intro y
  rcases le_total x y with hxy|hyx
  · refine ⟨univ.filter (fun i => |f i-(x-3*t/4)| ≤ t/4),?_,?_⟩
    · rw [show c/4*t = c*(t/4) by ring]; exact hl.1
    intro i hi
    obtain ⟨h₁,h₂⟩ := abs_le.mp (mem_filter.mp hi).2
    rw [abs_of_nonpos (by linarith : f i-x ≤ 0)]
    exact ⟨by linarith,by linarith,Or.inl ⟨by linarith,hxy⟩⟩
  · refine ⟨univ.filter (fun i => |f i-(x+3*t/4)| ≤ t/4),?_,?_⟩
    · rw [show c/4*t = c*(t/4) by ring]; exact hr.1
    intro i hi
    obtain ⟨h₁,h₂⟩ := abs_le.mp (mem_filter.mp hi).2
    rw [abs_of_nonneg (by linarith : 0 ≤ f i-x)]
    exact ⟨by linarith,by linarith,Or.inr ⟨hyx,by linarith⟩⟩

structure WindowCounts (B K : ℝ) where
  r : ℝ
  c : ℝ
  C : ℝ
  hr : 0 < r
  hr' : r ≤ 1
  hc : 0 < c
  hC : 1 ≤ C
  bound : ∀ (s : Sample B) (x t : ℝ), |x| ≤ K*s.N → 0 < t → t ≤ r*s.N →
    s.μ.real {ω | ¬ CountWindow (s.eig ω) x t c C} ≤ 3*C*err c t

theorem LocalCounts.windows (H : LocalCounts B) (hK : 0 < K) (hK' : K < 2) :
    Nonempty (WindowCounts B K) := by
  let M := (K+2)/2
  have hM : K < M := by unfold M; linarith
  obtain ⟨r,c,C,hr,hc,hC,h⟩ := H M (by linarith) (by unfold M; linarith)
  let w := min 1 (min r (M-K))
  have hw : 0 < w := by unfold w; have := sub_pos.mpr hM; positivity
  refine ⟨⟨w,c/4,C,hw,min_le_left _ _,by positivity,hC,?_⟩⟩
  intro s x t hx ht ht'
  have hn := s.positive
  have hv : t ≤ r*s.N :=
    ht'.trans (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _)) hn.le)
  have hw' : t ≤ (M-K)*s.N :=
    ht'.trans (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _)) hn.le)
  obtain ⟨hx₁,hx₂⟩ := abs_le.mp hx
  let E := fun y u => {ω | ¬ CountRange (s.eig ω) y u c C}
  have hE : s.μ.real (E x t) ≤ C*err (c/4) t :=
    (h s _ _ (hx.trans (mul_le_mul_of_nonneg_right hM.le hn.le)) ht hv).trans
      (mul_le_mul_of_nonneg_left (err_mono (by linarith) ht.le) (by linarith))
  have hJ : ∀ y, |y| ≤ M*s.N → s.μ.real (E y (t/4)) ≤ C*err (c/4) t := by
    intro y hy
    rw [show err (c/4) t = err c (t/4) by unfold err; congr 1; ring]
    exact h s _ _ hy (by positivity) (by linarith)
  have h₁ := hJ (x-3*t/4) (abs_le.mpr ⟨by linarith,by linarith⟩)
  have h₂ := hJ (x+3*t/4) (abs_le.mpr ⟨by linarith,by linarith⟩)
  have hsub : {ω | ¬ CountWindow (s.eig ω) x t (c/4) C} ⊆
      E x t ∪ (E (x-3*t/4) (t/4) ∪ E (x+3*t/4) (t/4)) := by
    intro ω hω
    by_contra hf
    exact hω (three_centers ht (not_not.mp (fun h => hf (Or.inl h)))
      (not_not.mp (fun h => hf (Or.inr (Or.inl h))))
      (not_not.mp (fun h => hf (Or.inr (Or.inr h)))))
  apply (measureReal_mono hsub (measure_ne_top _ _)).trans
  apply (measureReal_union_le _ _).trans
  exact (add_le_add hE ((measureReal_union_le _ _).trans (add_le_add h₁ h₂))).trans_eq
    (by ring)
end TwoPoint
