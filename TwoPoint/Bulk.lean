import TwoPoint.Cover
import TwoPoint.Errors

/-! Corollaries 1.3, 1.6 and the bulk clause of 1.5, including the
case of zero tolerance. All probabilistic inputs are explicit. -/
noncomputable section
open MeasureTheory Set
namespace TwoPoint
variable {B K Δ A : ℝ}

theorem separated_affine (hK : 0 ≤ K) (hA : 0 ≤ A) (H : Separated B K Δ) :
    AffineBound B K Δ A := by
  obtain ⟨C,hC,c,hc,h⟩ := H
  have hC' : 0 < C := by linarith
  have hk : 1 ≤ 2*K+1 := by linarith
  have ha : 1 ≤ (2+A)^2 := one_le_pow₀ (by linarith)
  have hkC := one_le_mul_of_one_le_of_one_le hk hC
  refine cutoff (C := (2*K+1)*C*(2+A)^2)
    (one_le_mul_of_one_le_of_one_le hkC ha) hc (a := 0) le_rfl (b := 1) zero_lt_one ?_
  rintro s _ ε ⟨a,D,ha',hε,rfl⟩
  refine ⟨measureReal_le_one,ε,hε,by simp,?_⟩
  intro _ u hu hu1 he
  let t := (2+A)*(u/s.N)
  have hn := s.positive
  have ht : 0 ≤ t := by unfold t; positivity
  have hE := err_pos c s.N
  have Hq := affine_cover s (Δ := Δ) (D := D) hK ha' hu hu1 he
    (q := C*(t*t + err c s.N)) (by positivity)
    (fun x y hx hy hs => h s _ _ ⟨x,y,t,t,hx,hy,hs,ht,ht,rfl,rfl⟩)
  apply Hq.trans
  simp only [Real.rpow_zero, Real.rpow_one, one_mul]
  calc
    _ = (2*K+1)*C*((2+A)^2*u + s.N^2/u*err c s.N) := by
      unfold t
      field_simp
    _ ≤ _ := by
      rw [mul_assoc ((2*K+1)*C), mul_add ((2+A)^2)]
      exact mul_le_mul_of_nonneg_left
        (add_le_add le_rfl (le_mul_of_one_le_left (by positivity) ha)) (by positivity)

theorem corollary16 (H : Corollary13 B) : Corollary16 B :=
  fun κ Δ _ hκ hk hΔ hA => separated_affine (by linarith) hA (H κ Δ hκ hk hΔ)

/-- Every pair of real eigenvalues contributes either an ordinary
eigenvalue gap or a separated near-zero sum. -/
theorem signs {x y r a : ℝ} (hx : a ≤ |x|) (hy : a ≤ |y|)
    (h : abs (|x| - |y|) ≤ r) :
    |x-y| ≤ r ∨ (2*a ≤ |x-y| ∧ |x+y| ≤ r) := by
  rcases le_total 0 x with h₁|h₁ <;> rcases le_total 0 y with h₂|h₂
  · left
    rwa [abs_of_nonneg h₁, abs_of_nonneg h₂] at h
  · rw [abs_of_nonneg h₁] at hx h
    rw [abs_of_nonpos h₂] at hy h
    rw [sub_neg_eq_add] at h
    exact Or.inr ⟨by rw [abs_of_nonneg (by linarith : 0 ≤ x-y)]; linarith, h⟩
  · rw [abs_of_nonpos h₁] at hx h
    rw [abs_of_nonneg h₂] at hy h
    rw [show -x-y = -(x+y) by ring, abs_neg] at h
    exact Or.inr ⟨by rw [abs_of_nonpos (by linarith : x-y ≤ 0)]; linarith, h⟩
  · left
    rwa [abs_of_nonpos h₁, abs_of_nonpos h₂, show -x- -y = -(x-y) by ring, abs_neg] at h

theorem gap_subset (s : Sample B) (a R ε : ℝ) :
    s.gap (Icc a R) ε ⊆ s.closeEig ε ∪ s.affine R (2*a) 1 0 ε := by
  rintro ω ⟨i,j,hij,⟨hi,hi'⟩,⟨hj,hj'⟩,hg⟩
  rcases signs hi hj hg with h|⟨h,h'⟩
  · exact Or.inl ⟨i,j,hij,h⟩
  · exact Or.inr ⟨i,j,hi',hj',h,by simpa using h'⟩

theorem bulk_gap {a : ℝ} (L : LikeBound B) (H : AffineBound B K (2*a) 1) :
    BulkGap B K a := by
  obtain ⟨C,hC,c,hc,h⟩ := L
  obtain ⟨D,hD,d,hd,g⟩ := H
  refine ⟨C+D, by linarith, min c d, by positivity, ?_⟩
  rintro s _ ε ⟨hε,rfl⟩
  apply (measureReal_mono (gap_subset s a (K*s.N) ε) (measure_ne_top _ _)).trans
  apply (measureReal_union_le _ _).trans
  rw [add_mul]
  exact add_le_add
    ((h s _ ε ⟨hε,rfl⟩).trans (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (err_mono (min_le_left _ _) s.positive.le)) (by linarith)))
    ((g s _ ε ⟨1,0,by simp,hε,rfl⟩).trans (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (err_mono (min_le_right _ _) s.positive.le)) (by linarith)))

theorem simplicity (H : FullGap B) : Simplicity B := by
  obtain ⟨C,hC,c,hc,h⟩ := H
  refine ⟨C,hC,c,hc,?_⟩
  rintro s _ _ ⟨rfl,rfl⟩
  exact h s _ _ ⟨0,le_rfl,by rw [s.gap_zero],by
    rw [Real.zero_rpow (by norm_num : (4/285 : ℝ) ≠ 0), mul_zero]⟩

end TwoPoint
