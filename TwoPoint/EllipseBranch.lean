import TwoPoint.Ellipse
/-! Recursive cover with a dimension-free branching factor. A label
is deleted only if its contribution exceeds the leverage threshold. -/
noncomputable section
open Real Finset
namespace TwoPoint.Uniform.Plane
variable {ι : Type*} [DecidableEq ι] (I : Finset ι) (f g : ι → ℝ)
  {m : ℕ} {δ W : ℝ}

def heavy (m : ℕ) := I.filter (fun i => det I f g < 2*m*score I f g i)

omit [DecidableEq ι] in
theorem heavy_card (hd : 0 < det I f g) (m : ℕ) :
    ((heavy I f g m).card:ℝ) ≤ 4*m := by
  let H := heavy I f g m
  have hs : ∑ i ∈ H, score I f g i ≤ ∑ i ∈ I, score I f g i :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun i _ _ => score_nonneg _ _ _ _
  rw [binet] at hs
  have ht : ∑ _i ∈ H, det I f g ≤ ∑ i ∈ H, 2*m*score I f g i :=
    sum_le_sum fun i hi => (mem_filter.mp hi).2.le
  rw [sum_const,nsmul_eq_mul,← mul_sum] at ht
  apply le_of_mul_le_mul_right _ hd
  exact ht.trans ((mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 2*(m:ℝ))).trans_eq
    (by ring))

theorem light_preserves (hd : 0 < det I f g) (hm : 0 < m)
    {J : Finset ι} (hJ : J ⊆ I) (hc : (I \ J).card ≤ m)
    (hl : ∀ i ∈ I \ J, i ∉ heavy I f g m) (z : ℝ × ℝ) :
    form I f g z ≤ 2*form J f g z := by
  have hm' : 0 < (m:ℝ) := by positivity
  have hin (i) (hi : i ∈ I \ J) :
      (f i*z.1+g i*z.2)^2 ≤ form I f g z/(2*m) := by
    have hs : 2*m*score I f g i ≤ det I f g := le_of_not_gt fun h =>
      hl i hi (mem_filter.mpr ⟨(mem_sdiff.mp hi).1,h⟩)
    rw [le_div_iff₀ (by positivity)]
    apply le_of_mul_le_mul_left _ hd
    have h₁ := mul_le_mul_of_nonneg_left (score_ineq I f g i z) (by positivity : 0 ≤ 2*(m:ℝ))
    linarith only [h₁,mul_le_mul_of_nonneg_right hs (form_nonneg I f g z)]
  have h₁ := sum_le_sum hin
  rw [sum_const,nsmul_eq_mul] at h₁
  have h₂ : form (I \ J) f g z ≤ form I f g z/2 := by
    apply h₁.trans
    apply (mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hc)
      (div_nonneg (form_nonneg _ _ _ _) (by positivity))).trans
    exact le_of_eq (by field_simp)
  have he : form (I \ J) f g z + form J f g z = form I f g z := sum_sdiff hJ
  linarith

def ellipses (m : ℕ) (δ W : ℝ) : Set (ℝ × ℝ) :=
  {z | ∃ J : Finset ι, J ⊆ I ∧ (I \ J).card ≤ m ∧ δ^2 ≤ det J f g ∧ form J f g z ≤ W}

theorem branch (hd : 0 < det I f g) (m : ℕ) (δ W : ℝ) :
    ellipses I f g (m+1) δ W ⊆ {z | form I f g z ≤ 2*W} ∪
      ⋃ i ∈ heavy I f g (m+1), ellipses (I.erase i) f g m δ W := by
  rintro z ⟨J,hJ,hc,hδ,hz⟩
  by_cases hl : ∀ i ∈ I \ J, i ∉ heavy I f g (m+1)
  · exact Or.inl ((light_preserves I f g hd (by omega) hJ hc hl z).trans (by linarith))
  push Not at hl
  obtain ⟨i,hi,hh⟩ := hl
  have hJ' : J ⊆ I.erase i := fun j hj =>
    mem_erase.mpr ⟨fun he => (mem_sdiff.mp hi).2 (he ▸ hj),hJ hj⟩
  refine Or.inr (Set.mem_iUnion₂.mpr ⟨i,hh,J,hJ',?_,hδ,hz⟩)
  have he : I.erase i \ J = (I \ J).erase i := by ext j; simp [and_assoc]
  rw [he,card_erase_of_mem hi]
  omega
end TwoPoint.Uniform.Plane
