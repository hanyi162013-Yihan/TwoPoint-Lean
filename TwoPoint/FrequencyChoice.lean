import TwoPoint.GramSaving
/-! The three ranges for the quadratic frequency. Eight large
coordinates are enough for the pure Fourier gain. Otherwise use
all of them, with a trace estimate on the remaining coordinates. -/
noncomputable section
open Real MeasureTheory Filter Finset
namespace TwoPoint.Uniform.Plane
variable {ι : Type*} [DecidableEq ι] [Fintype ι] {M U V : ℝ} {J : Finset ι}

def Choice (H F : Finset ι) (f g : ι → ℝ) (z : ℝ × ℝ) (U V L : ℝ) :=
  F.card ≤ 8 ∧ (∀ i ∈ F, U^2 ≤ |f i*z.1+g i*z.2|) ∧
    (L = 0 ∨ (L = U^2 ∧ (∀ i ∉ F, |f i*z.1+g i*z.2| ≤ U^2) ∧
      U^6 ≤ form (H ∪ F)ᶜ f g z)) ∧
    (U = 1 ∨ F.card = 8 ∨ L = U^2 ∨ det Fᶜ f g ≤ (1/(V*U))^2)

theorem choose_frequency (f g : ι → ℝ) (z : ℝ × ℝ) (H : Finset ι)
    (hh : H.card ≤ 36) (hu : 1 ≤ U) (hz : U = 1 ∨ z ∉ region f g V U) :
    ∃ F L, Choice H F f g z U V L := by
  rcases hz with h|h
  · exact ⟨∅,0,by simp,by simp,Or.inl rfl,Or.inl h⟩
  let F := univ.filter fun i => U^2 < |f i*z.1+g i*z.2|
  have hf (i) (hi : i ∈ F) : U^2 ≤ |f i*z.1+g i*z.2| := (mem_filter.mp hi).2.le
  rcases le_total 8 F.card with hc|hc
  · obtain ⟨S,hs,he⟩ := exists_subset_card_eq hc
    exact ⟨S,0,he.le,fun i hi => hf i (hs hi),Or.inl rfl,Or.inr (Or.inl he)⟩
  have ht (i) (hi : i ∉ F) : |f i*z.1+g i*z.2| ≤ U^2 :=
    le_of_not_gt fun h => hi (mem_filter.mpr ⟨mem_univ _,h⟩)
  rcases le_total (U^6) (form (H ∪ F)ᶜ f g z) with hd|hd
  · exact ⟨F,U^2,hc,hf,Or.inr ⟨rfl,ht,hd⟩,Or.inr (Or.inr (Or.inl rfl))⟩
  refine ⟨F,0,hc,hf,Or.inl rfl,Or.inr (Or.inr (Or.inr (le_of_not_gt ?_)))⟩
  intro hdet
  apply h
  exact ⟨Fᶜ,subset_univ _,by simpa using hc.trans (by decide : 8 ≤ 44),
    hdet.le,form_remaining f g z hu hh ht hd⟩

def laplace (r : ℝ) := 1+24/r^4
theorem laplace_one (r : ℝ) : 1 ≤ laplace r :=
  le_add_of_nonneg_right (by positivity)

theorem laplace_bound {r : ℝ} (hr : 0 < r) (hu : 0 < U) :
    exp (-r*U^2) ≤ laplace r * U⁻¹^8 := by
  have ht := pow_div_factorial_le_exp (r*U^2) (by positivity) 4
  norm_num [Nat.factorial] at ht
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (show 24/r^4 ≤ laplace r from le_add_of_nonneg_left zero_le_one) (by positivity))
  rw [neg_mul,exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
  field_simp
  linarith

end TwoPoint.Uniform.Plane
