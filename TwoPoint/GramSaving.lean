import TwoPoint.GramDeletion
/-! The planar determinant after deletion gives two powers of U
per pair and hence eight powers in the positive expansion. -/
noncomputable section
open Real MeasureTheory Filter Finset
namespace TwoPoint.Uniform.Plane
variable {ι : Type*} [DecidableEq ι] [Fintype ι] {M U V : ℝ} {J : Finset ι}

theorem gram_saving (f g h : ι → ℝ) (F : Finset ι) (hu : 1 ≤ U) (hv : 0 < V)
    (hp : ∀ i j, i ≠ j → |h i*h j| ≤ V)
    (hd : det Fᶜ f g ≤ (1/(V*U))^2) :
    let x := fun i => h i*f i
    let y := fun i => h i*g i
    gram x y (fun i => (gainAt F U i)⁻¹) ≤ U⁻¹^2*(4*size x y^2) := by
  intro x y
  have hu' := zero_lt_one.trans_le hu
  have he : det Fᶜ x y ≤ U⁻¹^2 := by
    apply (scaled_det Fᶜ f g h (fun i _ j _ => hp i j)).trans
    apply (mul_le_mul_of_nonneg_left hd (sq_nonneg V)).trans
    rw [← mul_pow,show V*(1/(V*U)) = U⁻¹ by field_simp]
  apply (gram_deleted x y F hu).trans
  have hg := gram_bound x y (fun _ => 1) (fun _ => by norm_num)
  have hs := one_le_pow₀ (size_one x y) (n := 2)
  linarith [mul_le_mul_of_nonneg_left hg (sq_nonneg U⁻¹),
    mul_le_mul_of_nonneg_left hs (sq_nonneg U⁻¹)]

theorem gram_cost (x y : ι → ℝ) (F : Finset ι) (hu : 1 ≤ U) :
    gram x y (fun i => (gainAt F U i)⁻¹) ≤ 4*size x y^2 := by
  have hh (i : ι) : |(gainAt F U i)⁻¹| ≤ 1 := by
    rw [abs_inv,abs_of_nonneg (zero_le_one.trans (gainAt_one F hu i))]
    exact inv_le_one_of_one_le₀ (gainAt_one F hu i)
  linarith [gram_bound x y _ hh,sq_nonneg (size x y)]

def region (f g : ι → ℝ) (V U : ℝ) :=
  ellipses univ f g 44 (1/(V*U)) (37*U^6)

theorem region_volume (f g : ι → ℝ) (hu : 1 ≤ U) (hv : 0 < V) :
    volume (region f g V U) ≤ ENNReal.ofReal (tree 44*37*V*U^7) := by
  have hp := zero_lt_one.trans_le hu
  apply (ellipses_volume univ f g (by positivity : 0 < 1/(V*U))
    (by positivity : 0 ≤ 37*U^6) 44).trans
  apply ENNReal.ofReal_le_ofReal
  exact le_of_eq (by field_simp)

theorem form_remaining (f g : ι → ℝ) {H F : Finset ι} (z : ℝ × ℝ)
    (hu : 1 ≤ U) (hh : H.card ≤ 36)
    (hF : ∀ i ∉ F, |f i*z.1+g i*z.2| ≤ U^2)
    (hd : form (H ∪ F)ᶜ f g z ≤ U^6) : form Fᶜ f g z ≤ 37*U^6 := by
  have he : Fᶜ = (H ∪ F)ᶜ ∪ (H \ F) := by ext; simp; tauto
  have hj : Disjoint (H ∪ F)ᶜ (H \ F) := by
    refine disjoint_left.mpr fun i hi hi' => ?_
    exact (mem_compl.mp hi) (mem_union_left _ (mem_sdiff.mp hi').1)
  have hq : form (H \ F) f g z ≤ ∑ _i ∈ H \ F, U^6 := by
    apply sum_le_sum
    intro i hi
    have ht := pow_le_pow_left₀ (abs_nonneg _) (hF i (mem_sdiff.mp hi).2) 2
    rw [sq_abs,← pow_mul] at ht
    exact ht.trans (pow_le_pow_right₀ hu (by decide))
  have hc : ((H \ F).card:ℝ) ≤ 36 := by exact_mod_cast ((card_le_card sdiff_subset).trans hh)
  rw [sum_const,nsmul_eq_mul] at hq
  unfold form at *
  rw [he,sum_union hj]
  linarith [mul_le_mul_of_nonneg_right hc (show 0 ≤ U^6 by positivity)]
end TwoPoint.Uniform.Plane
