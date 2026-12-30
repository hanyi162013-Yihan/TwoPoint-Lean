import TwoPoint.LineMass
noncomputable section
open Real MeasureTheory Filter Finset
open scoped RealInnerProductSpace
namespace TwoPoint.Uniform.Line
open Plane Fresnel
variable {ι : Type*} [DecidableEq ι] [Fintype ι] {M U V : ℝ} {J : Finset ι}
variable {H F : Finset ι} {f g : ι → ℝ} {z : ℝ × ℝ} {L r t : ℝ}

def zone (V U : ℝ) := Set.Icc (-(7*V*U^4)) (7*V*U^4)

def Pick (H F : Finset ι) (f : ι → ℝ) (t U V L : ℝ) :=
  Choice H F f f (t,0) U V L ∧
    (U = 1 ∨ F.card = 8 ∨ L = U^2 ∨
      (7*V*U^4 ≤ |t| ∧ form Fᶜ f f (t,0) ≤ 37*U^6))

theorem choose (f : ι → ℝ) (t : ℝ) (H : Finset ι) (hh : H.card ≤ 36)
    (hu : 1 ≤ U) (hz : U = 1 ∨ t ∉ zone V U) :
    ∃ F L, Pick H F f t U V L := by
  rcases hz with h|h
  · exact ⟨∅,0,⟨by simp,by simp,Or.inl rfl,Or.inl h⟩,Or.inl h⟩
  let z := (t,(0:ℝ))
  let F := univ.filter fun i => U^2 < |f i*z.1+f i*z.2|
  have hf (i) (hi : i ∈ F) : U^2 ≤ |f i*z.1+f i*z.2| := (mem_filter.mp hi).2.le
  rcases le_total 8 F.card with hc|hc
  · obtain ⟨S,hs,he⟩ := exists_subset_card_eq hc
    exact ⟨S,0,⟨he.le,fun i hi => hf i (hs hi),Or.inl rfl,Or.inr (Or.inl he)⟩,Or.inr (Or.inl he)⟩
  have ht (i) (hi : i ∉ F) : |f i*z.1+f i*z.2| ≤ U^2 :=
    le_of_not_gt fun he => hi (mem_filter.mpr ⟨mem_univ _,he⟩)
  rcases le_total (U^6) (form (H ∪ F)ᶜ f f z) with hd|hd
  · exact ⟨F,U^2,⟨hc,hf,Or.inr ⟨rfl,ht,hd⟩,by tauto⟩,by tauto⟩
  have he : det Fᶜ f f ≤ (1/(V*U))^2 := by
    simp only [det,sq]
    exact (sub_self _).le.trans (mul_self_nonneg _)
  exact ⟨F,0,⟨hc,hf,Or.inl rfl,Or.inr (Or.inr (Or.inr he))⟩,Or.inr (Or.inr (Or.inr
    ⟨(lt_of_not_ge fun hl => h (abs_le.mp hl)).le,form_remaining f f z hu hh ht hd⟩))⟩

theorem short_mass (f s : ι → ℝ) (F : Finset ι) (hu : 1 ≤ U) (hv : 0 < V)
    (hs : ∀ i, |s i| ≤ V) (ht : 7*V*U^4 ≤ |t|) (hd : form Fᶜ f f (t,0) ≤ 37*U^6) :
    (∑ i ∈ Fᶜ, (s i*f i)^2) ≤ U⁻¹^2 := by
  have hp := zero_lt_one.trans_le hu
  have hm : 0 < |t| := lt_of_lt_of_le (by positivity) ht
  apply le_of_mul_le_mul_right _ (pow_pos hm 2)
  apply le_trans _ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ht 2)
    (sq_nonneg _))
  apply le_trans _ (show V^2*(37*U^6) ≤ U⁻¹^2*(7*V*U^4)^2 by field_simp; linarith)
  apply le_trans _ (mul_le_mul_of_nonneg_left hd (sq_nonneg _))
  rw [sum_mul,form,mul_sum]
  apply sum_le_sum
  intro i _
  simp only [mul_zero,add_zero,sq_abs]
  rw [mul_pow,mul_assoc,← mul_pow]
  exact mul_le_mul_of_nonneg_right (by simpa using pow_le_pow_left₀ (abs_nonneg _) (hs i) 2)
    (sq_nonneg _)
end TwoPoint.Uniform.Line
