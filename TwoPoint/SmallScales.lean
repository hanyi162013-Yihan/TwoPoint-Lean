import TwoPoint.Incompressible

/-! §13.2, step 3. Spread controls every sufficiently small scale,
simultaneously on all the admissible coordinate restrictions. -/
noncomputable section
open Real Finset Submodule
namespace TwoPoint
variable {n : ℕ} {δ η : ℝ} {v : Vec n}

theorem partNorm_eq (I : Finset (Fin n)) (v : Vec n) : partNorm I v = ‖cut I v‖ := by
  unfold partNorm
  rw [← cut_sq,Real.sqrt_sq (norm_nonneg _)]

theorem large_coords (hn : 0 < n) (hd : 0 < δ) (hv : ‖v‖ = 1) :
    ∃ T : Finset (Fin n), (T.card:ℝ) ≤ δ*n/2 ∧
      ∀ i ∉ T, (v i)^2 ≤ 2/(δ*n) := by
  let T := univ.filter fun i => 2/(δ*n) < (v i)^2
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  refine ⟨T,?_,fun i hi => by simpa [T] using hi⟩
  have h : (T.card:ℝ)*(2/(δ*n)) ≤ 1 := by
    calc
      _ = ∑ _i ∈ T, 2/(δ*n) := by rw [sum_const,nsmul_eq_mul]
      _ ≤ ∑ i ∈ T, (v i)^2 := sum_le_sum fun i hi => (mem_filter.mp hi).2.le
      _ ≤ ∑ i, (v i)^2 := sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
      _ = 1 := unit_mass hv
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)] at h
  linarith

def spreadScale (δ η : ℝ) := η * √δ / 4

theorem small_restriction (hn : 0 < n) (hd : 0 < δ) (he : 0 < η)
    (hv : ‖v‖ = 1) (h : ∀ S : Finset (Fin n), (S.card:ℝ) ≤ δ*n → η ≤ ‖cut Sᶜ v‖)
    (I : Finset (Fin n)) (hi : (Iᶜ.card:ℝ) ≤ δ*n/2) :
    η ≤ partNorm I v ∧ ∀ u : ℝ, 0 < u → u ≤ spreadScale δ η*√(n:ℝ) →
      η*u ≤ √(∑ i ∈ I, tor (u*v i/partNorm I v)^2) := by
  obtain ⟨T,ht,ht'⟩ := large_coords hn hd hv
  let J := (Iᶜ ∪ T)ᶜ
  have hJ : J ⊆ I := fun i h' => by
    have hh := mem_compl.mp h'
    by_contra hi'
    exact hh (mem_union.mpr (Or.inl (mem_compl.mpr hi')))
  have hmass : η ≤ ‖cut J v‖ := by
    apply h
    have hc : ((Iᶜ ∪ T).card:ℝ) ≤ (Iᶜ.card:ℝ)+T.card := by exact_mod_cast card_union_le Iᶜ T
    linarith
  have hi' : η ≤ partNorm I v := by rw [partNorm_eq]; exact hmass.trans (cut_mono hJ _)
  have hi1 : partNorm I v ≤ 1 := by rw [partNorm_eq]; exact (cut_le I _).trans hv.le
  have hm := he.trans_le hi'
  refine ⟨hi',?_⟩
  intro u hu hu'
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  let z := fun i => v i/partNorm I v
  have hz : η^2 ≤ ∑ i ∈ J, (z i)^2 := by
    simp only [z,div_pow,← sum_div,← cut_sq]
    rw [le_div_iff₀ (by positivity)]
    exact (mul_le_of_le_one_right (sq_nonneg _) (by nlinarith : partNorm I v^2 ≤ 1)).trans
      (pow_le_pow_left₀ he.le hmass _)
  have ht0 : ∀ i ∈ J, |u*z i| ≤ 1/2 := by
    intro i hj
    have hh : i ∉ T := fun hh => mem_compl.mp hj (mem_union.mpr (Or.inr hh))
    have hs := ht' i hh
    have hu2 : u^2 ≤ η^2*(δ*n)/16 := by
      apply (pow_le_pow_left₀ hu.le hu' 2).trans
      unfold spreadScale
      rw [mul_pow,div_pow,mul_pow,sq_sqrt hd.le,sq_sqrt hn'.le]
      exact le_of_eq (by ring)
    have hsq := mul_le_mul hu2 hs (sq_nonneg _) (by positivity)
    rw [show η^2*(δ*n)/16*(2/(δ*n)) = η^2/8 by field_simp; ring] at hsq
    unfold z
    rw [← mul_div_assoc,abs_div,abs_of_pos hm,div_le_iff₀ hm]
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs,mul_pow]
    nlinarith
  simpa only [z,← mul_div_assoc] using small_scale I J hJ hu.le he.le hz ht0

end TwoPoint
