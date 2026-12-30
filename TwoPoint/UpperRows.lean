import TwoPoint.TwoSidedRows
import TwoPoint.Descent
/-! Uniform upper control of the imaginary part. If it is large, many
diagonal entries must be large by delocalization. The Schur identity
then forces a large row error. No lower semicircle estimate is used. -/
noncomputable section
open MeasureTheory Real Finset
namespace TwoPoint.Uniform
variable {B b x v M : ℝ} (s : Sample B)

theorem diag_im (ω : s.Ω) (x v : ℝ) (j : Fin s.n) :
    (s.diagGreen ω x v j).im =
      s.N * ∑ i, poisson v (s.levels ω √s.N x i)*(s.basis ω i j)^2 := by
  simp only [Sample.diagGreen,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,
    add_zero,form_im,inner_axis]

theorem subset_energy (I : Finset (Fin s.n)) (hI : s.N/2 ≤ I.card) (u : Vec s.n)
    (hd : 7*s.n ≤ 8*(univ.filter (fun j => b/√s.N ≤ |u j|)).card)
    (hb : 0 < b) : b^2/4 ≤ ∑ j ∈ I, (u j)^2 := by
  let J := univ.filter (fun j => b/√s.N ≤ |u j|)
  have hJ : 7*s.N ≤ 8*(J.card:ℝ) := by exact_mod_cast hd
  have hu : ((I ∪ J).card:ℝ) ≤ s.N :=
    by exact_mod_cast (card_le_univ _).trans_eq (Fintype.card_fin _)
  have he : ((I ∩ J).card:ℝ) + (I ∪ J).card = (I.card:ℝ) + J.card :=
    by exact_mod_cast card_inter_add_card_union I J
  have hl : s.N/4 ≤ (I ∩ J).card := by linarith
  have hn := s.positive
  calc
    _ = s.N/4*(b/√s.N)^2 := by rw [div_pow,sq_sqrt hn.le]; field_simp
    _ ≤ ∑ _j ∈ I ∩ J, (b/√s.N)^2 := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hl (sq_nonneg _)
    _ ≤ ∑ j ∈ I ∩ J, (u j)^2 := by
      apply sum_le_sum
      intro j hj
      have h : b/√s.N ≤ |u j| := (mem_filter.mp (mem_inter.mp hj).2).2
      simpa only [sq_abs] using pow_le_pow_left₀ (by positivity) h 2
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg inter_subset_left (fun _ _ _ => sq_nonneg _)

theorem many_diagonal (ω : s.Ω) (hb : 0 < b) (hd : Delocalized (s.normalized ω) b)
    (hv : 0 < v) (h : 4/b^2 < (s.stieltjes ω x v).im) :
    s.N/2 ≤ ((univ.filter fun j => 1 < ‖s.diagGreen ω x v j‖).card:ℝ) := by
  let S := univ.filter fun j => 1 < ‖s.diagGreen ω x v j‖
  by_contra! hs
  have hI : s.N/2 ≤ (Sᶜ.card:ℝ) := by
    rw [card_compl,Fintype.card_fin,Nat.cast_sub
      ((card_le_univ _).trans_eq (Fintype.card_fin _))]
    change (S.card:ℝ) < s.N/2 at hs
    unfold Sample.N at *
    linarith
  have hl : s.N*((s.stieltjes ω x v).im*(b^2/4)) ≤
      ∑ j ∈ Sᶜ, (s.diagGreen ω x v j).im := by
    simp_rw [diag_im,← mul_sum]
    rw [sum_comm,Sample.stieltjes,transform_im,sum_mul]
    apply mul_le_mul_of_nonneg_left _ s.positive.le
    apply sum_le_sum
    intro i _
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left
      (subset_energy s _ hI _ (hd _ ((s.basis ω).norm_eq_one i) _ (s.basis_eigen ω i)) hb)
      (poisson_nonneg hv _)
  have hu : ∑ j ∈ Sᶜ, (s.diagGreen ω x v j).im ≤ s.N := by
    apply le_trans (b := ∑ _j ∈ Sᶜ, (1:ℝ))
    · apply sum_le_sum
      intro j hj
      apply (Complex.im_le_norm _).trans
      simpa [S] using hj
    rw [sum_const,nsmul_eq_mul,mul_one]
    exact_mod_cast (card_le_univ _).trans_eq (Fintype.card_fin _)
  have hm := hl.trans hu
  have h₁ : (s.stieltjes ω x v).im*(b^2/4) ≤ 1 :=
    (mul_le_mul_iff_right₀ s.positive).mp (by simpa only [mul_one] using hm)
  linarith [(div_lt_iff₀ (by positivity : 0 < b^2)).mp h]

theorem row_forced (ω : s.Ω) (j : Fin s.n) (hj : 0 < (keep j).card)
    (hv : 0 < v) (h : 2 < (s.stieltjes ω x v).im)
    (hg : 1 < ‖s.diagGreen ω x v j‖) : 1 < ‖s.rowError ω x j hj v‖ := by
  have he := s.diag_bound ω x j hj hv
  have hq := s.minorQ_nonneg ω x j hj hv
  have h₁ := (le_mul_of_one_le_right (add_nonneg (div_pos hv s.positive).le hq) hg.le).trans he
  have h₂ := Complex.abs_im_le_norm (s.rowError ω x j hj v)
  rw [s.rowError_im] at h₂
  linarith [neg_le_abs ((s.minorQ ω x j hj v).im-(s.stieltjes ω x v).im),div_pos hv s.positive]
end TwoPoint.Uniform
