import TwoPoint.FrameFourier

/-! The characteristic function comparison in Lemma 12.2. Only the
entries indexed by an injective rectangular family are kept. -/
noncomputable section
open Real MeasureTheory ProbabilityTheory Finset
namespace TwoPoint
variable {B : ℝ} {d l : ℕ} {ι : Type*} [Fintype ι]

theorem EntryLaw.lazy_wave (ν : EntryLaw B) (u : Col d) :
    (∫ x, wave (2*π*rowForm u x) ∂ν.lazyRows d) =
      (↑(∏ j, ν.lazyChar (1/4) (u j)) : ℂ) := by
  let := ν.lazy_probability (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num)
  let f := fun i (x : ℝ) => wave (2*π*u i*x)
  have he (X : Col d) : wave (2*π*rowForm u X) = ∏ i, f i (X i) := by
    simp only [rowForm,mul_sum,← mul_assoc,f,wave,Complex.ofReal_sum,sum_mul,Complex.exp_sum]
  simp_rw [he]
  rw [integral_fintype_prod_eq_prod f,Complex.ofReal_prod]
  exact prod_congr rfl fun i _ => ν.lazy_char (by norm_num) (by norm_num) (u i)

theorem EntryLaw.rectangle_cos (ν : EntryLaw B) (u : Fin l → Col d) :
    (∫ P, cos (2*π*∑ i, rowForm (u i) (P i)) ∂LazyMatrix ν l d) =
      ∏ i, ∏ j, ν.lazyChar (1/4) (u i j) := by
  rw [cos_average (by unfold rowForm; fun_prop)]
  let f := fun i (x : Col d) => wave (2*π*rowForm (u i) x)
  have he (P : Fin l → Col d) : wave (2*π*∑ i, rowForm (u i) (P i)) = ∏ i, f i (P i) := by
    simp only [mul_sum,f,wave,Complex.ofReal_sum,sum_mul,Complex.exp_sum]
  simp_rw [he]
  change (∫ P, ∏ i, f i (P i) ∂Measure.pi (fun _ => ν.lazyRows d)).re = _
  rw [integral_fintype_prod_eq_prod f]
  simp only [f,ν.lazy_wave,← Complex.ofReal_prod,Complex.ofReal_re]

theorem EntryLaw.cross_char (ν : EntryLaw B) (u : ι → ℝ) (b : ℝ)
    {e : Fin l × Fin d → ι} (he : Function.Injective e) :
    (∫ x, cos (2*π*rowForm u x + b) ∂iid ν ι) ≤
      ∫ P, cos (2*π*∑ i, rowForm (fun j => u (e (i,j))) (P i)) ∂LazyMatrix ν l d := by
  classical
  rw [cos_average (by unfold rowForm; fun_prop),ν.rectangle_cos (fun i j => u (e (i,j)))]
  apply (Complex.re_le_norm _).trans
  simp_rw [wave_add]
  rw [integral_mul_const,norm_mul,wave_norm,mul_one,ν.vector_psi,norm_prod]
  have h := prod_le_prod_of_subset_of_le_one₀ (f := fun k => ‖ν.ψ (u k)‖)
    (subset_univ (univ.image e)) (fun _ _ => norm_nonneg _) (fun k _ _ => ν.psi_bound (u k))
  rw [prod_image he.injOn,Fintype.prod_prod_type] at h
  apply h.trans
  apply prod_le_prod₀ (fun _ _ => prod_nonneg fun _ _ => norm_nonneg _)
  intro i _
  exact prod_le_prod₀ (fun _ _ => norm_nonneg _)
    (fun j _ => (lazy_majorant (norm_nonneg _) (ν.psi_bound (u (e (i,j))))).1)
end TwoPoint
