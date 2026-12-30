import TwoPoint.PacketSplit
/-! Cost of all selected coordinates, with the reciprocal Jacobian
retained explicitly. -/
noncomputable section
open Real MeasureTheory Filter Finset
open scoped RealInnerProductSpace
namespace TwoPoint.Uniform.Fresnel
variable {B D c a b h U L ε R : ℝ} {n k : ℕ} {m : Sample B} {W : m.Ω}
  {A S H F : Finset (Fin m.n)} {i : Fin m.n} {T : Operator m.n}
open Plane
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem gain_product {H F : Finset ι} (p : ι → ℕ) (s : ι → ℝ) (hs : ∀ i ∉ H, s i = 1)
    (U : ℝ) :
    (∏ i ∈ H ∪ F, price (s i) (gainAt F U i) (p i)) =
      (∏ i ∈ H, s i)⁻¹ * U⁻¹^F.card * ∏ i, (gainAt F U i)⁻¹^(p i) := by
  have he : (∏ i ∈ H ∪ F, s i) = ∏ i ∈ H, s i :=
    (prod_subset subset_union_left (fun i _ hi => hs i hi)).symm
  have hg : (∏ i ∈ H ∪ F, gainAt F U i) = U^F.card := by
    rw [← prod_subset (show F ⊆ H ∪ F from subset_union_right)
      (f := gainAt F U) (fun i _ hi => by simp [gainAt,hi])]
    simpa using prod_congr (s₂ := F) (g := fun _ => U) rfl
      (fun i (hi : i ∈ F) => show gainAt F U i = U by simp [gainAt,hi])
  have hh : (∏ i ∈ H ∪ F, (gainAt F U i)⁻¹^(p i)) =
      ∏ i, (gainAt F U i)⁻¹^(p i) :=
    prod_subset (subset_univ _) (fun i _ hi => by
      have hf : i ∉ F := fun h => hi (mem_union_right _ h)
      simp [gainAt,hf])
  simp only [price,one_div,mul_inv,pow_succ,prod_mul_distrib,← inv_pow]
  rw [hh,prod_inv_distrib,prod_inv_distrib,he,hg,inv_pow]
  ring

omit [Fintype ι] in
theorem price_le_one {H F : Finset ι} (p : ι → ℕ) {s : ι → ℝ} (hs : ∀ i, 1 ≤ s i)
    (hu : 1 ≤ U) :
    (∏ i ∈ H ∪ F, price (s i) (gainAt F U i) (p i)) ≤ 1 := by
  have hh (i) := one_le_mul_of_one_le_of_one_le (hs i)
    (one_le_pow₀ (gainAt_one F hu i) (n := p i+1))
  exact prod_le_one₀ (fun i _ => div_nonneg zero_le_one (zero_le_one.trans (hh i)))
    (fun i _ => (one_div_le_one_div_of_le zero_lt_one (hh i)).trans (by norm_num))

theorem param_bounds {s r : ℝ} (he : 0 < ε)
    (hr : |r| ≤ R) (hR : s^2 ≤ R) (hd : 4*((1+2*π)*R)^2 ≤ ε*D^2)
    (d : ℝ) (h₁ : ε ≤ d) (h₂ : d ≤ s^2)
    (hv : s^2*U^2 ≤ |r| ∨ (U = 1 ∧ d = s^2)) :
    0 < (dampingParam d r).re ∧ s*U ≤ √‖dampingParam d r‖ ∧
      1 ≤ (dual (dampingParam d r)).re*D^2 := by
  have hp := he.trans_le h₁
  have hz : (dampingParam d r).re = d := by simp [dampingParam]
  have hm : d ≤ ‖dampingParam d r‖ := hz.ge.trans (Complex.re_le_norm _)
  have hn := hp.trans_le hm
  refine ⟨hz.symm ▸ hp,Real.le_sqrt_of_sq_le ?_,?_⟩
  · rw [mul_pow]
    rcases hv with h|⟨rfl,rfl⟩
    · have hi := Complex.abs_im_le_norm (dampingParam d r)
      rw [show (dampingParam d r).im = -(2*π*r) by simp [dampingParam],abs_neg,abs_mul,
        abs_of_pos (by positivity : 0 < 2*π)] at hi
      exact h.trans ((le_mul_of_one_le_left (abs_nonneg _) (by linarith [pi_gt_three])).trans hi)
    simpa
  have hu : ‖dampingParam d r‖ ≤ (1+2*π)*R := by
    apply (norm_sub_le _ _).trans
    rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_of_nonneg hp.le,
      Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_pos (by positivity : 0 < 2*π)]
    linarith [mul_le_mul_of_nonneg_left hr pi_pos.le]
  rw [dual_re,hz,div_mul_eq_mul_div,le_div_iff₀ (by positivity),one_mul]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn.le hu 2)
    (by norm_num : (0:ℝ) ≤ 4)).trans (hd.trans (mul_le_mul_of_nonneg_right h₁ (sq_nonneg _)))
end TwoPoint.Uniform.Fresnel
