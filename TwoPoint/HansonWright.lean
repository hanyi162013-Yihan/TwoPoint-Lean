import TwoPoint.SpectralForm

/-! A two-sided Hanson–Wright bound adapted to a resolvent at
microscopic height v. Its spectral weights have maximum 1/v and
sum of squares at most C/v. -/
noncomputable section
open MeasureTheory Real Finset
open scoped RealInnerProductSpace
namespace TwoPoint
variable {n : ℕ} {B C a v : ℝ}
def hwStep (B C a : ℝ) := min (hwRadius B) (a/(2*hwCost B*C))
def hwRate (B C a : ℝ) := hwStep B C a*a/2

theorem hwStep_pos (B : ℝ) (hc : 0 < C) (ha : 0 < a) : 0 < hwStep B C a :=
  lt_min (hwRadius_pos _) (by have := hwCost_pos B; positivity)

theorem hwRate_pos (B : ℝ) (hc : 0 < C) (ha : 0 < a) : 0 < hwRate B C a :=
  div_pos (mul_pos (hwStep_pos B hc ha) ha) (by norm_num)

def fluct (e : OrthonormalBasis (Fin n) ℝ (Vec n)) (f : Fin n → ℝ) (x : Col n) :=
  ∑ i, f i*(⟪e i,column x⟫^2-1)

theorem hw_upper (ν : EntryLaw B) (e : OrthonormalBasis (Fin n) ℝ (Vec n))
    {f : Fin n → ℝ} (hc : 0 < C) (ha : 0 < a) (hv : 0 < v)
    (h : ∀ i, |f i| ≤ 1/v) (hs : ∑ i, (f i)^2 ≤ C/v) :
    (iid ν (Fin n)).real {x | a ≤ fluct e f x} ≤ err (hwRate B C a) v := by
  let b := hwStep B C a
  let t := b*v
  have hb : 0 < b := hwStep_pos B hc ha
  have ht : 0 < t := mul_pos hb hv
  have hk := hwCost_pos B
  let g := fun i => t*f i
  have hg (i : Fin n) : |g i| ≤ hwRadius B := by
    rw [show g i = t*f i from rfl,abs_mul,abs_of_pos ht]
    apply (mul_le_mul_of_nonneg_left (h i) ht.le).trans
    rw [show t*(1/v) = b by unfold t; field_simp]
    exact min_le_left _ _
  have hQ := RealForm.quad_upper ν (RealForm.spectral e g) (RealForm.spectral_symm e g)
    (RealForm.spectral_contract e g hg) (t*a)
  rw [RealForm.spectral_weight] at hQ
  apply le_trans _ (hQ.trans ?_)
  · apply measureReal_mono _ (measure_ne_top _ _)
    intro x hx
    change t*a ≤ RealForm.quad (RealForm.spectral e g) x-RealForm.trace (RealForm.spectral e g)
    rw [RealForm.spectral_quad,RealForm.spectral_trace,← sum_sub_distrib]
    apply (mul_le_mul_of_nonneg_left (show a ≤ fluct e f x from hx) ht.le).trans
    rw [fluct,mul_sum]
    exact sum_le_sum fun i _ => le_of_eq (by unfold g; ring)
  · apply exp_le_exp.mpr
    simp only [g,mul_pow,← mul_sum]
    have h₁ : b ≤ a/(2*hwCost B*C) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h₁
    have h₂ := mul_le_mul_of_nonneg_right h₁ ht.le
    have h₃ : hwCost B*(t^2*(C/v)) ≤ t*a/2 := by
      unfold t at h₂ ⊢
      field_simp
      nlinarith
    have h₄ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs (sq_nonneg t)) hk.le
    change _ ≤ -(b*a/2)*v
    rw [show -(b*a/2)*v = -(t*a/2) by unfold t; ring]
    linarith

theorem hanson_wright (ν : EntryLaw B) (e : OrthonormalBasis (Fin n) ℝ (Vec n))
    {f : Fin n → ℝ} (hc : 0 < C) (ha : 0 < a) (hv : 0 < v)
    (h : ∀ i, |f i| ≤ 1/v) (hs : ∑ i, (f i)^2 ≤ C/v) :
    (iid ν (Fin n)).real {x | a ≤ |fluct e f x|} ≤ 2*err (hwRate B C a) v := by
  let g := fun i => -f i
  have hg (i) : |g i| ≤ 1/v := by simpa only [g,abs_neg] using h i
  have hg' : ∑ i, (g i)^2 ≤ C/v := by simpa only [g,neg_sq] using hs
  have hsub : {x | a ≤ |fluct e f x|} ⊆ {x | a ≤ fluct e f x} ∪ {x | a ≤ fluct e g x} := by
    intro x hx
    have hh : fluct e g x = -fluct e f x := by simp [fluct,g,neg_mul]
    change a ≤ fluct e f x ∨ a ≤ fluct e g x
    rw [hh]
    change a ≤ |fluct e f x| at hx
    rw [abs_eq_max_neg] at hx
    exact le_max_iff.mp hx
  apply (measureReal_mono hsub (measure_ne_top _ _)).trans
  apply (measureReal_union_le _ _).trans
  rw [two_mul]
  exact add_le_add (hw_upper ν e hc ha hv h hs) (hw_upper ν e hc ha hv hg hg')
end TwoPoint
