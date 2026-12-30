import TwoPoint.AffineArea
/-! Planar Cauchy–Binet, the deletion scores and their trace.
Coordinates are used throughout so the volume is ordinary product
Lebesgue measure. -/
noncomputable section
open Real Finset
namespace TwoPoint.Uniform.Plane
variable {ι : Type*} (I : Finset ι) (f g : ι → ℝ)

def form (z : ℝ × ℝ) := ∑ i ∈ I, (f i*z.1+g i*z.2)^2
def det := (∑ i ∈ I, f i^2)*(∑ i ∈ I, g i^2) - (∑ i ∈ I, f i*g i)^2
def score (i : ι) := ∑ j ∈ I, (f i*g j-g i*f j)^2

theorem form_nonneg (z : ℝ × ℝ) : 0 ≤ form I f g z :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem form_mono {J : Finset ι} (h : J ⊆ I) (z : ℝ × ℝ) :
    form J f g z ≤ form I f g z :=
  sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => sq_nonneg _)

theorem form_eq (x y : ℝ) :
    form I f g (x,y) = (∑ i ∈ I, f i^2)*x^2 + 2*(∑ i ∈ I, f i*g i)*x*y +
      (∑ i ∈ I, g i^2)*y^2 := by
  unfold form
  simp only [sum_mul,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun i _ => by ring

theorem score_nonneg (i : ι) : 0 ≤ score I f g i := sum_nonneg fun _ _ => sq_nonneg _

theorem score_eq (i : ι) :
    score I f g i = f i^2*(∑ j ∈ I, g j^2)-2*f i*g i*(∑ j ∈ I, f j*g j)+
      g i^2*(∑ j ∈ I, f j^2) := by
  unfold score
  simp only [mul_sum,← sum_sub_distrib,← sum_add_distrib]
  exact sum_congr rfl fun j _ => by ring

theorem binet : ∑ i ∈ I, score I f g i = 2*det I f g := by
  simp_rw [score_eq,sum_add_distrib,sum_sub_distrib,← sum_mul,
    show ∀ i, 2*f i*g i = 2*(f i*g i) by intro; ring,← mul_sum]
  unfold det
  ring

theorem det_nonneg : 0 ≤ det I f g := by
  have h := sum_nonneg (s := I) (fun i _ => score_nonneg I f g i)
  rw [binet] at h
  linarith

theorem det_mono {J : Finset ι} (h : J ⊆ I) :
    det J f g ≤ det I f g := by
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 2)
  rw [← binet,← binet]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg h (fun i _ _ => score_nonneg I f g i))
  exact sum_le_sum fun i _ => sum_le_sum_of_subset_of_nonneg h (fun j _ _ => sq_nonneg _)

theorem score_ineq (i : ι) (z : ℝ × ℝ) :
    det I f g*(f i*z.1+g i*z.2)^2 ≤ score I f g i*form I f g z := by
  obtain ⟨x,y⟩ := z
  rw [form_eq,score_eq,det]
  dsimp only
  linarith only [sq_nonneg (((∑ j ∈ I, f j*g j)*f i-(∑ j ∈ I, f j^2)*g i)*x +
    ((∑ j ∈ I, g j^2)*f i-(∑ j ∈ I, f j*g j)*g i)*y)]

theorem complete_square (x y : ℝ) :
    (∑ i ∈ I, f i^2)*form I f g (x,y) =
    ((∑ i ∈ I, f i^2)*x+(∑ i ∈ I, f i*g i)*y)^2 + det I f g*y^2 := by
  rw [form_eq,det]
  ring

def regular (l : ℝ) := ∀ x y : ℝ, l*(x^2+y^2) ≤ form I f g (x,y)

theorem regular_det {l : ℝ} (hl : 0 < l) (h : regular I f g l) :
    l^2 ≤ det I f g := by
  let A := ∑ i ∈ I, f i^2
  let B := ∑ i ∈ I, f i*g i
  have hA : l ≤ A := by simpa [form,A] using h 1 0
  have hAp := hl.trans_le hA
  have h₁ : l*A^2 ≤ form I f g (-B,A) :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _)) hl.le).trans (h _ _)
  have h₂ := mul_le_mul_of_nonneg_left h₁ hAp.le
  change A * (l*A^2) ≤ (∑ i ∈ I, f i^2)*form I f g (-B,A) at h₂
  rw [complete_square, show (∑ i ∈ I, f i^2)* -B+(∑ i ∈ I, f i*g i)*A = 0 by
    change A * -B+B*A = 0
    ring,zero_pow (by decide : 2 ≠ 0),zero_add,← mul_assoc] at h₂
  have h₃ := le_of_mul_le_mul_right h₂ (by positivity)
  nlinarith
end TwoPoint.Uniform.Plane
