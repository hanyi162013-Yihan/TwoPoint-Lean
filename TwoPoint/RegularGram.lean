import TwoPoint.MoveSchur
/-! A quantitative two-dimensional regular-value region with fixed
lower and upper bounds on the eigenvalues of the Gram matrix. -/
noncomputable section
open MeasureTheory Real
open scoped RealInnerProductSpace
namespace TwoPoint.Uniform
variable {n : ℕ} {R N r h : ℝ} {u v x y : Vec n}

def gramTest (R : ℝ) (x y : Vec n) :=
  1/16 ≤ ‖x‖ ∧ ‖x‖ ≤ 2*R ∧ 1/16 ≤ ‖y‖ ∧ ‖y‖ ≤ 2*R ∧ |⟪x,y⟫| ≤ 1/512

theorem gram_quadratic (hg : gramTest R x y) (a b : ℝ) :
    (a^2+b^2)/512 ≤ ‖a • x + b • y‖^2 ∧
      ‖a • x + b • y‖^2 ≤ (4*R^2+1/512)*(a^2+b^2) := by
  obtain ⟨hx,hx',hy,hy',hc⟩ := hg
  have he : |2*a*b*⟪x,y⟫| ≤ (a^2+b^2)/512 := by
    rw [abs_mul,div_eq_mul_one_div]
    apply mul_le_mul _ hc (abs_nonneg _) (by positivity)
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (a-b),sq_nonneg (a+b)]
  have h₁ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hx 2) (sq_nonneg a)
  have h₂ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hy 2) (sq_nonneg b)
  have h₃ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hx' 2) (sq_nonneg a)
  have h₄ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hy' 2) (sq_nonneg b)
  rw [norm_add_sq_real,norm_smul,norm_smul,mul_pow,mul_pow,Real.norm_eq_abs,Real.norm_eq_abs,
    sq_abs,sq_abs,real_inner_smul_left,real_inner_smul_right]
  rw [abs_le] at he
  constructor <;> linarith

def slack (R : ℝ) := 1/(4096*R)
theorem moved_norm (hR : 1 ≤ R) (hu : 1/8 ≤ ‖u‖) (hu' : ‖u‖ ≤ R)
    (hx : ‖x-u‖ ≤ slack R) : 1/16 ≤ ‖x‖ ∧ ‖x‖ ≤ 2*R := by
  have ha : slack R ≤ 1/4096 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have h₁ := norm_sub_norm_le x u
  have h₂ := norm_sub_norm_le u x
  rw [norm_sub_rev] at h₂
  constructor <;> linarith

theorem moved_gram (hR : 1 ≤ R) (hn : 1024 ≤ N)
    (hu : 1/8 ≤ ‖u‖) (hu' : ‖u‖ ≤ R) (hv : 1/8 ≤ ‖v‖) (hv' : ‖v‖ ≤ R)
    (ho : ⟪u,v⟫ = -1/N) (hx : ‖x-u‖ ≤ slack R) (hy : ‖y-v‖ ≤ slack R) :
    gramTest R x y := by
  obtain ⟨h₁,h₂⟩ := moved_norm hR hu hu' hx
  obtain ⟨h₃,h₄⟩ := moved_norm hR hv hv' hy
  refine ⟨h₁,h₂,h₃,h₄,?_⟩
  have hr : 0 < R := by linarith
  have ht : 0 < N := by linarith
  have he : ⟪x,y⟫ = ⟪x-u,y⟫ + (⟪u,y-v⟫+⟪u,v⟫) := by
    rw [inner_sub_left,inner_sub_right]
    ring
  rw [he]
  have ha := (abs_real_inner_le_norm (x-u) y).trans
    (mul_le_mul hx h₄ (norm_nonneg _) (by unfold slack; positivity))
  have hb := (abs_real_inner_le_norm u (y-v)).trans
    (mul_le_mul hu' hy (norm_nonneg _) hr.le)
  have hc : |⟪u,v⟫| ≤ 1/1024 := by
    rw [ho,abs_div,abs_neg,abs_one,abs_of_pos ht]
    exact one_div_le_one_div_of_le (by norm_num) hn
  apply (abs_add_le _ _).trans
  apply (add_le_add ha ((abs_add_le _ _).trans (add_le_add hb hc))).trans
  unfold slack
  field_simp
  linarith

def price (R : ℝ) := 1+2*R^2
theorem move_small (hr : 0 ≤ r) (hh : 0 < h) (hu : ‖u‖ ≤ R)
    (hs : r/h*R ≤ slack R) (hx : ‖x-u‖ ≤ r/h*‖u‖) : ‖x-u‖ ≤ slack R :=
  hx.trans ((mul_le_mul_of_nonneg_left hu (div_nonneg hr hh.le)).trans hs)
end TwoPoint.Uniform
