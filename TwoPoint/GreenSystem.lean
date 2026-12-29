import TwoPoint.SchurFormula

/-! The resolvent is determined by two real equations, even when
eigenvalues have multiplicity. -/
noncomputable section
open Real Finset
open scoped RealInnerProductSpace
namespace TwoPoint
variable {v : ℝ}

theorem green_system (t y u w : ℝ) (hv : 0 < v) :
    t*u+v*w = y ∧ t*w-v*u = 0 ↔
      u = (green t v).re*y ∧ w = (green t v).im*y := by
  have h : 0 < t^2+v^2 := by positivity
  simp only [green,poisson]
  constructor
  · rintro ⟨h₁,h₂⟩
    constructor
    · field_simp
      linear_combination t * h₁ - v * h₂
    · field_simp
      linear_combination v * h₁ + t * h₂
  · rintro ⟨rfl,rfl⟩
    constructor <;> field_simp
    ring

namespace Sample
variable {B : ℝ} (s : Sample B) (L x : ℝ)

def greenPair (v : ℝ) (p : s.Ω × Vec s.n) :=
  (multiplier (s.basis p.1) (fun i => (green (s.levels p.1 L x i) v).re) p.2,
   multiplier (s.basis p.1) (fun i => (green (s.levels p.1 L x i) v).im) p.2)

theorem green_pair_iff (hv : 0 < v) (ω : s.Ω) (X u w : Vec s.n) :
    L • s.op ω u - x • u + v • w = X ∧ L • s.op ω w - x • w - v • u = 0 ↔
      (u,w) = s.greenPair L x v (ω,X) := by
  have equate (a b : Vec s.n) :
      a = b ↔ ∀ i, ⟪s.basis ω i,a⟫ = ⟪s.basis ω i,b⟫ :=
    ⟨fun h _ => by rw [h],basis_ext _⟩
  simp only [greenPair,Prod.mk.injEq,equate,inner_add_right,inner_sub_right,inner_zero_right,
    real_inner_smul_right,op_inner,multiplier_inner,← forall_and]
  apply forall_congr'
  intro i
  unfold levels
  simpa only [sub_mul,mul_assoc] using green_system (L*s.ev ω i-x)
    ⟪s.basis ω i,X⟫ ⟪s.basis ω i,u⟫ ⟪s.basis ω i,w⟫ hv

theorem green_pair_value (v : ℝ) (p : s.Ω × Vec s.n) :
    resolventForm (s.basis p.1) (s.levels p.1 L x) v p.2 =
      (↑⟪p.2,(s.greenPair L x v p).1⟫ : ℂ) + ↑⟪p.2,(s.greenPair L x v p).2⟫ * Complex.I := by
  simp only [greenPair,multiplier_phase,resolventForm,Complex.ofReal_sum,sum_mul,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [Complex.ofReal_mul,Complex.ofReal_mul]
  generalize green _ _ = z
  generalize (↑(⟪s.basis p.1 i,p.2⟫^2) : ℂ) = r
  linear_combination -r * Complex.re_add_im z

end Sample
end TwoPoint
