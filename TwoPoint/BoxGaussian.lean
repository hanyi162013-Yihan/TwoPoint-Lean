import TwoPoint.LinearMinor
/-! A Gaussian majorant in each tested coordinate. The shift can be
arbitrary and is not charged to any of the constants. -/
noncomputable section
open Real MeasureTheory Filter Finset
open scoped RealInnerProductSpace
namespace TwoPoint.Uniform.Fresnel
variable {B D c a b h U : ℝ} {p : ℕ} {z : ℂ} {m : Sample B} {W : m.Ω}
  {F : Col m.n → ℂ} {A S : Finset (Fin m.n)} {i : Fin m.n}
variable {T : Operator m.n} {g d r C L : ℝ}
variable {q : ℕ}

def bell (m : Sample B) (W : m.Ω) (A : Finset (Fin m.n))
    (u y : Fin m.n → ℝ) (X : Col m.n) :=
  ∏ i ∈ A, exp (-(u i*(pick (m.basis W i) X-y i))^2)

theorem bell_pos (m : Sample B) (W : m.Ω) (A : Finset (Fin m.n))
    (u y : Fin m.n → ℝ) (X : Col m.n) : 0 < bell m W A u y X :=
  prod_pos fun _ _ => exp_pos _

theorem bell_eq (m : Sample B) (W : m.Ω) (A : Finset (Fin m.n))
    (u y : Fin m.n → ℝ) (X : Col m.n) :
    (bell m W A u y X : ℂ) = phaseProd m W A (fun i => ↑((u i)^2)) u (fun _ => 0) y X := by
  rw [bell,Complex.ofReal_prod,phaseProd]
  apply prod_congr rfl
  intro i _
  rw [insertPhase,pow_zero,one_mul,G,Complex.ofReal_exp]
  push_cast
  ring_nf

theorem bell_param {u : ℝ} (hd : 1 ≤ D) (hu : 1 ≤ u) (hu' : 2*u ≤ D) :
    0 < ((↑(u^2)):ℂ).re ∧ 1 ≤ u ∧ (1:ℝ) ≤ 1 ∧
    u*1 ≤ √‖(↑(u^2):ℂ)‖ ∧ (0:ℕ) ≤ 16 ∧ 1 ≤ (dual (↑(u^2))).re*D^2 := by
  have hp := zero_lt_one.trans_le hu
  rw [dual_re,Complex.ofReal_re,Complex.norm_real,norm_of_nonneg (sq_nonneg _),
    sqrt_sq hp.le,mul_one]
  refine ⟨by positivity,hu,le_rfl,le_rfl,by decide,?_⟩
  field_simp
  nlinarith

theorem Control.bell_bound {u : Fin m.n → ℝ} {f : Col m.n → ℝ}
    (H : Control m W A (fun X => (f X:ℂ)) c a b)
    (hc : 0 < c) (hd : 1 ≤ D)
    (hu : ∀ i ∈ A, 1 ≤ u i ∧ 2*u i ≤ D) (y : Fin m.n → ℝ) :
    Integrable (fun X => f X*bell m W A u y X) (m.law.cols m.n) ∧
    (∫ X, f X*bell m W A u y X ∂m.law.cols m.n) ≤
      (a*factor c^A.card + b*(D^18*factor 1)^A.card)*(∏ i ∈ A, (u i)⁻¹) := by
  have h := H.iterate y hc hd (Subset.rfl : A ⊆ A)
    (p := fun _ => 0) (h := u) (U := fun _ => 1) (z := fun i => ↑((u i)^2))
    (fun i hi => bell_param hd (hu i hi).1 (hu i hi).2)
  have he := h.finish
  have hi := h.1
  simp_rw [← bell_eq,← Complex.ofReal_mul] at he hi
  simp only [price,one_pow,mul_one,one_div,← add_mul,integral_complex_ofReal,Complex.norm_real,
    Real.norm_eq_abs] at he
  exact ⟨by simpa using hi.re,(le_abs_self _).trans he⟩

end TwoPoint.Uniform.Fresnel
