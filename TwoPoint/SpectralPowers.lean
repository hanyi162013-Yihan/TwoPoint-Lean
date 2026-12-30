import TwoPoint.ChoiceBound
/-! Projection monomials associated with the determinant expansion. -/
noncomputable section
open Real MeasureTheory Filter Finset
open scoped RealInnerProductSpace
namespace TwoPoint.Uniform.Fresnel
variable {B D c a b h U L ε R : ℝ} {n k : ℕ} {m : Sample B} {W : m.Ω}
  {A S H F : Finset (Fin m.n)} {i : Fin m.n} {T : Operator m.n}

theorem Monomial.pow {v : Vec n} {G J : Col n → ℂ} (h : Monomial G k J)
    (hv : ‖v‖ ≤ 1) (p : ℕ) :
    Monomial G (k+p) (fun X => (pick v X:ℂ)^p*J X) := by
  induction p with
  | zero => simpa
  | succ p ih =>
    convert ih.step hv using 1
    ext X
    dsimp [times]
    rw [pow_succ]
    ring

def coord (m : Sample B) (W : m.Ω) (X : Col m.n) (i : Fin m.n) :=
  pick (m.basis W i) X

def raw (m : Sample B) (W : m.Ω) (S : Finset (Fin m.n))
    (p : Fin m.n → ℕ) (X : Col m.n) := ∏ i ∈ S, (coord m W X i)^(p i)

theorem raw_cont (m : Sample B) (W : m.Ω) (S : Finset (Fin m.n)) (p : Fin m.n → ℕ) :
    Continuous (raw m W S p) :=
  continuous_finsetProd _ (fun i _ => (pick_cont (m.basis W i)).pow (p i))

theorem raw_monomial (m : Sample B) (W : m.Ω) (S : Finset (Fin m.n))
    (p : Fin m.n → ℕ) (G : Col m.n → ℂ) :
    Monomial G (∑ i ∈ S, p i) (fun X => (raw m W S p X:ℂ)*G X) := by
  induction S using Finset.induction_on with
  | empty => simpa [raw] using (Monomial.base (F := G))
  | @insert i S hi ih =>
    rw [sum_insert hi,add_comm]
    convert ih.pow ((m.basis W).norm_eq_one i).le (p i) using 1
    ext X
    rw [raw,prod_insert hi,Complex.ofReal_mul,Complex.ofReal_pow,mul_assoc]
    rfl

theorem raw_moment (m : Sample B) (W : m.Ω) (p : Fin m.n → ℕ)
    (hp : ∑ i, p i = k) :
    Integrable (fun X => |raw m W univ p X|) (m.law.cols m.n) ∧
      (∫ X, |raw m W univ p X| ∂m.law.cols m.n) ≤ moment B k := by
  have ht := raw_monomial m W univ p (fun _ => 1)
  rw [hp] at ht
  obtain ⟨hi,he⟩ := ht.moment_bound ⟨continuous_const,fun _ => norm_one⟩ m.law
  simpa only [mul_one,Complex.norm_real,Real.norm_eq_abs] using And.intro hi.norm he

theorem raw_extra (m : Sample B) (W : m.Ω) (p : Fin m.n → ℕ)
    (hp : ∑ i, p i = k) (j : Fin m.n) :
    Integrable (fun X => |raw m W univ p X| *(coord m W X j)^2) (m.law.cols m.n) ∧
      (∫ X, |raw m W univ p X| *(coord m W X j)^2 ∂m.law.cols m.n) ≤ moment B (k+2) := by
  have ht := (raw_monomial m W univ p (fun _ => 1)).pow ((m.basis W).norm_eq_one j).le 2
  rw [hp] at ht
  obtain ⟨hi,he⟩ := ht.moment_bound ⟨continuous_const,fun _ => norm_one⟩ m.law
  simpa only [mul_one,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,
    mul_comm ((pick _ _)^2),coord] using And.intro hi.norm he
end TwoPoint.Uniform.Fresnel
