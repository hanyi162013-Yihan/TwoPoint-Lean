import TwoPoint.PacketBound
/-! Reassemble the common majorant without counting the number of
label choices. Both principal and error terms are sums with the
original nonnegative Cauchy–Binet coefficients. -/
noncomputable section
open Real MeasureTheory Filter Finset
open scoped RealInnerProductSpace
namespace TwoPoint.Uniform.Fresnel
variable {B D c a b h U L ε R : ℝ} {n k : ℕ} {m : Sample B} {W : m.Ω}
  {A S H F : Finset (Fin m.n)} {i : Fin m.n} {T : Operator m.n}
variable {p : Fin m.n → ℕ} {s r u : Fin m.n → ℝ}
variable {δ C : ℝ}
open Plane

def density (m : Sample B) (W : m.Ω) (H : Finset (Fin m.n))
    (s x y : Fin m.n → ℝ) (X : Col m.n) :=
  (gram x y (fun i => s i*coord m W X i))^4*bell m W H s 0 X

theorem density_nonneg (m : Sample B) (W : m.Ω) (H : Finset (Fin m.n))
    (s x y : Fin m.n → ℝ) (X : Col m.n) : 0 ≤ density m W H s x y X :=
  mul_nonneg (by positivity) (bell_pos _ _ _ _ _ _).le

def blend (m : Sample B) (W : m.Ω) (H : Finset (Fin m.n))
    (s x y r : Fin m.n → ℝ) (X : Col m.n) :=
  (density m W H s x y X:ℂ)*carrier (multiplier (m.basis W) r) X

theorem blend_eq (m : Sample B) (W : m.Ω) (H : Finset (Fin m.n))
    (s x y r : Fin m.n → ℝ) (X : Col m.n) :
    blend m W H s x y r X =
      ∑ a : Pairs4 (Fin m.n), (gramCoeff x y a:ℂ)*packet m W H s r (Plane.degree a) X := by
  rw [blend,density,gram_pow,sum_mul,Complex.ofReal_sum,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  simp only [packet,Complex.ofReal_mul]
  ring

set_option maxHeartbeats 600000 in
theorem collect (m : Sample B) (W : m.Ω) (H : Finset (Fin m.n))
    (s x y r v : Fin m.n → ℝ) {K e : ℝ}
    (h : ∀ p, (∑ i, p i) = 16 → Integrable (packet m W H s r p) (m.law.cols m.n) ∧
      ‖∫ X, packet m W H s r p X ∂m.law.cols m.n‖ ≤ K*(∏ i, v i^p i)+e) :
    Integrable (blend m W H s x y r) (m.law.cols m.n) ∧
    ‖∫ X, blend m W H s x y r X ∂m.law.cols m.n‖ ≤
      K*(gram x y v)^4+e*(gram x y (fun _ => 1))^4 := by
  let J := fun a : Pairs4 (Fin m.n) => fun X =>
    (gramCoeff x y a:ℂ)*packet m W H s r (Plane.degree a) X
  have hj (a) (_ : a ∈ univ) : Integrable (J a) (m.law.cols m.n) :=
    (h _ (degree_sum a)).1.const_mul _
  have he : blend m W H s x y r = fun X => ∑ a, J a X :=
    funext (blend_eq _ _ _ _ _ _ _)
  rw [he]
  refine ⟨integrable_finsetSum _ hj,?_⟩
  rw [integral_finsetSum _ hj,← coeff_sum,gram_pow,mul_sum,mul_sum,← sum_add_distrib]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro a _
  unfold J
  rw [integral_const_mul,norm_mul,Complex.norm_real,norm_of_nonneg (coeff_nonneg _ _ _)]
  apply (mul_le_mul_of_nonneg_left (h _ (degree_sum a)).2 (coeff_nonneg _ _ _)).trans
  exact le_of_eq (by ring)

end TwoPoint.Uniform.Fresnel
