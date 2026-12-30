import TwoPoint.RegularPair
/-! In dimension one use the eighth power of the scalar Gram entry.
Grouping the sixteen factors into four pairs lets us use the same
monomial integral estimate as in the planar proof. -/
noncomputable section
open Real MeasureTheory Filter Finset
open scoped RealInnerProductSpace
namespace TwoPoint.Uniform.Line
open Plane Fresnel
variable {ι : Type*} [DecidableEq ι] [Fintype ι] {M U V : ℝ} {J : Finset ι}
variable {H F : Finset ι} {f g : ι → ℝ} {z : ℝ × ℝ} {L r t : ℝ}

def minorSq (f g : ι → ℝ) (i j : ι) := (f i*g j)^2

def gramCoeff (f g : ι → ℝ) (a : Pairs4 ι) :=
  ∏ k, minorSq f g (a k).1 (a k).2

def gram (f g v : ι → ℝ) := ∑ i, ∑ j, minorSq f g i j*(v i^2*v j^2)

omit [DecidableEq ι] in
theorem gram_nonneg (f g v : ι → ℝ) : 0 ≤ gram f g v :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (by positivity)

omit [DecidableEq ι] [Fintype ι] in
theorem coeff_nonneg (f g : ι → ℝ) (a : Pairs4 ι) : 0 ≤ gramCoeff f g a :=
  prod_nonneg fun _ _ => sq_nonneg _

theorem gram_pow (f g v : ι → ℝ) :
    (gram f g v)^4 = ∑ a : Pairs4 ι, gramCoeff f g a * ∏ i, (v i)^(Plane.degree a i) := by
  let F := fun (_ : Fin 4) (a : ι × ι) => minorSq f g a.1 a.2*(v a.1^2*v a.2^2)
  have h : ∏ k, ∑ a, F k a = (gram f g v)^4 := by
    simp [F,Fintype.sum_prod_type,gram]
  rw [← h,Fintype.prod_sum F]
  apply sum_congr rfl
  intro a _
  rw [degree_eval,gramCoeff,← prod_mul_distrib]

theorem coeff_sum (f g : ι → ℝ) :
    ∑ a : Pairs4 ι, gramCoeff f g a = (gram f g (fun _ => 1))^4 := by
  simp [gram_pow]

def massSq (f v : ι → ℝ) := ∑ i, (f i*v i)^2

omit [DecidableEq ι] in
theorem gram_sq (f v : ι → ℝ) : gram f f v = massSq f v^2 := by
  unfold gram massSq
  rw [sq, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun j _ => by unfold minorSq; ring

variable {B D c a b h U δ C ε R N x y α d l K t r M : ℝ}
  {m : Sample B} {W : m.Ω} {i : Fin m.n}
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
end TwoPoint.Uniform.Line
