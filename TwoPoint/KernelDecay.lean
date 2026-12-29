import TwoPoint.Projection
import TwoPoint.Cancellation

/-! The many-direction estimate (5.8) for the kernel in (3.7). The
coefficient threshold can be any positive constant. -/
noncomputable section
open MeasureTheory Real Finset
open scoped RealInnerProductSpace
namespace TwoPoint
variable {n : ℕ} {B q d t : ℝ}

def EigenAction (e : OrthonormalBasis (Fin n) ℝ (Vec n)) (R : Operator n) (f : Fin n → ℝ) :=
  ∀ i x, ⟪e i,R x⟫ = f i*⟪e i,x⟫

theorem EigenAction.norm_sq {e : OrthonormalBasis (Fin n) ℝ (Vec n)} {R : Operator n}
    {f : Fin n → ℝ} (h : EigenAction e R f) (x : Vec n) :
    ‖R x‖^2 = ∑ i, (f i)^2*⟪e i,x⟫^2 := by
  rw [← e.sum_sq_inner_right]
  simp only [h _ _,mul_pow]

theorem EigenAction.lower {e : OrthonormalBasis (Fin n) ℝ (Vec n)} {R : Operator n}
    {f : Fin n → ℝ} (h : EigenAction e R f) (J : Finset (Fin n))
    (ht : 0 < t) (hj : ∀ i ∈ J, t ≤ |f i|) (x : Vec n) :
    t^2*(∑ i ∈ J, ⟪e i,x⟫^2) ≤ ‖R x‖^2 := by
  rw [h.norm_sq,mul_sum]
  apply le_trans _ (sum_le_univ_sum_of_nonneg (s := J) (fun _ => by positivity))
  apply sum_le_sum
  intro i hi
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  simpa only [sq_abs] using pow_le_pow_left₀ ht.le (hj i hi) 2

def kernelRate (B q d t : ℝ) := q*smallConst B*(min (d*t^2) (projectionScale B))/8/3

theorem kernelRate_pos (B : ℝ) (hq : 0 < q) (hd : 0 < d) (ht : 0 < t) :
    0 < kernelRate B q d t := by
  have := (smallConst_bounds B).1
  have := projectionScale_pos B
  unfold kernelRate
  positivity

theorem kernel_upper (ν : EntryLaw B) (hq : 0 ≤ q) (hq' : q ≤ 1)
    (hd : 0 ≤ d) (R : Operator n) : kernelF ν q d R ≤ 1 := by
  let := ν.lazy_probability hq hq'
  have hi := damping_integrable (ν := productLaw (ν.lazyLaw q) (Fin n))
    (R.continuous_of_finiteDimensional.comp column_continuous) hd
  apply (integral_mono hi (integrable_const (1:ℝ)) (fun _ => (damping_bounds hd R _).2)).trans
  simp

theorem kernel_decay (ν : EntryLaw B) (hq : 0 < q) (hq' : q ≤ 1) (hd : 0 < d)
    {e : OrthonormalBasis (Fin n) ℝ (Vec n)} {R : Operator n} {f : Fin n → ℝ}
    (h : EigenAction e R f) (J : Finset (Fin n)) (ht : 0 < t) (hj : ∀ i ∈ J, t ≤ |f i|) :
    kernelF ν q d R ≤ err (kernelRate B q d t) J.card := by
  let := ν.lazy_probability hq.le hq'
  let μ := productLaw (ν.lazyLaw q) (Fin n)
  let a := min (d*t^2) (projectionScale B)
  have ha : 0 < a := lt_min (by positivity) (projectionScale_pos B)
  have he := projection_damping e J ν hq hq' ha (min_le_right _ _)
  simp_rw [← projection_sq] at he
  apply le_trans _ he
  have hi := damping_integrable (ν := μ) (R.continuous_of_finiteDimensional.comp column_continuous) hd.le
  have hi' := damping_integrable (ν := μ) (synthesis_continuous (projected e J)) ha.le
  apply integral_mono hi hi'
  intro x
  change exp (-d*‖R (column x)‖^2) ≤ exp (-a*‖synthesis (projected e J) x‖^2)
  rw [exp_le_exp,neg_mul,neg_mul,neg_le_neg_iff,projection_sq]
  apply (mul_le_mul_of_nonneg_right (min_le_left _ _)
    (sum_nonneg (fun _ _ => sq_nonneg _))).trans
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (h.lower J ht hj _) hd.le

namespace Sample
variable (s : Sample B) (ω : s.Ω)

theorem single_action (a x : ℝ) : EigenAction (s.basis ω) (x • s.resolvent ω a)
    (fun i => x/(s.eig ω i-a)) := by
  intro i z
  dsimp only
  rw [LinearMap.smul_apply,real_inner_smul_right,resolvent,multiplier_inner,reciprocal,
    ← mul_assoc,div_eq_mul_inv]

theorem double_action (a b x y : ℝ) : EigenAction (s.basis ω)
    (x • s.resolvent ω a+y • s.resolvent ω b) (fun i => coeff a b x y (s.eig ω i)) := by
  intro i z
  rw [LinearMap.add_apply,inner_add_right,s.single_action ω a x i z,s.single_action ω b y i z,
    ← add_mul]
  rfl
end Sample
end TwoPoint
