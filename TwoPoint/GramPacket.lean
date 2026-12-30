import TwoPoint.DampingError
import TwoPoint.BoxGaussian
/-! One term of the fourth determinant power, with a Gaussian weight
on H and the full quadratic phase. -/
noncomputable section
open Real MeasureTheory Filter Finset
open scoped RealInnerProductSpace
namespace TwoPoint.Uniform.Fresnel
variable {B D c a b h U L ε R : ℝ} {n k : ℕ} {m : Sample B} {W : m.Ω}
  {A S H F : Finset (Fin m.n)} {i : Fin m.n} {T : Operator m.n}
variable {p : Fin m.n → ℕ} {s r u : Fin m.n → ℝ}

def packet (m : Sample B) (W : m.Ω) (H : Finset (Fin m.n)) (s r : Fin m.n → ℝ)
    (p : Fin m.n → ℕ) (X : Col m.n) : ℂ :=
  ↑((∏ i, (s i*coord m W X i)^(p i))*bell m W H s 0 X) *
    carrier (multiplier (m.basis W) r) X

theorem packet_cont (m : Sample B) (W : m.Ω) (H : Finset (Fin m.n))
    (s r : Fin m.n → ℝ) (p : Fin m.n → ℕ) : Continuous (packet m W H s r p) := by
  have hc (i) := pick_cont (m.basis W i)
  have hh := (carrier_unit (multiplier (m.basis W) r)).1
  unfold packet bell coord
  fun_prop

theorem bell_one (m : Sample B) (W : m.Ω) (H : Finset (Fin m.n))
    (s y : Fin m.n → ℝ) (X : Col m.n) : bell m W H s y X ≤ 1 :=
  prod_le_one₀ (fun _ _ => (exp_pos _).le)
    (fun _ _ => exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _)))

theorem packet_norm (H : Finset (Fin m.n)) (r : Fin m.n → ℝ)
    (hp : ∑ i, p i = k) (hs : ∀ i, 1 ≤ s i) (hR : ∀ i, s i ≤ R)
    (X : Col m.n) :
    ‖packet m W H s r p X‖ ≤ R^k * |raw m W univ p X| := by
  rw [packet,norm_mul,(carrier_unit _).2,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_mul,
    abs_of_pos (bell_pos _ _ _ _ _ _)]
  apply (mul_le_of_le_one_right (abs_nonneg _) (bell_one _ _ _ _ _ _)).trans
  simp only [mul_pow,prod_mul_distrib,abs_mul,raw]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  rw [abs_of_nonneg (prod_nonneg fun i _ => pow_nonneg (zero_le_one.trans (hs i)) _),
    ← hp,← prod_pow_eq_pow_sum]
  exact prod_le_prod₀ (fun i _ => pow_nonneg (zero_le_one.trans (hs i)) _)
    (fun i _ => pow_le_pow_left₀ (zero_le_one.trans (hs i)) (hR i) _)

def dampingParam (d r : ℝ) : ℂ := (d:ℂ)-↑(2*π*r)*Complex.I

theorem damp_eval (d r x : ℝ) : G (dampingParam d r) x =
    (exp (-d*x^2):ℂ)*wave (2*π*(r*x^2)) := by
  rw [G,dampingParam,Complex.ofReal_exp,wave,← Complex.exp_add]
  push_cast
  congr 1
  ring

theorem spectral_product (m : Sample B) (W : m.Ω) (r : Fin m.n → ℝ) (X : Col m.n) :
    carrier (multiplier (m.basis W) r) X =
      ∏ i, wave (2*π*(r i*(coord m W X i)^2)) := by
  rw [carrier,phase,multiplier_phase,mul_sum,wave,Complex.ofReal_sum,sum_mul,Complex.exp_sum]
  rfl
end TwoPoint.Uniform.Fresnel
