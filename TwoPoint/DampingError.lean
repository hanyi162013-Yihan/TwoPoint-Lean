import TwoPoint.SpectralPowers
/-! An exponentially small real part is added only in extra Fourier
coordinates. This is an absolute estimate before Fourier inversion. -/
noncomputable section
open Real MeasureTheory Filter Finset
open scoped RealInnerProductSpace
namespace TwoPoint.Uniform.Fresnel
variable {B D c a b h U L ε R : ℝ} {n k : ℕ} {m : Sample B} {W : m.Ω}
  {A S H F : Finset (Fin m.n)} {i : Fin m.n} {T : Operator m.n}

def sqSum (m : Sample B) (W : m.Ω) (S : Finset (Fin m.n)) (X : Col m.n) :=
  ∑ i ∈ S, (coord m W X i)^2

theorem sqSum_nonneg (m : Sample B) (W : m.Ω) (S : Finset (Fin m.n)) (X : Col m.n) :
    0 ≤ sqSum m W S X := sum_nonneg fun _ _ => sq_nonneg _

theorem sqSum_cont (m : Sample B) (W : m.Ω) (S : Finset (Fin m.n)) :
    Continuous (sqSum m W S) := continuous_finsetSum _ fun i _ =>
      (pick_cont (m.basis W i)).pow 2

theorem raw_sum (m : Sample B) (W : m.Ω) (p : Fin m.n → ℕ) (hp : ∑ i, p i = k)
    (S : Finset (Fin m.n)) :
    Integrable (fun X => |raw m W univ p X| * sqSum m W S X) (m.law.cols m.n) ∧
    (∫ X, |raw m W univ p X| * sqSum m W S X ∂m.law.cols m.n) ≤ S.card*moment B (k+2) := by
  simp only [sqSum,mul_sum]
  have hi := fun i (_ : i ∈ S) => (raw_extra m W p hp i).1
  refine ⟨integrable_finsetSum _ hi,?_⟩
  rw [integral_finsetSum _ hi]
  exact (sum_le_sum (fun i (_ : i ∈ S) => (raw_extra m W p hp i).2)).trans_eq
    (by rw [sum_const,nsmul_eq_mul])

theorem damp_error (m : Sample B) (W : m.Ω) (p : Fin m.n → ℕ) (hp : ∑ i, p i = k)
    (S : Finset (Fin m.n)) (he : 0 ≤ ε) (hR : 0 ≤ R)
    {G : Col m.n → ℂ} (hg : Continuous G) (hh : ∀ X, ‖G X‖ ≤ R * |raw m W univ p X|) :
    Integrable G (m.law.cols m.n) ∧
    ‖∫ X, G X ∂m.law.cols m.n‖ ≤
      ‖∫ X, G X*(exp (-ε*sqSum m W S X):ℂ) ∂m.law.cols m.n‖+
      R*ε*(S.card*moment B (k+2)) := by
  have hi := ((raw_moment m W p hp).1.const_mul R).mono' hg.aestronglyMeasurable
    (Eventually.of_forall hh)
  let f := fun X => (exp (-ε*sqSum m W S X):ℂ)
  have hf : Continuous f := by have := sqSum_cont m W S; unfold f; fun_prop
  have h₁ (X) : exp (-ε*sqSum m W S X) ≤ 1 :=
    exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr he) (sqSum_nonneg _ _ _ _))
  have hj : Integrable (fun X => G X*f X) (m.law.cols m.n) := by
    apply hi.norm.mono' (hg.mul hf).aestronglyMeasurable
    filter_upwards with X
    rw [Pi.mul_apply,norm_mul]
    apply mul_le_of_le_one_right (norm_nonneg _)
    unfold f
    rw [Complex.norm_real,Real.norm_of_nonneg (exp_pos _).le]
    exact h₁ X
  obtain ⟨hk,ht⟩ := raw_sum m W p hp S
  refine ⟨hi,?_⟩
  rw [add_comm]
  apply (norm_le_norm_sub_add _ _).trans
  apply add_le_add_left
  rw [← integral_sub hi hj]
  apply (norm_integral_le_integral_norm _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ R*ε))
  rw [← integral_const_mul]
  apply integral_mono (hi.sub hj).norm (hk.const_mul _)
  intro X
  dsimp only [Pi.sub_apply]
  rw [show G X-G X*f X = G X*(1-f X) by ring,norm_mul]
  have hu : ‖1-f X‖ ≤ ε*sqSum m W S X := by
    rw [show 1-f X = ↑((1:ℝ)-exp (-ε*sqSum m W S X)) by simp [f],
      Complex.norm_real,norm_of_nonneg (sub_nonneg.mpr (h₁ X))]
    linarith [add_one_le_exp (-ε*sqSum m W S X)]
  apply (mul_le_mul (hh X) hu (norm_nonneg _) (by positivity)).trans
  exact le_of_eq (by ring)
end TwoPoint.Uniform.Fresnel
