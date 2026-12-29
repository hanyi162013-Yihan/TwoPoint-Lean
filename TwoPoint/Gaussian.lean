import TwoPoint.Torus

/-! §11.1. The Gaussian first Fourier mode and the lower bound for
the expected squared lattice distance. The same Gaussian perturbation
is used for every coordinate. -/
noncomputable section
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped RealInnerProductSpace
namespace TwoPoint

def modeGain (b : ℝ) := 1-exp (-(8*π^2*b^2))
def torRate (b : ℝ) := modeGain b / (64*π^2)

theorem modeGain_pos {b : ℝ} (hb : 0 < b) : 0 < modeGain b :=
  sub_pos.mpr (exp_lt_one_iff.mpr (by apply neg_neg_of_pos; positivity))

theorem modeGain_le (b : ℝ) : modeGain b ≤ 1 := sub_le_self _ (exp_pos _).le

private theorem chord {v u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) :
    (1-exp (-v))*u ≤ 1-exp (-(v*u)) := by
  have h := convexOn_exp.2 (Set.mem_univ (-v)) (Set.mem_univ 0) hu (sub_nonneg.mpr hu')
    (by ring : u+(1-u)=1)
  simp only [smul_eq_mul,mul_zero,add_zero,Real.exp_zero] at h
  rw [show -(v*u)=u*(-v) by ring]
  linarith

theorem mode_lower {b l R y : ℝ} (hl : 0 < l) (hb : l ≤ b)
    (hR : 0 ≤ R) (hr : R ≤ 4) :
    modeGain l*R/8 + 2*tor y^2 ≤ 1-exp (-(2*π^2*b^2*R))*cos (2*π*y) := by
  let e := exp (-(2*π^2*b^2*R))
  have he : 0 < e := exp_pos _
  have he1 : e ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  have h₁ : modeGain l*R/4 ≤ 1-e := by
    have h := chord (v := 8*π^2*l^2) (u := R/4) (by positivity) (by linarith)
    have hle : e ≤ exp (-(8*π^2*l^2*(R/4))) := by
      apply exp_le_exp.mpr
      have hh : l^2 ≤ b^2 := by nlinarith
      linarith [mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 2*π^2*R)]
    unfold modeGain
    linarith
  have h₂ : 4*tor y^2 ≤ 1-e*cos (2*π*y) := by
    have hc := (tor_cos y).1
    rcases le_total 0 (cos (2*π*y)) with h|h
    · linarith [mul_le_of_le_one_left h he1, sq_nonneg (tor y)]
    · linarith [mul_nonpos_of_nonneg_of_nonpos he.le h,Real.neg_one_le_cos (2*π*y)]
  change _ ≤ 1-e*cos (2*π*y)
  linarith [mul_le_of_le_one_right he.le (Real.cos_le_one (2*π*y))]

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem gaussian_cos (v : E) (a : ℝ) :
    (∫ g, Real.cos (a+⟪g,v⟫) ∂stdGaussian E) =
    Real.exp (-‖v‖^2/2)*Real.cos a := by
  let f := fun g : E => Complex.exp (((a+⟪g,v⟫ : ℝ) : ℂ)*Complex.I)
  have hi : Integrable f (stdGaussian E) := by
    refine (integrable_const (1:ℝ)).mono' ?_ (Eventually.of_forall ?_)
    · unfold f; fun_prop
    · intro g
      exact (Complex.norm_exp_ofReal_mul_I _).le
  have he : (∫ g, f g ∂stdGaussian E) =
      Complex.exp ((a:ℂ)*Complex.I) * charFun (stdGaussian E) v := by
    unfold f
    rw [charFun_apply, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with g
    rw [Complex.ofReal_add,add_mul,Complex.exp_add]
  have hh := Complex.reCLM.integral_comp_comm hi
  rw [he,charFun_stdGaussian] at hh
  have hcast : -(‖v‖:ℂ)^2 / 2 = ((-‖v‖^2/2:ℝ):ℂ) := by push_cast; rfl
  rw [hcast,← Complex.ofReal_exp] at hh
  rw [mul_comm (Real.exp _)]
  simpa only [f,Complex.reCLM_apply,Complex.exp_ofReal_mul_I_re,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero] using hh

theorem gaussian_shift_cos (u : E) (b y : ℝ) :
    (∫ g, cos (2*π*(y+b*⟪g,u⟫)) ∂stdGaussian E) =
      exp (-(2*π^2*b^2*‖u‖^2))*cos (2*π*y) := by
  have h := gaussian_cos ((2*π*b) • u) (2*π*y)
  simp_rw [real_inner_smul_right,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs] at h
  rw [show -(2*π^2*b^2*‖u‖^2) = -((2*π*b)^2*‖u‖^2)/2 by ring, ← h]
  apply integral_congr_ae
  filter_upwards with g
  congr 1
  ring

theorem tor_integrable (u : E) (b y : ℝ) :
    Integrable (fun g => tor (y+b*⟪g,u⟫)^2) (stdGaussian E) := by
  have ht := tor_lipschitz.continuous
  refine (integrable_const ((1/2:ℝ)^2)).mono' (by fun_prop) (Eventually.of_forall ?_)
  intro g
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (tor_nonneg _) (tor_le_half _) _

theorem gaussian_row {l b : ℝ} (hl : 0 < l) (hb : l ≤ b) (u : E) (y : ℝ)
    (hu : ‖u‖^2 ≤ 4) :
    modeGain l*‖u‖^2/8 + 2*tor y^2 ≤
      2*π^2*(∫ g, tor (y+b*⟪g,u⟫)^2 ∂stdGaussian E) := by
  have hi : Integrable (fun g => cos (2*π*(y+b*⟪g,u⟫))) (stdGaussian E) := by
    refine (integrable_const (1:ℝ)).mono' (by fun_prop) (Eventually.of_forall ?_)
    intro g
    rw [Real.norm_eq_abs]
    exact abs_cos_le_one _
  apply (mode_lower hl hb (sq_nonneg _) hu).trans
  rw [← gaussian_shift_cos,← integral_const_mul]
  have h := integral_mono ((integrable_const (1:ℝ)).sub hi)
    ((tor_integrable u b y).const_mul (2*π^2)) (fun g => (tor_cos _).2)
  simp only [Pi.sub_apply] at h
  rw [integral_sub (integrable_const _) hi,integral_const] at h
  simpa using h

theorem gaussian_energy {ι : Type*} [Fintype ι] (U : ι → E) (y : ι → ℝ)
    {l b k : ℝ} (hl : 0 < l) (hb : l ≤ b) (hu : ∀ i, ‖U i‖^2 ≤ 4)
    (hhs : k/4 ≤ ∑ i, ‖U i‖^2) :
    torRate l*(k+torSq y) ≤
      ∫ g, torSq (fun i => y i+b*⟪g,U i⟫) ∂stdGaussian E := by
  have h := sum_le_sum (s := univ) fun i _ => gaussian_row hl hb (U i) (y i) (hu i)
  simp only [sum_add_distrib, ← sum_div, ← mul_sum] at h
  unfold torRate torSq
  rw [integral_finsetSum _ (fun i _ => tor_integrable (U i) b (y i)),
    div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  have hm := mul_le_mul_of_nonneg_left hhs (modeGain_pos hl).le
  have ht : 0 ≤ ∑ i, tor (y i)^2 := sum_nonneg fun _ _ => sq_nonneg _
  linarith [mul_le_mul_of_nonneg_right (modeGain_le l) ht]
end
end TwoPoint
