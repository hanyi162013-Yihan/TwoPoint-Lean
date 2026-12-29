import TwoPoint.GaussianPhase
import TwoPoint.Rademacher

/-! A dimension-dependent bound for Gaussian translations. The dual
randomness is a lazy difference of auxiliary signs. -/
noncomputable section
open MeasureTheory ProbabilityTheory Real Finset Filter
open scoped RealInnerProductSpace
namespace TwoPoint
variable {B q a l b : ℝ} {n k : ℕ}

theorem EntryLaw.lazyChar_continuous (ν : EntryLaw B) (q : ℝ) : Continuous (ν.lazyChar q) := by
  have he : ν.ψ = (fun t => charFun ν.μ (2*π*t)) := by
    funext t
    simp [ψ,wave,charFun_apply_real]
  unfold lazyChar
  rw [he]
  have h : Continuous (fun t : ℝ => charFun ν.μ (2*π*t)) :=
    continuous_charFun.comp (by fun_prop : Continuous (fun t : ℝ => 2*π*t))
  exact continuous_const.add (continuous_const.mul (h.norm.pow 2))

theorem EntryLaw.lazyProd_integrable (ν : EntryLaw B) (hq : 0 ≤ q) (hq' : q ≤ 1)
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {u : X → Col n} (hu : Continuous u) :
    Integrable (fun x => ∏ i, ν.lazyChar q (u x i)) μ := by
  apply bounded_integrable
  · exact (continuous_finsetProd _ fun i _ =>
      (ν.lazyChar_continuous q).comp ((continuous_apply i).comp hu)).stronglyMeasurable
  intro x
  exact ⟨prod_nonneg fun _ _ => (ν.lazy_bound hq hq' _).1,prod_le_one₀
    (fun _ _ => (ν.lazy_bound hq hq' _).1) (fun _ _ => (ν.lazy_bound hq hq' _).2)⟩

def signStep (l : ℝ) := min (projectionScale 1) (2*π^2*l^2)
def signRate (a l : ℝ) := signWeight a*smallConst 1*signStep l/8/3/16

theorem signStep_pos (hl : 0 < l) : 0 < signStep l :=
  lt_min (projectionScale_pos _) (by positivity)

theorem signRate_pos (ha : 0 < a) (hl : 0 < l) : 0 < signRate a l := by
  have hq := (signWeight_range ha).1
  have hc := (smallConst_bounds 1).1
  have hd := signStep_pos hl
  unfold signRate
  positivity

theorem translated_rank (ha : 0 < a) (hl : 0 < l) (hb : l ≤ b)
    (w : Fin n → Vec k) (hw : BesselFamily w) (he : (k:ℝ)/16 ≤ energy w) (y : Col n) :
    (∫ g, exp (-a*torSq (shiftRow y w b g)) ∂stdGaussian (Vec k)) ≤
      err (signRate a l) k := by
  let q := signWeight a
  let d := signStep l
  obtain ⟨hq,hq'⟩ := signWeight_range ha
  let := signLaw.lazy_probability hq.le hq'
  have hd : 0 < d := signStep_pos hl
  have hdb : d ≤ 2*π^2*b^2 := (min_le_right _ _).trans
    (mul_le_mul_of_nonneg_left (by nlinarith : l^2 ≤ b^2) (by positivity))
  have hi : Integrable (fun g => ∏ i, signLaw.lazyChar q (shiftRow y w b g i))
      (stdGaussian (Vec k)) :=
    signLaw.lazyProd_integrable hq.le hq' (by unfold shiftRow; fun_prop)
  apply (integral_mono_of_nonneg (Eventually.of_forall fun _ => (exp_pos _).le) hi ?_).trans
  · rw [signLaw.gaussian_phase hq.le hq']
    let μ := productLaw (signLaw.lazyLaw q) (Fin n)
    let f := fun X => exp (-(2*π^2*b^2*‖synthesis w X‖^2))*cos (2*π*rowForm y X)
    have hf : Integrable f μ := by
      refine (integrable_const (1:ℝ)).mono' ?_ (Eventually.of_forall ?_)
      · unfold f rowForm synthesis
        fun_prop
      intro X
      unfold f
      rw [norm_mul,Real.norm_of_nonneg (exp_pos _).le,Real.norm_eq_abs]
      exact (mul_le_of_le_one_right (exp_pos _).le (abs_cos_le_one _)).trans
        (exp_le_one_iff.mpr (by apply neg_nonpos.mpr; positivity))
    have h₁ := signLaw.lazy_damping hq hq' hd (min_le_left _ _)
    apply (integral_mono hf (damping_integrable (synthesis_continuous w) hd.le) ?_).trans
    · apply (h₁.bessel w hw).trans
      apply exp_le_exp.mpr
      unfold signRate
      have hh := mul_le_mul_of_nonneg_left he (show 0 ≤ q * smallConst 1 * d by
        have := (smallConst_bounds 1).1
        unfold q
        positivity)
      unfold q d at hh
      linarith
    intro X
    apply (mul_le_of_le_one_right (exp_pos _).le (cos_le_one _)).trans
    apply exp_le_exp.mpr
    linarith [mul_le_mul_of_nonneg_right hdb (sq_nonneg ‖synthesis w X‖)]
  · filter_upwards with g
    rw [torSq,mul_sum,exp_sum]
    exact prod_le_prod₀ (fun _ _ => (exp_pos _).le) fun _ _ => sign_majorant ha _
end TwoPoint
