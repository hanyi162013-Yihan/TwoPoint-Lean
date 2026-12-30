import TwoPoint.UniformInput
/-! The complete Gram region in (2.6). The inequalities are stated on
all quadratic tests, so that off-diagonal entries need not be small. -/
noncomputable section
open Real MeasureTheory Filter Finset
open scoped RealInnerProductSpace
namespace TwoPoint.Uniform
open Plane
variable {B D c a b h U δ C ε R N x y α : ℝ} {m : Sample B} {W : m.Ω}
  {θ : ℝ × ℝ} {i : Fin m.n}
variable {d l K t r M : ℝ}
open scoped ENNReal

def gramRange {n : ℕ} (l d : ℝ) (u v : Vec n) :=
  ∀ r s : ℝ, l*(r^2+s^2) ≤ ‖r • u+s • v‖^2 ∧ ‖r • u+s • v‖^2 ≤ d*(r^2+s^2)

theorem gramRange.bounds {n : ℕ} {u v : Vec n} (h : gramRange l d u v) :
    (l ≤ ‖u‖^2 ∧ ‖u‖^2 ≤ d) ∧ (l ≤ ‖v‖^2 ∧ ‖v‖^2 ≤ d) := by
  exact ⟨by simpa using h 1 0,by simpa using h 0 1⟩

theorem gramRange.det {n : ℕ} {u v : Vec n} (h : gramRange l d u v) (hl : 0 < l) :
    l^2 ≤ 2*(‖u‖^2*‖v‖^2-⟪u,v⟫^2) := by
  have hu := hl.trans_le h.bounds.1.1
  have ht := (h ⟪u,v⟫ (-(‖u‖^2))).1
  rw [norm_add_sq_real,norm_smul,norm_smul,real_inner_smul_left,real_inner_smul_right,
    mul_pow,mul_pow,Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,sq_abs] at ht
  apply le_of_mul_le_mul_left _ hu
  nlinarith only [ht,mul_nonneg hl.le (sq_nonneg ⟪u,v⟫),
    mul_le_mul_of_nonneg_left h.bounds.1.1 (mul_pos hl hu).le,mul_pos (sq_pos_of_pos hl) hu]

theorem weighted_lower {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {f : X → ℝ} (hf : Measurable f) {ν : Measure X} [IsFiniteMeasure ν]
    (he : ν = μ.withDensity (fun x => ENNReal.ofReal (f x)))
    {A T : Set X} (hAT : A ⊆ T) (ha : 0 < a) (h : ∀ x ∈ A, a ≤ f x) :
    μ.real A ≤ a⁻¹*ν.real T := by
  let D := {x | a ≤ f x} ∩ toMeasurable ν T
  have hd : MeasurableSet D := (measurableSet_le measurable_const hf).inter
    (measurableSet_toMeasurable _ _)
  apply (measureReal_mono (s₁ := A) (s₂ := D) (fun x hx =>
    ⟨h x hx,subset_toMeasurable _ _ (hAT hx)⟩) (measure_ne_top μ _)).trans
  rw [← div_eq_inv_mul,le_div_iff₀ ha,mul_comm]
  have hb : ν.real D ≤ ν.real T := by
    simpa only [Measure.real_def,measure_toMeasurable] using
      measureReal_mono (μ := ν) (Set.inter_subset_right (s := {x | a ≤ f x})
        (t := toMeasurable ν T)) (measure_ne_top _ _)
  apply le_trans _ hb
  rw [← ENNReal.toReal_ofReal ha.le,Measure.real_def,← ENNReal.toReal_mul]
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  rw [he,withDensity_apply _ hd]
  apply le_trans _ (lintegral_mono_ae (f := fun _ => ENNReal.ofReal a) ?_)
  · simp
  exact (ae_restrict_mem hd).mono fun _ hx => ENNReal.ofReal_le_ofReal hx.1

open Fresnel
namespace Selection
variable (S : Selection m W N x y)

theorem range_bell {X : Col m.n}
    (hu : ‖inverseAt m W N x (column X)‖^2 ≤ d)
    (hv : ‖inverseAt m W N y (column X)‖^2 ≤ d) :
    exp (-(2*d)) ≤ bell m W S.H S.stretch 0 X := by
  rw [bell,← Real.exp_sum,exp_le_exp,sum_neg_distrib,neg_le_neg_iff]
  simp only [Pi.zero_apply,sub_zero]
  rw [two_mul]
  apply le_trans _ (add_le_add hu hv)
  unfold inverseAt
  rw [multiplier_norm,multiplier_norm,← sum_add_distrib]
  apply le_trans _ (sum_le_univ_sum_of_nonneg (s := S.H) fun _ => by positivity)
  apply sum_le_sum
  intro j hj
  rw [mul_pow,S.scale_exact hj,add_mul]
  exact le_rfl

theorem range_lower {X : Col m.n} (hl : 0 < l)
    (hg : gramRange l d (inverseAt m W N x (column X)) (inverseAt m W N y (column X))) :
    l^8*exp (-(2*d)) ≤ S.major 0 X := by
  have h : 1 ≤ gramFactor 0 := by norm_num [gramFactor]
  apply le_trans _ (le_mul_of_one_le_left (density_nonneg _ _ _ _ _ _ _) h)
  rw [density,S.restore_gram,show l^8 = (l^2)^4 by ring]
  exact mul_le_mul (pow_le_pow_left₀ (sq_nonneg _) (hg.det hl) _)
    (S.range_bell hg.bounds.1.2 hg.bounds.2.2) (exp_pos _).le (by positivity)
end Selection
end TwoPoint.Uniform
