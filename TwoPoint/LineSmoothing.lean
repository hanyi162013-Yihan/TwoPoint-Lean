import TwoPoint.LineLaw
noncomputable section
open Real MeasureTheory Filter Finset
open scoped RealInnerProductSpace
namespace TwoPoint.Uniform
open Plane
variable {B D c a b h U δ C ε R N x y α : ℝ} {m : Sample B} {W : m.Ω}
  {θ : ℝ × ℝ} {i : Fin m.n}
variable {d l K t r M : ℝ}
open scoped ENNReal
variable {X : Type*} [MeasurableSpace X]

theorem scalar_smoothing (μ : Measure X) [IsFiniteMeasure μ]
    {Q : X → ℝ} (hQ : Measurable Q) (ht : 0 < t)
    (S : DecayShells volume (phaseBand t) (char1 μ Q) C ε) (a : ℝ) :
    μ.real {x | |Q x-a| ≤ t} ≤ 64*C*t+8*ε := by
  let D := bandBox t
  let f := fun x (θ : ℝ) => θ*(Q x-a)
  obtain ⟨G,hi,hp,hg,hb⟩ := S.majorant
  have hm : Measurable (Function.uncurry f) := by unfold f Function.uncurry; fun_prop
  have hs : MeasurableSet {x | |Q x-a| ≤ t} :=
    measurableSet_le (hQ.sub measurable_const).abs measurable_const
  have hc : ∀ x ∈ {x | |Q x-a| ≤ t}, ∀ θ ∈ D, |2*π*f x θ| ≤ 1 :=
    fun _ hx _ hθ => (phase_close ht hθ hx).trans (by norm_num)
  have hu : ∀ θ ∈ D, ∀ r ∈ D,
      (∫ x, cos (2*π*(f x θ-f x r)) ∂μ) ≤ G (θ-r)+2*ε := by
    intro θ hθ r hr
    apply le_trans _ (hb (θ-r) (phaseBand_sub ht hθ hr))
    rw [cos_average (by unfold f; fun_prop)]
    apply (Complex.re_le_norm _).trans
    have he (x) : 2*π*(f x θ-f x r) =
        2*π*((θ-r)*Q x)+(-(2*π*((θ-r)*a))) := by unfold f; ring
    simp_rw [he,wave_add]
    rw [integral_mul_const,norm_mul,wave_norm,mul_one]
    exact le_rfl
  apply (smoothing μ volume (bandBox t) measurableSet_Ioc (band_finite _)
    (by rw [band_volume ht]; positivity) f hm hs hc hi hp hu).trans
  rw [band_volume ht]
  apply (mul_le_mul_of_nonneg_left (add_le_add (div_le_div_of_nonneg_right hg
    (by positivity : 0 ≤ 1/(8*t))) le_rfl) (by norm_num : (0:ℝ) ≤ 4)).trans
  exact le_of_eq (by field_simp; ring)

theorem Line.zone_volume {V : ℝ} (hu : 1 ≤ U) (hv : 0 < V) :
    volume (Line.zone V U) ≤ ENNReal.ofReal (14*V*U^7) := by
  rw [Line.zone,Real.volume_Icc]
  apply ENNReal.ofReal_le_ofReal
  apply le_trans _ (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hu (by decide : 4 ≤ 7))
    (show 0 ≤ 14*V by positivity))
  exact le_of_eq (by ring)

def oneStar (m : Sample B) (N x : ℝ) (W : m.Ω) :=
  2+∑ i, truncated (√N*m.ev W i-x)
theorem oneStar_bound (m : Sample B) (N x : ℝ) (W : m.Ω) :
    1 ≤ oneStar m N x W ∧ kStar m N x x W ≤ 2*oneStar m N x W := by
  constructor
  · unfold oneStar truncated
    exact le_trans (by norm_num : (1:ℝ) ≤ 2) (le_add_of_nonneg_right
      (sum_nonneg fun _ _ => by positivity))
  unfold kStar oneStar
  rw [mul_add,mul_sum]
  exact add_le_add (by norm_num) (sum_le_sum fun i _ => by rw [two_mul]; exact min_le_right _ _)
end TwoPoint.Uniform
