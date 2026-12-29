import TwoPoint.TorusIntegral
import TwoPoint.DoubleFrame

/-! Lemma 12.3. The multiplier of t in the Gaussian frequency integral
depends on B and m alone, independently of the exceptional-set exponent. -/
noncomputable section
open Real MeasureTheory ProbabilityTheory Finset Filter
namespace TwoPoint
variable {d r : ℕ} {B N K m A τ δ t b : ℝ} {G : Fin d → Vec r}

theorem frame_torus_budget (hG : FrameRegular N K m G)
    (hR : AvoidsReturns G N (1/(2*K)) τ) (hK : 0 < K) (hm : 0 < m)
    (hτ : 0 < τ) (hr₀ : 0 < r) (hr : r ≤ 2) (hN : 64 ≤ N)
    (hn : 2*upperScale B*fourierUnit ≤ N/4) (hd : δ*N ≤ d) (hb : 0 < b)
    (hb' : b ≤ 1/2) (hb'' : 2*b ≤ jointRate B*τ*δ) (ht : err b N ≤ t) :
    TorusBudget B (scaleFrame N G) t ((torusCost B m*t)^r) := by
  intro z hz
  have hp := (err_pos _ _).trans_le ht
  have ha := baseRate_pos B hm
  let μ := stdGaussian (Vec r)
  have hi : Integrable (fun g => exp (-(baseRate B m/t^2)*‖g‖^2)) μ := by
    apply bounded_integrable (by fun_prop)
    exact fun g => ⟨(exp_pos _).le,exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (by exact neg_nonpos.mpr (by positivity)) (sq_nonneg _))⟩
  have hj := (gaussian_norm_integrable r).const_mul (t^r)
  apply (integral_mono_of_nonneg (Eventually.of_forall fun _ => (err_pos _ _).le)
    (hi.add hj) (Eventually.of_forall fun g =>
      regular_torus_majorant hG hR hK hm hτ hr hN hn hd hb hb' hb'' ht hz g)).trans
  simp only [Pi.add_apply]
  rw [integral_add hi hj,integral_const_mul]
  unfold μ
  rw [gaussian_radial,gaussian_norm_moment]
  exact radial_bound ha hp hr₀

theorem lemma123 (B : ℝ) (hK : 0 < K) (hm : 0 < m) (hδ : 0 < δ) (hA : 0 < A) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ N : ℝ in atTop, ∀ {r d : ℕ}, 0 < r → r ≤ 2 → δ*N ≤ d →
      ∃ E : Set (Fin d → Vec r), MeasurableSet E ∧ (gaussianColumns d r).real E ≤ err A N ∧
        ∀ G ∉ E, FrameRegular N K m G → ∀ t : ℝ, err b N ≤ t →
          TorusBudget B (scaleFrame N G) t ((torusCost B m*t)^r) ∧
          TorusBudget B (doubleFrame (scaleFrame N G)) t (((torusCost B m*t)^r)^2) := by
  obtain ⟨τ,hτ,he⟩ := uniform_return (show 0 < 1/(2*K) by positivity) hK hδ hA
  have hc := jointRate_pos B
  let b := min (1/2) (jointRate B*τ*δ/2)
  have hb : 0 < b := by unfold b; positivity
  refine ⟨b,hb,?_⟩
  filter_upwards [he,eventually_ge_atTop 64,
    eventually_ge_atTop (8*upperScale B*fourierUnit)] with N he' hN hn
  intro r d hr₀ hr hd
  obtain ⟨E,hE,hμ,hret⟩ := he' hr hd
  refine ⟨E,hE,hμ,?_⟩
  intro G hx hG t ht
  have H := frame_torus_budget hG (hret G hx hG.1) hK hm hτ hr₀ hr hN
    (show 2*upperScale B*fourierUnit ≤ N/4 by linarith) hd hb (min_le_left _ _)
    (by linarith [show b ≤ jointRate B*τ*δ/2 from min_le_right _ _]) ht
  exact ⟨H,H.double⟩
end TwoPoint
