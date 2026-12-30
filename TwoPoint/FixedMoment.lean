import TwoPoint.FixedReturn
import TwoPoint.SecondMoment
/-! Gaussian second moment at arbitrary fixed rank, using the
dimension-free rectangular estimate of the earlier development. -/
noncomputable section
open Real Finset MeasureTheory ProbabilityTheory Filter
open scoped RealInnerProductSpace
namespace TwoPoint.Uniform.Many
variable {N A K τ s δ B b t m C α : ℝ} {d r l : ℕ} {G : Fin d → Vec r}

def factor (r : ℕ) := (r:ℝ)+1
theorem factor_one (r : ℕ) : 1 ≤ factor r := by unfold factor; simp
theorem factor_pos (r : ℕ) : 0 < factor r := zero_lt_one.trans_le (factor_one r)
theorem rank_scale {x : ℝ} (hb : 0 < b) (h : b ≤ x / factor r) : r*b ≤ x := by
  have hh := (le_div_iff₀' (factor_pos r)).mp h
  unfold factor at hh
  linarith

theorem frame_torus_budget (hG : FrameRegular N K m G)
    (hR : AvoidsReturns G N (1/(2*K)) τ) (hK : 0 < K) (hm : 0 < m)
    (hτ : 0 < τ) (hr₀ : 0 < r) (hr : (r:ℝ)*b ≤ 1) (hN : 64 ≤ N)
    (hn : 2*upperScale B*fourierUnit ≤ N/4) (hd : δ*N ≤ d) (hb : 0 < b)
    (hb' : b ≤ 1/2) (hb'' : r*b ≤ jointRate B*τ*δ) (ht : err b N ≤ t) :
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

theorem torus_good (B : ℝ) (r : ℕ) (hK : 0 < K) (hm : 0 < m) (hδ : 0 < δ) (hA : 0 < A) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ N : ℝ in atTop, ∀ {d : ℕ}, 0 < r → δ*N ≤ d →
      ∃ E : Set (Fin d → Vec r), MeasurableSet E ∧ (gaussianColumns d r).real E ≤ err A N ∧
        ∀ G ∉ E, FrameRegular N K m G → ∀ t : ℝ, err b N ≤ t →
          TorusBudget B (scaleFrame N G) t ((torusCost B m*t)^r) ∧
          TorusBudget B (doubleFrame (scaleFrame N G)) t (((torusCost B m*t)^r)^2) := by
  obtain ⟨τ,hτ,he⟩ := uniform_return r (show 0 < 1/(2*K) by positivity) hK hδ hA
  have hc := jointRate_pos B
  let b := min (1/2) (min 1 (jointRate B*τ*δ)/factor r)
  have hf := factor_pos r
  have hb : 0 < b := by unfold b; positivity
  refine ⟨b,hb,?_⟩
  filter_upwards [he,eventually_ge_atTop 64,
    eventually_ge_atTop (8*upperScale B*fourierUnit)] with N he' hN hn
  intro d hr₀ hd
  have hr := le_min_iff.mp (rank_scale hb (show b ≤ min 1 (jointRate B*τ*δ)/factor r from min_le_right _ _))
  obtain ⟨E,hE,hμ,hret⟩ := he' hd
  refine ⟨E,hE,hμ,?_⟩
  intro G hx hG t ht
  have H := frame_torus_budget hG (hret G hx hG.1) hK hm hτ hr₀ hr.1 hN
    (show 2*upperScale B*fourierUnit ≤ N/4 by linarith) hd hb (min_le_left _ _)
    hr.2 ht
  exact ⟨H,H.double⟩

theorem frame_cutoffs (hδ : 0 < δ) (_hb : 0 < b) (hb₁ : r*b ≤ δ/2)
    (hb₂ : r*b ≤ jointRate B/8) (hN : N = (d:ℝ)+l) (hN₀ : 0 < N)
    (hd : δ*N ≤ d) (hl : N ≤ 2*l) (hn : 8/jointRate B ≤ N)
    (ht : err b N ≤ t) :
    exp (-(jointRate B/2)*l)/t^r ≤ 1/2 ∧
      err 1 ((l:ℝ)*(2*d)) ≤ t^(2*r*(d+l)) := by
  have hc := jointRate_pos B
  have hp := err_pos b N
  have htp := hp.trans_le ht
  have he (k : ℕ) : exp ((k:ℝ)*(-b*N)) ≤ t^k := by
    rw [exp_nat_mul]
    exact pow_le_pow_left₀ hp.le ht _
  constructor
  · apply (div_le_div_of_nonneg_left (exp_pos _).le (exp_pos _) (he r)).trans
    rw [← exp_sub]
    apply (exp_le_exp.mpr (show -(jointRate B/2)*l - r*(-b*N) ≤ -1 by
      linarith [(div_le_iff₀ hc).mp hn,mul_le_mul_of_nonneg_right hb₂ hN₀.le,
        mul_le_mul_of_nonneg_left hl hc.le])).trans
    rw [exp_neg,← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [add_one_le_exp 1])
  · apply le_trans _ (he _)
    rw [err,exp_le_exp]
    push_cast
    rw [← hN]
    have hd' : 0 ≤ δ*N := (mul_pos hδ hN₀).le
    have hu' : (r:ℝ)*b*N ≤ δ*N/2 := by
      linarith [mul_le_mul_of_nonneg_right hb₁ hN₀.le]
    linarith [mul_le_mul_of_nonneg_right hu' hN₀.le,
      mul_le_mul hl hd hd' (by positivity : 0 ≤ 2*(l:ℝ))]

theorem second_moment (r : ℕ) (H : RectangleControl B C s α)
    (hK : 0 < K) (hm : 0 < m) (hδ : 0 < δ) (hA : 0 < A) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ N : ℝ in atTop, ∀ {d l : ℕ}, N = (d:ℝ)+l →
      δ*N ≤ d → N ≤ 2*l → ((d+d:ℕ):ℝ) ≤ α*l → 0 < r →
      ∃ E : Set (Fin d → Vec r), MeasurableSet E ∧ (gaussianColumns d r).real E ≤ err A N ∧
      ∀ (ν : EntryLaw B) (t : ℝ), err b N ≤ t →
      (∫ Z in goodRegion l N K m E, rawWeight ν N t Z ^ 2 ∂frameLaw d l r) ≤
        (momentFactor B s m*t)^(2*r*(d+l)) := by
  obtain ⟨b₀,hb₀,hgood⟩ := torus_good B r hK hm hδ hA
  have hc := jointRate_pos B
  let b := min b₀ (min (δ/2) (jointRate B/8)/factor r)
  have hf := factor_pos r
  have hb : 0 < b := by unfold b; positivity
  have hb' : r*b ≤ δ/2 ∧ r*b ≤ jointRate B/8 := le_min_iff.mp (rank_scale hb (min_le_right _ _))
  refine ⟨b,hb,?_⟩
  filter_upwards [hgood,eventually_gt_atTop 0,eventually_ge_atTop (8/jointRate B)]
    with N hgood' hN hn
  intro d l he hd hl htall hr₀
  obtain ⟨E,hE,hμ,hreg⟩ := hgood' hr₀ hd
  refine ⟨E,hE,hμ,?_⟩
  intro ν t ht
  have htp := (err_pos _ _).trans_le ht
  have hp := momentFactor_pos B s m
  have ht' := (err_mono (show b ≤ b₀ from min_le_left _ _) hN.le).trans ht
  have hcut := frame_cutoffs hδ hb hb'.1 hb'.2 he hN hd hl hn ht
  apply integrated_moment ν hN hE (by positivity)
  intro G hx hG
  apply (H.fixed_moment ν _ (hreg G hx hG t ht').1 (by unfold torusCost; positivity)
    htall hN htp hl hcut.1 hcut.2).trans
  have hdl : 0 < d+l := by exact_mod_cast (show (0:ℝ) < d+l by linarith)
  have h₃ : (3:ℝ) ≤ 3^(2*r*(d+l)) := by
    simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 3)
      (show 1 ≤ 2*r*(d+l) by exact Nat.succ_le_of_lt (by positivity))
  unfold momentFactor
  rw [mul_assoc 3 (momentCost _ _),mul_pow 3]
  exact mul_le_mul_of_nonneg_right h₃ (by unfold momentCost; positivity)
end TwoPoint.Uniform.Many
