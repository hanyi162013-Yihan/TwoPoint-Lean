import TwoPoint.GoodFrame
/-! Lemma 7.5. The torus estimate at a fixed arbitrary frame dimension.
The exponential cutoff shrinks with the dimension, the Gaussian integral
constant stays independent of the exceptional-set exponent. -/
noncomputable section
open Real Finset MeasureTheory ProbabilityTheory Filter
open scoped RealInnerProductSpace
namespace TwoPoint.Uniform.Many
variable {N A a K τ s δ B b t m : ℝ} {d r : ℕ} {G : Fin d → Vec r}

theorem annulus_net (r : ℕ) (hs : 0 < s) (hN : 0 ≤ N) (hn : 2/s ≤ N) (a : ℝ) :
    ∃ T : Finset {v : Vec r // a ≤ ‖v‖ ∧ ‖v‖ ≤ exp N},
      (T.card:ℝ) ≤ exp (r*(2*N)) ∧ ∀ v : Vec r, a ≤ ‖v‖ → ‖v‖ ≤ exp N →
        ∃ w ∈ T, ‖v-w.val‖ ≤ s := by
  let f := fun v : {v : Vec r // a ≤ ‖v‖ ∧ ‖v‖ ≤ exp N} => (exp N)⁻¹ • v.val
  have hf (v) : ‖f v‖ ≤ 1 := by
    unfold f
    rw [norm_smul,Real.norm_of_nonneg (by positivity),
      inv_mul_le_iff₀ (exp_pos _),mul_one]
    exact v.property.2
  obtain ⟨T,hT,ht⟩ := subset_net f (show 0 < (exp N)⁻¹*s by positivity) hf
  refine ⟨T,hT.trans ?_,?_⟩
  · have h₁ : 1+2/((exp N)⁻¹*s) ≤ exp (2*N) := by
      rw [two_mul,exp_add,show 2/((exp N)⁻¹*s) = 2/s*exp N by field_simp]
      have he := Real.add_one_le_exp N
      linarith [mul_le_mul_of_nonneg_right (show 2/s+1 ≤ exp N by linarith) (exp_pos N).le]
    apply (pow_le_pow_left₀ (by positivity) h₁ r).trans
    rw [← exp_nat_mul,exp_le_exp]
  · intro v h₁ h₂
    obtain ⟨w,hw,h⟩ := ht ⟨v,h₁,h₂⟩
    unfold f at h
    rw [← smul_sub,norm_smul,Real.norm_of_nonneg (by positivity)] at h
    exact ⟨w,hw,le_of_mul_le_mul_left h (by positivity : 0 < (exp N)⁻¹)⟩

theorem uniform_return (r : ℕ) (ha : 0 < a) (hK : 0 < K) (hδ : 0 < δ) (hA : 0 < A) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ᶠ N : ℝ in atTop, ∀ {d : ℕ}, δ*N ≤ d →
      ∃ E : Set (Fin d → Vec r), MeasurableSet E ∧ (gaussianColumns d r).real E ≤ err A N ∧
        ∀ G ∉ E, (∀ i, ‖G i‖ ≤ K) → AvoidsReturns G N a τ := by
  let C := (2*(r:ℝ)+A)/δ
  obtain ⟨τ,hτ,ht⟩ := fixed_return ha C
  let s := √τ/(2*K)
  refine ⟨τ/4,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 0,eventually_ge_atTop (2/s)] with N hN hn
  intro d hd
  obtain ⟨T,hT,hnet⟩ := annulus_net r (show 0 < s by unfold s; positivity) hN hn a
  let F := fun w : {v : Vec r // a ≤ ‖v‖ ∧ ‖v‖ ≤ exp N} =>
    {G : Fin d → Vec r | returnLoss w.val G ≤ τ*d}
  refine ⟨⋃ w ∈ T, F w,?_,?_,?_⟩
  · exact MeasurableSet.biUnion (finite_toSet T).countable fun w _ =>
      measurableSet_le (returnLoss_continuous _).measurable measurable_const
  · apply (measureReal_biUnion_finset_le T F).trans
    apply (sum_le_sum (s := T) fun w _ => ht (d := d) w.val w.property.1).trans
    rw [sum_const,nsmul_eq_mul]
    apply (mul_le_mul_of_nonneg_right hT (err_pos _ _).le).trans
    rw [err,err,← exp_add,exp_le_exp]
    have hh := mul_le_mul_of_nonneg_left hd (by unfold C; positivity : 0 ≤ C)
    rw [← mul_assoc,show C*δ = 2*(r:ℝ)+A by unfold C; field_simp] at hh
    linarith
  · intro G hG hg v h₁ h₂
    obtain ⟨w,hw,h⟩ := hnet v h₁ h₂
    by_contra! hb
    exact hG (Set.mem_iUnion₂.mpr ⟨w,hw,return_transfer hK hτ hg h hb.le⟩)

theorem regular_torus_majorant (hG : FrameRegular N K m G)
    (hR : AvoidsReturns G N (1/(2*K)) τ) (hK : 0 < K) (hm : 0 < m)
    (hτ : 0 < τ) (hr : (r:ℝ)*b ≤ 1) (hN : 64 ≤ N) (hn : 2*upperScale B*fourierUnit ≤ N/4)
    (hd : δ*N ≤ d) (hb : 0 < b) (hb' : b ≤ 1/2) (hb'' : r*b ≤ jointRate B*τ*δ)
    (ht : err b N ≤ t) {z : ℝ × ℝ} (hz : z ∈ dilationSet B) (g : Vec r) :
    err (jointRate B) (torSq (dilate z (dualRow (scaleFrame N G) t g))) ≤
      exp (-(baseRate B m/t^2)*‖g‖^2) + t^r*exp (‖g‖^2/4) := by
  have hp := (err_pos _ _).trans_le ht
  have hN' : 0 < N := by linarith
  have hc := jointRate_pos B
  have hv : exp (-(r*b)*N) ≤ t^r := by
    apply le_trans _ (pow_le_pow_left₀ (err_pos _ _).le ht r)
    rw [err,← exp_nat_mul,exp_le_exp]
    exact le_of_eq (by ring)
  rw [torSq_freq]
  let v := (freqScale z/(t*√N)) • g
  rcases le_total ‖v‖ (1/(2*K)) with h|h
  · apply le_add_of_le_of_nonneg _ (by positivity)
    rw [err,exp_le_exp,neg_mul,neg_mul,neg_le_neg_iff]
    exact hG.near hK hm hN' hp hz g h
  apply le_add_of_nonneg_of_le (exp_pos _).le
  rcases le_or_gt ‖v‖ (exp N) with hl|hl
  · apply le_trans _ (le_mul_of_one_le_right (by positivity : 0 ≤ t^r)
      (one_le_exp_iff.mpr (by positivity)))
    apply le_trans _ hv
    rw [err,exp_le_exp,neg_mul,neg_mul,neg_le_neg_iff]
    apply le_trans (mul_le_mul_of_nonneg_right hb'' hN'.le)
    rw [mul_assoc,mul_assoc]
    exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hd hτ.le).trans
      (hR v h hl)) hc.le
  · apply (err_le_one hc.le (show 0 ≤ returnLoss v G by unfold returnLoss torSq; exact sum_nonneg fun _ _ => sq_nonneg _)).trans
    apply le_trans _ (mul_le_mul_of_nonneg_right hv (exp_pos _).le)
    rw [← exp_add,one_le_exp_iff]
    linarith [freqScale_tail hN hb' ht hn hz g hl,mul_le_mul_of_nonneg_right hr hN'.le]
end TwoPoint.Uniform.Many
