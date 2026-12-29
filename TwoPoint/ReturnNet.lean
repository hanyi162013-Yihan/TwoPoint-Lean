import TwoPoint.ReturnTest
import TwoPoint.VariableNet

/-! Uniform exclusion of close lattice returns on an exponential annulus.
Rows are unscaled standard Gaussian vectors. -/
noncomputable section
open Real Finset MeasureTheory ProbabilityTheory Filter
open scoped RealInnerProductSpace
namespace TwoPoint
variable {N A a K τ s δ : ℝ} {d r : ℕ}

theorem return_transfer {G : Fin d → Vec r} (hK : 0 < K) (hτ : 0 < τ)
    (hG : ∀ i, ‖G i‖ ≤ K) {v w : Vec r}
    (hvw : ‖v-w‖ ≤ √τ/(2*K)) (hv : returnLoss v G ≤ τ/4*d) :
    returnLoss w G ≤ τ*d := by
  have hs (i : Fin d) : tor ⟪G i,w⟫^2 ≤ 2*tor ⟪G i,v⟫^2 + τ/2 := by
    have hl := tor_lipschitz.dist_le_mul ⟪G i,v⟫ ⟪G i,w⟫
    rw [NNReal.coe_one,one_mul,Real.dist_eq,Real.dist_eq,← inner_sub_right] at hl
    have hi := hl.trans ((abs_real_inner_le_norm _ _).trans (mul_le_mul (hG i) hvw
      (norm_nonneg _) hK.le))
    rw [show K*(√τ/(2*K)) = √τ/2 by field_simp] at hi
    have he := pow_le_pow_left₀ (abs_nonneg _) hi 2
    rw [sq_abs,div_pow,sq_sqrt hτ.le] at he
    nlinarith [sq_nonneg (2*tor ⟪G i,v⟫ - tor ⟪G i,w⟫)]
  have h := sum_le_sum (s := univ) fun i _ => hs i
  rw [sum_add_distrib,← Finset.mul_sum,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin] at h
  unfold returnLoss torSq at *
  linarith

theorem annulus_net (hr : r ≤ 2) (hs : 0 < s) (hN : 0 ≤ N) (hn : 2/s ≤ N) (a : ℝ) :
    ∃ T : Finset {v : Vec r // a ≤ ‖v‖ ∧ ‖v‖ ≤ exp N},
      (T.card:ℝ) ≤ exp (4*N) ∧ ∀ v : Vec r, a ≤ ‖v‖ → ‖v‖ ≤ exp N →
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
    have hr' : (r:ℝ) ≤ 2 := by exact_mod_cast hr
    nlinarith
  · intro v h₁ h₂
    obtain ⟨w,hw,h⟩ := ht ⟨v,h₁,h₂⟩
    unfold f at h
    rw [← smul_sub,norm_smul,Real.norm_of_nonneg (by positivity)] at h
    exact ⟨w,hw,le_of_mul_le_mul_left h (by positivity : 0 < (exp N)⁻¹)⟩

def AvoidsReturns (G : Fin d → Vec r) (N a τ : ℝ) :=
  ∀ v : Vec r, a ≤ ‖v‖ → ‖v‖ ≤ exp N → τ*d ≤ returnLoss v G

theorem uniform_return (ha : 0 < a) (hK : 0 < K) (hδ : 0 < δ) (hA : 0 < A) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ᶠ N : ℝ in atTop, ∀ {r d : ℕ}, r ≤ 2 → δ*N ≤ d →
      ∃ E : Set (Fin d → Vec r), MeasurableSet E ∧ (gaussianColumns d r).real E ≤ err A N ∧
        ∀ G ∉ E, (∀ i, ‖G i‖ ≤ K) → AvoidsReturns G N a τ := by
  let C := (4+A)/δ
  obtain ⟨τ,hτ,ht⟩ := fixed_return ha C
  let s := √τ/(2*K)
  refine ⟨τ/4,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 0,eventually_ge_atTop (2/s)] with N hN hn
  intro r d hr hd
  obtain ⟨T,hT,hnet⟩ := annulus_net hr (show 0 < s by unfold s; positivity) hN hn a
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
    rw [← mul_assoc,show C*δ = 4+A by unfold C; field_simp] at hh
    linarith
  · intro G hG hg v h₁ h₂
    obtain ⟨w,hw,h⟩ := hnet v h₁ h₂
    by_contra! hb
    exact hG (Set.mem_iUnion₂.mpr ⟨w,hw,return_transfer hK hτ hg h hb.le⟩)
end TwoPoint
