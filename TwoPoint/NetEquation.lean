import TwoPoint.ParameterCover

/-! The residual test at a fixed frame and its coefficient net. -/
noncomputable section
open Real Finset MeasureTheory
namespace TwoPoint
variable {B M K t : ℝ} {r : ℕ}
namespace Sample
variable (s : Sample B)

def nearEquation (w : Vec s.n) (K M t : ℝ) (W : Fin s.n → Vec r) :=
  {ω | ‖s.op ω‖ ≤ K*√s.N ∧ ∃ V : Fin s.n → Vec r,
    FrameEquation (s.normalized ω) w M V ∧ energy (V-W) ≤ (8*t)^2}

def prediction (W : Fin s.n → Vec r) (w : Vec s.n) {J : Finset (Vec r)} {S : Finset ℝ}
    (f : Fin r → ↥J × ↥S) :=
  fun j => √s.N • (analysisMap W (f j).1.val + (f j).2.val • w)

theorem scale_residual {ω : s.Ω} {v y : Vec s.n} {u : ℝ} (h : ‖s.normalized ω v-y‖ ≤ u) :
    ‖(s.matrix ω).toEuclideanLin v-√s.N • y‖ ≤ √s.N*u := by
  have he : √s.N • (s.normalized ω v-y) = (s.matrix ω).toEuclideanLin v-√s.N • y := by
    rw [smul_sub]
    change √s.N • ((√s.N)⁻¹ • (s.matrix ω).toEuclideanLin v) - _ = _
    rw [smul_inv_smul₀ (sqrt_pos.mpr s.positive).ne']
  rw [← he,norm_smul,Real.norm_of_nonneg (sqrt_nonneg _)]
  exact mul_le_mul_of_nonneg_left h (sqrt_nonneg _)

theorem detect_equation {W : Fin s.n → Vec r} {w : Vec s.n}
    (hw : ‖w‖ = 1) (hK : 0 < K) (ht : 0 < t) (hr : r ≤ 2)
    (hW : IsFrame W) {J : Finset (Vec r)} {S : Finset ℝ}
    (hj : ∀ x, ‖x‖ ≤ M → ∃ y ∈ J, ‖x-y‖ ≤ t) (hs : ∀ x, |x| ≤ M → ∃ y ∈ S, |x-y| ≤ t)
    {ω : s.Ω} (hω : ω ∈ s.nearEquation w K M t W) :
    ∃ f : Fin r → ↥J × ↥S,
      energy (s.frameImage W ω-s.prediction W w f) ≤ (stepWidth K M*t)^2*s.N := by
  obtain ⟨ho,V,hV,h⟩ := hω
  have hchoice (j : Fin r) : ∃ p : ↥J × ↥S,
      ‖(s.matrix ω).toEuclideanLin (frameColumn W j) -
        √s.N • (analysisMap W p.1.val + p.2.val • w)‖ ≤ √s.N*(stepWidth K M/2*t) := by
    obtain ⟨a,b,ha,hb,he⟩ := hV j
    obtain ⟨x,hx,hx'⟩ := hj a ha
    obtain ⟨c,hc,hc'⟩ := hs b hb
    exact ⟨(⟨x,hx⟩,⟨c,hc⟩),s.scale_residual
      (frame_residual hK ht (normalized_upper s ω ho) hw hW h ha hx' hc' j he)⟩
  choose f hf using hchoice
  refine ⟨f,?_⟩
  unfold energy frameImage prediction
  simp only [Pi.sub_apply]
  apply (sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) (hf j) 2).trans
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_pow,sq_sqrt s.positive.le]
  have hr' : (r:ℝ) ≤ 2 := by exact_mod_cast hr
  have hn := s.positive
  apply (mul_le_mul_of_nonneg_right (show (r:ℝ) ≤ 4 by linarith)
    (by positivity : 0 ≤ s.N * (stepWidth K M/2*t)^2)).trans
  exact le_of_eq (by ring)

theorem near_equation_bound {W : Fin s.n → Vec r} {w : Vec s.n}
    (hw : ‖w‖ = 1) (hK : 0 < K) (hM : 0 < M) (ht : 0 < t) (ht' : t ≤ 1) (hr : r ≤ 2)
    (hW : IsFrame W) (D : Finset (Fin s.n)) :
    s.μ.real (s.nearEquation w K M t W) ≤ paramCount M t *
      (exp s.N * rawWeight s.law s.N (stepWidth K M*t) (splitFrame D W)) := by
  obtain ⟨J,S,hc,hj,hs⟩ := parameter_cover hM ht ht' hr
  let F := fun f : Fin r → ↥J × ↥S =>
    {ω | energy (s.frameImage W ω-s.prediction W w f) ≤ (stepWidth K M*t)^2*s.N}
  have hsub : s.nearEquation w K M t W ⊆ ⋃ f, F f := fun _ h =>
    Set.mem_iUnion.mpr (s.detect_equation hw hK ht hr hW hj hs h)
  have hp : 0 < stepWidth K M := by linarith [stepWidth_large hK hM]
  apply (measureReal_mono hsub (measure_ne_top _ _)).trans
  apply (measureReal_iUnion_fintype_le _).trans
  apply (sum_le_sum fun f _ => lemma122 s D W (s.prediction W w f) (mul_pos hp ht)).trans
  rw [sum_const,card_univ,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hc (mul_nonneg (exp_pos _).le
    (rawWeight_range s.law s.positive _ _).1)
end Sample
end TwoPoint
