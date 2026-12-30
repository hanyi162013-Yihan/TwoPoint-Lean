import TwoPoint.FixedMove
import TwoPoint.LevelTest
/-! Lemma 8.1. Rank-dependent equation width and the cost of covering
r columns of a coefficient matrix and one scalar per column. -/
noncomputable section
open Real Finset MeasureTheory
namespace TwoPoint.Uniform.Many
variable {B K M t L R : ℝ} {r : ℕ}

def params (r : ℕ) := (r+1)*r
def netCost (r : ℕ) (M t : ℝ) := ((1+2*M)/t)^(params r)
def width (r : ℕ) (K M : ℝ) := factor r*stepWidth K M
def priceEq (r : ℕ) (K M : ℝ) := exp 1*width r K M

theorem width_large (r : ℕ) (hK : 0 < K) (hM : 0 < M) : 2 < width r K M :=
  (stepWidth_large hK hM).trans_le
    (le_mul_of_one_le_left (by linarith [stepWidth_large hK hM]) (factor_one _))

theorem price_pos (r : ℕ) (hK : 0 < K) (hM : 0 < M) : 0 < priceEq r K M :=
  mul_pos (exp_pos _) (by linarith [width_large r hK hM])

theorem parameter_cover (hM : 0 < M) (ht : 0 < t) (ht' : t ≤ 1) :
    ∃ (J : Finset (Vec r)) (S : Finset ℝ),
      (Fintype.card (Fin r → ↥J × ↥S) : ℝ) ≤ netCost r M t ∧
      (∀ x, ‖x‖ ≤ M → ∃ y ∈ J, ‖x-y‖ ≤ t) ∧
      (∀ a, |a| ≤ M → ∃ b ∈ S, |a-b| ≤ t) := by
  obtain ⟨J,hJ,hj⟩ := ball_cover hM ht r
  obtain ⟨S,hS,hs⟩ := scalar_cover hM ht
  refine ⟨J,S,?_,hj,hs⟩
  rw [Fintype.card_fun,Fintype.card_prod,Fintype.card_fin,Fintype.card_coe,Fintype.card_coe,
    Nat.cast_pow,Nat.cast_mul]
  apply (pow_le_pow_left₀ (by positivity) (mul_le_mul hJ hS (by positivity) (by positivity)) _).trans
  rw [← pow_succ,← pow_mul]
  have hh : 1+2*M/t ≤ (1+2*M)/t := by rw [add_div]; linarith [(one_le_div ht).mpr ht']
  apply (pow_le_pow_left₀ (by positivity) hh _).trans
  unfold netCost
  exact le_rfl

variable (s : Sample B)

theorem detect_equation {W : Fin s.n → Vec r} {w : Vec s.n}
    (hw : ‖w‖ = 1) (hK : 0 < K) (ht : 0 < t)
    (hW : IsFrame W) {J : Finset (Vec r)} {S : Finset ℝ}
    (hj : ∀ x, ‖x‖ ≤ M → ∃ y ∈ J, ‖x-y‖ ≤ t) (hs : ∀ x, |x| ≤ M → ∃ y ∈ S, |x-y| ≤ t)
    {ω : s.Ω} (hω : ω ∈ s.nearEquation w K M t W) :
    ∃ f : Fin r → ↥J × ↥S,
      energy (s.frameImage W ω-s.prediction W w f) ≤ (width r K M*t)^2*s.N := by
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
  unfold energy Sample.frameImage Sample.prediction
  simp only [Pi.sub_apply]
  apply (sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) (hf j) 2).trans
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_pow,sq_sqrt s.positive.le]
  have hr' := rank_square r
  have hn := s.positive
  apply (mul_le_mul_of_nonneg_right (show (r:ℝ) ≤ 4*(factor r)^2 by linarith [sq_nonneg (factor r)])
    (by positivity : 0 ≤ s.N * (stepWidth K M/2*t)^2)).trans
  exact le_of_eq (by unfold width; ring)

theorem near_equation_bound {W : Fin s.n → Vec r} {w : Vec s.n}
    (hw : ‖w‖ = 1) (hK : 0 < K) (hM : 0 < M) (ht : 0 < t) (ht' : t ≤ 1)
    (hW : IsFrame W) (D : Finset (Fin s.n)) :
    s.μ.real (s.nearEquation w K M t W) ≤ netCost r M t *
      (exp s.N * rawWeight s.law s.N (width r K M*t) (splitFrame D W)) := by
  obtain ⟨J,S,hc,hj,hs⟩ := parameter_cover (r := r) hM ht ht'
  let F := fun f : Fin r → ↥J × ↥S =>
    {ω | energy (s.frameImage W ω-s.prediction W w f) ≤ (width r K M*t)^2*s.N}
  have hsub : s.nearEquation w K M t W ⊆ ⋃ f, F f := fun _ h =>
    Set.mem_iUnion.mpr (detect_equation s hw hK ht hW hj hs h)
  have hp : 0 < width r K M := by linarith [width_large r hK hM]
  apply (measureReal_mono hsub (measure_ne_top _ _)).trans
  apply (measureReal_iUnion_fintype_le _).trans
  apply (sum_le_sum fun f _ => lemma122 s D W (s.prediction W w f) (mul_pos hp ht)).trans
  rw [sum_const,card_univ,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hc (mul_nonneg (exp_pos _).le
    (rawWeight_range s.law s.positive _ _).1)

variable {w : Vec s.n}

theorem equation_at_center (hw : ‖w‖ = 1) (hK : 0 < K) (hM : 0 < M) (hL : 0 < L)
    (ht : 0 < t) (ht' : t ≤ 1) (hr₀ : 0 < r)
    {W : Fin s.n → Vec r} (hW : IsFrame W) {D : Finset (Fin s.n)}
    (hh : ThinAt s.law D L (width r K M*t) W) :
    s.μ.real (s.nearEquation w K M t W) ≤
      netCost r M t * (priceEq r K M * L * t)^(r*s.n) := by
  have hp : 0 < width r K M := by linarith [width_large r hK hM]
  apply (near_equation_bound s hw hK hM ht ht' hW D).trans
  apply mul_le_mul_of_nonneg_left _ (by unfold netCost; positivity)
  apply (mul_le_mul_of_nonneg_left hh (exp_pos _).le).trans
  unfold priceEq
  rw [show exp 1*width r K M*L*t = exp 1*(L*(width r K M*t)) by ring,mul_pow (exp 1)]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [← exp_nat_mul,exp_le_exp,mul_one]
  exact_mod_cast (show s.n ≤ r*s.n from Nat.le_mul_of_pos_left s.n hr₀)

theorem test_class (hw : ‖w‖ = 1) (hK : 0 < K) (hM : 0 < M) (hL : 0 < L)
    (ht : 0 < t) (ht' : t ≤ 1) (hr₀ : 0 < r)
    {S : Set (Fin s.n → Vec r)} {D : Finset (Fin s.n)}
    (hS : ∀ W ∈ S, IsFrame W ∧ ThinAt s.law D L (width r K M*t) W)
    (hnet : FrameNet S t R) :
    s.μ.real (s.classEvent w K M S) ≤ R *
      (netCost r M t * (priceEq r K M * L * t)^(r*s.n)) := by
  obtain ⟨J,hJ,hn⟩ := hnet
  let A := fun W : S => s.nearEquation w K M t W.val
  have hs : s.classEvent w K M S ⊆ ⋃ W ∈ J, A W := by
    rintro ω ⟨ho,V,hv,h⟩
    obtain ⟨W,hw',hd⟩ := hn ⟨V,hv⟩
    exact Set.mem_iUnion₂.mpr ⟨W,hw',ho,V,h,hd⟩
  apply (measureReal_mono hs (measure_ne_top _ _)).trans
  apply (finite_event_bound J A fun W _ => equation_at_center s hw hK hM hL ht ht' hr₀
    (hS _ W.property).1 (hS _ W.property).2).trans
  have := price_pos r hK hM
  exact mul_le_mul_of_nonneg_right hJ (by unfold netCost; positivity)
end TwoPoint.Uniform.Many
