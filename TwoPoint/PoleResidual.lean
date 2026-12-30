import TwoPoint.PoleProfile
import TwoPoint.JointFamily
noncomputable section
open Real MeasureTheory Filter Finset
open scoped RealInnerProductSpace
namespace TwoPoint.Uniform
open Plane
variable {B D c a b h U δ C ε R N x y α : ℝ} {m : Sample B} {W : m.Ω}
  {θ : ℝ × ℝ} {i : Fin m.n}
namespace Selection
variable (S : Selection m W N x y)
variable {F : Finset (Fin m.n)} {L K : ℝ}

theorem residual (hc : 0 < c) (hu : 1 ≤ U)
    (hq : Choice S.H F (S.fast x) (S.fast y) θ U S.pairScale L) :
    sumDamping m.law (complementOp m W N x y (pure θ) (S.H ∪ F)) c ≤
      exp (-dampRate B c*L) := by
  rcases hq.2.2.1 with h|⟨h,hh,ht⟩
  · rw [h,mul_zero,Real.exp_zero]
    exact damping_one _ _ hc
  rw [h]
  let r := outside m (S.H ∪ F) (symbol m W N x y (pure θ))
  have he (i) (hi : i ∉ S.H ∪ F) : r i = S.fast x i*θ.1+S.fast y i*θ.2 := by
    simp only [r,outside,ite_eq_right hi,S.restore,S.unit_of (notMem_union.mp hi).1,one_pow,one_mul]
  apply many_damped m.law hc _ r hu
  · intro i
    by_cases hi : i ∈ S.H ∪ F
    · simp [r,outside,hi,sq_nonneg]
    rw [he i hi]
    exact hh _ (notMem_union.mp hi).2
  apply ht.trans
  apply le_trans _ (sum_le_univ_sum_of_nonneg (s := (S.H ∪ F)ᶜ)
    (f := fun i => r i^2) fun _ => sq_nonneg _)
  exact le_of_eq (sum_congr rfl fun i hi => by rw [he i (mem_compl.mp hi)])

theorem big (hq : Choice S.H F (S.fast x) (S.fast y) θ U S.pairScale L) :
    ∀ i ∈ F, S.stretch i^2*U^2 ≤ |symbol m W N x y (pure θ) i| := by
  intro i hi
  rw [S.restore,abs_mul,abs_of_nonneg (sq_nonneg _)]
  exact mul_le_mul_of_nonneg_left (hq.2.1 i hi) (sq_nonneg _)

def mix (θ : ℝ × ℝ) := Fresnel.blend m W S.H S.stretch (S.reduced x) (S.reduced y)
  (symbol m W N x y (pure θ))

theorem bound (hc : 0 < c) (h : Fresnel.Ready B b c a δ C)
    (hj : Fresnel.Family m W K 44 b c a) (hN : m.N+1 = N) (hx : |x| ≤ K*N) (hy : |y| ≤ K*N)
    (h₁ : away m W N x (err b N)) (h₂ : away m W N y (err b N))
    (hb : (pure θ).box (exp (b*N)))
    (hs : Fresnel.Space R D ε S.stretch (symbol m W N x y (pure θ))) (hu : 1 ≤ U)
    (hz : U = 1 ∨ θ ∉ region (S.fast x) (S.fast y) S.pairScale U) :
    Integrable (S.mix θ) (m.law.cols m.n) ∧
    ‖∫ X, S.mix θ X ∂m.law.cols m.n‖ ≤ (Fresnel.leading C δ * S.load / S.P)*U⁻¹^8+
      Fresnel.packetError B C δ R D ε m.N*S.load := by
  obtain ⟨F,L,hq⟩ := choose_frequency _ _ _ _ S.top.1 hu hz
  have hA : (S.H ∪ F).card ≤ 44 :=
    (card_union_le _ _).trans (Nat.add_le_add S.top.1 hq.1)
  have hv := hj N x y hN hx hy h₁ h₂ _ _ hA hb
  rw [← S.stretch_prod]
  exact Fresnel.collected_bound h hs S.top.1 hu (S.big hq) (fun _ => S.unit_of) hv rfl
    (S.residual hc hu hq) S.pair_pos S.stretch_pair hq
end Selection
end TwoPoint.Uniform
