import TwoPoint.LineSmoothing
noncomputable section
open Real MeasureTheory Filter Finset
open scoped RealInnerProductSpace
namespace TwoPoint.Uniform
open Plane
variable {B D c a b h U δ C ε R N x y α : ℝ} {m : Sample B} {W : m.Ω}
  {θ : ℝ × ℝ} {i : Fin m.n}
variable {d l K t r M : ℝ}
open scoped ENNReal
def soloCost (C δ : ℝ) := 14*gramFactor 0*Fresnel.leading C δ*4^4*2^8*2^7

namespace Selection
variable (S : Selection m W N x x)

theorem solo_load : S.load ≤ 4^4*S.L^20*(2^8*oneStar m N x W^10) := by
  obtain ⟨hk,hk'⟩ := oneStar_bound m N x W
  have hp : 0 ≤ kStar m N x x W := le_trans (by norm_num) (kStar_bounds m N x x W).1
  unfold load weightCost
  rw [mul_pow,← pow_mul]
  apply le_trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (zero_le_one.trans (size_one _ _)) S.size_bound _) (by norm_num))
  rw [mul_pow,← pow_mul,mul_assoc]
  have he := pow_le_pow_left₀ hp hk' 8
  rw [mul_pow] at he
  exact mul_le_mul_of_nonneg_left (mul_le_mul (pow_le_pow_right₀ S.one (by decide))
    (he.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hk (by decide)) (by norm_num)))
    (by positivity) (by positivity)) (by norm_num)

theorem solo_cost (δ : ℝ) (hC : 1 ≤ C) :
    14*S.pairScale*S.height 0 C δ*2^7 ≤ soloCost C δ*oneStar m N x W^10 := by
  have h₂ := leading_pos δ hC
  have h₃ := gramFactor_pos 0
  have h₄ := zero_lt_one.trans_le S.P_one
  have h₅ := zero_lt_one.trans_le S.one
  have h₆ := S.pair_pos
  unfold height
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left S.solo_load h₂.le) h₄.le) h₃.le)
    (by positivity : 0 ≤ 14*S.pairScale)) (by norm_num : (0:ℝ) ≤ 2^7)).trans
  unfold pairScale soloCost
  exact le_of_eq (by field_simp)

theorem solo_shells (hr : 0 < r) (hC : 1 ≤ C) (hM : 1 ≤ M) (hs : soloCost C δ ≤ M)
    {f : ℝ → ℝ}
    (hf : ∀ t ∈ phaseBand r, ∀ U : ℝ, 1 ≤ U → (U = 1 ∨ t ∉ Line.zone S.pairScale U) →
      f t ≤ S.height 0 C δ*U⁻¹^8+M*r^2) :
    Nonempty (DecayShells volume (phaseBand r) f (M*oneStar m N x W^10) (M*r^2)) := by
  have hv := S.pair_pos
  have hl := S.height_pos 0 δ hC
  obtain ⟨J,hJ⟩ := exists_pow_lt_of_lt_one (by positivity : 0 < M*r^2/S.height 0 C δ)
    (by norm_num : ((1/2:ℝ)^8) < 1)
  refine ⟨⟨J,2^7,(1/2)^8,14*S.pairScale,S.height 0 C δ,
    fun j => Line.zone S.pairScale (2^j),by norm_num,by positivity,
    by norm_num,by positivity,hl,(S.solo_cost δ hC).trans (mul_le_mul_of_nonneg_right
      hs (by positivity)),?_,?_,?_,?_⟩⟩
  · rw [mul_comm]
    exact (le_div_iff₀ hl).mp hJ.le
  · intro j hj
    simpa using hf j hj 1 le_rfl (Or.inl rfl)
  · intro j _
    rw [← pow_mul,Nat.mul_comm 7 j,pow_mul]
    exact Line.zone_volume (one_le_pow₀ (by norm_num)) hv
  intro j _ θ hθ hn
  rw [← pow_mul,Nat.mul_comm 8 j,pow_mul,one_div,inv_pow]
  exact hf θ hθ _ (one_le_pow₀ (by norm_num)) (Or.inr hn)
end Selection
end TwoPoint.Uniform
