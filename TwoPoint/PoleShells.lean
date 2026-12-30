import TwoPoint.PoleRemainder
/-! The pair loss is canceled before summing the shells. The height
loses at most sixteen of the twenty powers of the remaining scale. -/
noncomputable section
open Real MeasureTheory Filter Finset
open scoped RealInnerProductSpace
namespace TwoPoint.Uniform
open Plane
variable {B D c a b h U δ C ε R N x y α : ℝ} {m : Sample B} {W : m.Ω}
  {θ : ℝ × ℝ} {i : Fin m.n}
open Fresnel
variable {r M : ℝ}

def shellCost (R C δ : ℝ) := tree 44*37*gramFactor R*Fresnel.leading C δ*4^4*2^7

theorem leading_pos (δ : ℝ) (hC : 1 ≤ C) : 0 < Fresnel.leading C δ :=
  mul_pos (packetMain_pos δ hC) (zero_lt_one.trans_le (laplace_one _))

namespace Selection
variable (S : Selection m W N x y)

def height (R C δ : ℝ) := gramFactor R * (Fresnel.leading C δ*S.load/S.P)

theorem height_pos (R δ : ℝ) (hC : 1 ≤ C) : 0 < S.height R C δ :=
  mul_pos (gramFactor_pos R)
    (div_pos (mul_pos (leading_pos _ hC) S.load_pos) (zero_lt_one.trans_le S.P_one))

theorem shell_cost (R δ : ℝ) (hC : 1 ≤ C) :
    tree 44*37*S.pairScale*S.height R C δ*2^7 ≤ shellCost R C δ*kStar m N x y W^20 := by
  have h₁ := tree_pos 44
  have h₂ := leading_pos δ hC
  have h₃ := gramFactor_pos R
  have h₄ := zero_lt_one.trans_le S.P_one
  have h₅ := zero_lt_one.trans_le S.one
  have h₆ := S.pair_pos
  unfold height
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left S.load_bound h₂.le) h₄.le) h₃.le)
    (by positivity : 0 ≤ tree 44*37*S.pairScale)) (by norm_num : (0:ℝ) ≤ 2^7)).trans
  unfold pairScale shellCost
  exact le_of_eq (by field_simp)

theorem shells (hr : 0 < r) (hC : 1 ≤ C) (hM : 1 ≤ M) (hs : shellCost R C δ ≤ M)
    {f : ℝ × ℝ → ℝ}
    (hf : ∀ θ ∈ FourierBox R r, ∀ U : ℝ, 1 ≤ U →
      (U = 1 ∨ θ ∉ region (S.fast x) (S.fast y) S.pairScale U) →
      f θ ≤ S.height R C δ*U⁻¹^8+M*r^2) :
    Nonempty (DecayShells volume (FourierBox R r) f (M*kStar m N x y W^20) (M*r^2)) := by
  have hv := S.pair_pos
  have ht := tree_pos 44
  have hl := S.height_pos R δ hC
  obtain ⟨J,hJ⟩ := exists_pow_lt_of_lt_one (by positivity : 0 < M*r^2/S.height R C δ)
    (by norm_num : ((1/2:ℝ)^8) < 1)
  refine ⟨⟨J,2^7,(1/2)^8,tree 44*37*S.pairScale,S.height R C δ,
    fun j => region (S.fast x) (S.fast y) S.pairScale (2^j),by norm_num,by positivity,
    by norm_num,by positivity,hl,(S.shell_cost R δ hC).trans (mul_le_mul_of_nonneg_right
      hs (by positivity)),?_,?_,?_,?_⟩⟩
  · rw [mul_comm]
    exact (le_div_iff₀ hl).mp hJ.le
  · intro θ hθ
    simpa using hf θ hθ 1 le_rfl (Or.inl rfl)
  · intro j _
    rw [← pow_mul,Nat.mul_comm 7 j,pow_mul]
    exact region_volume _ _ (one_le_pow₀ (by norm_num)) hv
  intro j _ θ hθ hn
  rw [← pow_mul,Nat.mul_comm 8 j,pow_mul,one_div,inv_pow]
  exact hf θ hθ _ (one_le_pow₀ (by norm_num)) (Or.inr hn)
end Selection
end TwoPoint.Uniform
