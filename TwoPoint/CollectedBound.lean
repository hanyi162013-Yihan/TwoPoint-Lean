import TwoPoint.PacketSum
/-! Integration of the fourth determinant power under a chosen set
of exceptional coordinates. -/
noncomputable section
open Real MeasureTheory Filter Finset
open scoped RealInnerProductSpace
namespace TwoPoint.Uniform.Fresnel
variable {B D c a b h U L ε R : ℝ} {n k : ℕ} {m : Sample B} {W : m.Ω}
  {A S H F : Finset (Fin m.n)} {i : Fin m.n} {T : Operator m.n}
variable {p : Fin m.n → ℕ} {s r u : Fin m.n → ℝ}
variable {δ C : ℝ}
open Plane

theorem packetError_pos (B δ : ℝ) (hC : 1 ≤ C) (hd : 1 ≤ D) (hR : 1 ≤ R)
    (he : 0 < ε) (N : ℝ) : 0 < packetError B C δ R D ε N := by
  have := err_pos δ N
  have := factor_one 1
  have := moment_pos B 18
  unfold packetError
  positivity

theorem packetMain_pos (δ : ℝ) (hC : 1 ≤ C) : 0 < packetMain C δ := by
  have := factor_one δ
  unfold packetMain
  positivity

def leading (C δ : ℝ) := packetMain C δ * laplace δ

set_option maxHeartbeats 650000 in
theorem collected_bound (h : Ready B b c a δ C)
    (hs : Space R D ε s r) (hH : H.card ≤ 36) (hu : 1 ≤ U)
    (hf : ∀ i ∈ F, s i^2*U^2 ≤ |r i|) (he : ∀ i ∉ H, s i = 1)
    (hj : Joint m W (H ∪ F) T b c a)
    (ht : T = multiplier (m.basis W) (outside m (H ∪ F) r))
    (hd : sumDamping m.law T c ≤ exp (-dampRate B c*L))
    {f g : Fin m.n → ℝ} {z : ℝ × ℝ} {V : ℝ} (hv : 0 < V)
    (hp : ∀ i j, i ≠ j → |s i*s j| ≤ V)
    (hq : Choice H F f g z U V L) :
    let x := fun i => s i*f i
    let y := fun i => s i*g i
    Integrable (blend m W H s x y r) (m.law.cols m.n) ∧
    ‖∫ X, blend m W H s x y r X ∂m.law.cols m.n‖ ≤
      (leading C δ * weightCost x y / (∏ i ∈ H, s i))*U⁻¹^8+
      packetError B C δ R D ε m.N*weightCost x y := by
  intro x y
  let K := packetMain C δ * exp (-δ*L)*((∏ i ∈ H, s i)⁻¹*U⁻¹^F.card)
  let E := packetError B C δ R D ε m.N
  have hh : ∀ p, (∑ i, p i) = 16 → Integrable (packet m W H s r p) (m.law.cols m.n) ∧
      ‖∫ X, packet m W H s r p X ∂m.law.cols m.n‖ ≤
        K*(∏ i, (gainAt F U i)⁻¹^(p i))+E := by
    intro p h₀
    obtain ⟨hi,hb⟩ := packet_bound h hs hH hq.1 hu hf he hj ht hq.nonneg hd h₀
    exact ⟨hi,hb.trans_eq (by unfold K E; ring)⟩
  obtain ⟨hi,hb⟩ := collect m W H s x y r (fun i => (gainAt F U i)⁻¹) hh
  have hC := h.2.1
  have hP : 0 < ∏ i ∈ H, s i := prod_pos fun i _ =>
    zero_lt_one.trans_le (hs.2.2.2.2.2 i).1
  have hE := packetError_pos B δ hC hs.2.1 hs.1 hs.2.2.1 m.N
  refine ⟨hi,hb.trans (add_le_add ?_ ?_)⟩
  · have hb' := mul_le_mul_of_nonneg_left (hq.bound h.1 hu hv hp)
      (div_pos (packetMain_pos δ hC) hP).le
    unfold K leading x y
    simp only [div_eq_mul_inv] at hb' ⊢
    linarith only [hb']
  apply mul_le_mul_of_nonneg_left _ hE.le
  unfold weightCost
  apply pow_le_pow_left₀ (gram_nonneg _ _ _)
  linarith [gram_bound x y (fun _ => 1) (fun _ => by norm_num),sq_nonneg (size x y)]
end TwoPoint.Uniform.Fresnel
