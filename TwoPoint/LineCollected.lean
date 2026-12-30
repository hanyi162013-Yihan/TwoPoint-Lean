import TwoPoint.LineSaving
noncomputable section
open Real MeasureTheory Filter Finset
open scoped RealInnerProductSpace
namespace TwoPoint.Uniform.Line
open Plane Fresnel
variable {B D c a b h U δ C ε R N x y α d l K t r M : ℝ}
  {m : Sample B} {W : m.Ω} {i : Fin m.n}
variable {H F : Finset (Fin m.n)} {s r : Fin m.n → ℝ} {T : Operator m.n} {L : ℝ}

set_option maxHeartbeats 650000 in
theorem collected_bound (h : Ready B b c a δ C)
    (hs : Space R D ε s r) (hH : H.card ≤ 36) (hu : 1 ≤ U)
    (hf : ∀ i ∈ F, s i^2*U^2 ≤ |r i|) (he : ∀ i ∉ H, s i = 1)
    (hj : Joint m W (H ∪ F) T b c a)
    (ht : T = multiplier (m.basis W) (outside m (H ∪ F) r))
    (hd : sumDamping m.law T c ≤ exp (-dampRate B c*L))
    {f : Fin m.n → ℝ} {z : ℝ} {V : ℝ} (hv : 0 < V)
    (hp : ∀ i, |s i| ≤ V)
    (hq : Pick H F f z U V L) :
    let x := fun i => s i*f i
    let y := x
    Integrable (blend m W H s x y r) (m.law.cols m.n) ∧
    ‖∫ X, blend m W H s x y r X ∂m.law.cols m.n‖ ≤
      (Fresnel.leading C δ * weightCost x y / (∏ i ∈ H, s i))*U⁻¹^8+
      packetError B C δ R D ε m.N*weightCost x y := by
  intro x y
  let K := packetMain C δ * exp (-δ*L)*((∏ i ∈ H, s i)⁻¹*U⁻¹^F.card)
  let E := packetError B C δ R D ε m.N
  have hh : ∀ p, (∑ i, p i) = 16 → Integrable (packet m W H s r p) (m.law.cols m.n) ∧
      ‖∫ X, packet m W H s r p X ∂m.law.cols m.n‖ ≤
        K*(∏ i, (gainAt F U i)⁻¹^(p i))+E := by
    intro p h₀
    obtain ⟨hi,hb⟩ := packet_bound h hs hH hq.1.1 hu hf he hj ht hq.1.nonneg hd h₀
    exact ⟨hi,hb.trans_eq (by unfold K E; ring)⟩
  obtain ⟨hi,hb⟩ := collect m W H s x y r (fun i => (gainAt F U i)⁻¹) hh
  have hC := h.2.1
  have hP : 0 < ∏ i ∈ H, s i := prod_pos fun i _ =>
    zero_lt_one.trans_le (hs.2.2.2.2.2 i).1
  have hE := packetError_pos B δ hC hs.2.1 hs.1 hs.2.2.1 m.N
  refine ⟨hi,hb.trans (add_le_add ?_ ?_)⟩
  · have hb' := mul_le_mul_of_nonneg_left (hq.saving h.1 hu hv hp)
      (div_pos (packetMain_pos δ hC) hP).le
    unfold K Fresnel.leading x y
    simp only [div_eq_mul_inv] at hb' ⊢
    linarith only [hb']
  apply mul_le_mul_of_nonneg_left _ hE.le
  unfold weightCost
  apply pow_le_pow_left₀ (gram_nonneg _ _ _)
  exact gram_lt x (fun _ => 1) (fun _ => by norm_num)
end TwoPoint.Uniform.Line
