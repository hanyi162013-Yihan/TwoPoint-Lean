import TwoPoint.PacketControl
/-! A termwise bound with a common error, uniform over the indices
and their multiplicities. -/
noncomputable section
open Real MeasureTheory Filter Finset
open scoped RealInnerProductSpace
namespace TwoPoint.Uniform.Fresnel
variable {B D c a b h U L ε R : ℝ} {n k : ℕ} {m : Sample B} {W : m.Ω}
  {A S H F : Finset (Fin m.n)} {i : Fin m.n} {T : Operator m.n}
variable {p : Fin m.n → ℕ} {s r u : Fin m.n → ℝ}
variable {δ C : ℝ}
open Plane

def packetError (B C δ R D ε N : ℝ) :=
  C*err δ N*(D^18*factor 1)^44 + R^16*ε*(44*moment B 18)

def packetMain (C δ : ℝ) := C*factor δ^44

set_option maxHeartbeats 650000 in
theorem packet_bound (h : Ready B b c a δ C)
    (hs : Space R D ε s r) (hH : H.card ≤ 36) (hF : F.card ≤ 8) (hu : 1 ≤ U)
    (hf : ∀ i ∈ F, s i^2*U^2 ≤ |r i|) (he : ∀ i ∉ H, s i = 1)
    (hj : Joint m W (H ∪ F) T b c a)
    (ht : T = multiplier (m.basis W) (outside m (H ∪ F) r))
    (hL : 0 ≤ L) (hd : sumDamping m.law T c ≤ exp (-dampRate B c*L))
    (hp : ∑ i, p i = 16) :
    Integrable (packet m W H s r p) (m.law.cols m.n) ∧
    ‖∫ X, packet m W H s r p X ∂m.law.cols m.n‖ ≤
      packetMain C δ * exp (-δ*L) *
        ((∏ i ∈ H, s i)⁻¹*U⁻¹^F.card*∏ i, (gainAt F U i)⁻¹^(p i))+
        packetError B C δ R D ε m.N := by
  obtain ⟨hδ,hC,hc⟩ := h
  let A := H ∪ F
  have hA : A.card ≤ 44 := (card_union_le H F).trans (by omega)
  have hh : H ⊆ A := subset_union_left
  have h₁ := hs.1
  have h₂ := hs.2.1
  have h₃ := hs.2.2.1
  have h₄ (i) := (hs.2.2.2.2.2 i).1
  have h₅ (i) : s i ≤ R := by
    nlinarith [h₄ i,(hs.2.2.2.2.2 i).2.1]
  obtain ⟨hi,hu'⟩ := damp_error m W p hp (A \ H) h₃.le (show 0 ≤ R^16 by positivity)
    (packet_cont m W H s r p) (packet_norm H r hp h₄ h₅)
  refine ⟨hi,hu'.trans ?_⟩
  have hb := hc m W A T p hp hj L hL hd
  have hg := (hb.iterate 0 hδ h₂ (Subset.rfl : A ⊆ A) (hs.bounds hu hf hp)).finish
  rw [ht] at hg
  simp_rw [packet_split m W H A hh s r he]
  unfold packetError
  rw [← add_assoc]
  apply add_le_add (hg.trans (add_le_add ?_ ?_))
  · have hk : (↑(A \ H).card:ℝ) ≤ 44 := by exact_mod_cast ((card_le_card sdiff_subset).trans hA)
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hk (moment_pos _ _).le)
      (by positivity)
  · rw [gain_product p s he,packetMain,mul_right_comm C (exp _)]
    have hf' (i) := gainAt_one F hu i
    apply mul_le_mul_of_nonneg_right _ (mul_nonneg (mul_nonneg
      (inv_nonneg.mpr (prod_nonneg fun i _ => zero_le_one.trans (h₄ i)))
      (by positivity)) (prod_nonneg fun i _ => pow_nonneg
        (inv_nonneg.mpr (zero_le_one.trans (hf' i))) _))
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (factor_one δ) hA) (by linarith)) (exp_pos _).le
  · have ha := err_pos δ m.N
    have hb' := factor_one 1
    apply (mul_le_of_le_one_right (by positivity) (price_le_one p h₄ hu)).trans
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ h₂) hb') hA) (by positivity)
end TwoPoint.Uniform.Fresnel
