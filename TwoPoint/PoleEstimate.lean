import TwoPoint.PoleShells
/-! A single finite measure for all frequencies. Neither its density
nor its Gram comparison depends on the Fourier variable. -/
noncomputable section
open Real MeasureTheory Filter Finset
open scoped RealInnerProductSpace
namespace TwoPoint.Uniform
open Plane
variable {B D c a b h U δ C ε R N x y α : ℝ} {m : Sample B} {W : m.Ω}
  {θ : ℝ × ℝ} {i : Fin m.n}
open Fresnel
variable {K M : ℝ}
namespace Selection
variable (S : Selection m W N x y)

theorem estimate (hc : 0 < c) (h : Ready B b c a δ C)
    (hj : Fresnel.Family m W K 44 b c a) (hN : m.N+1 = N) (hx : |x| ≤ K*N) (hy : |y| ≤ K*N)
    (hn : Ample α N) (ha : 0 < α) (hb : 4*α ≤ b) (hd : 1000000*α ≤ δ)
    (h₁ : away m W N x (err α N)) (h₂ : away m W N y (err α N))
    (hm : gramFactor R*tailCost B C ≤ M)
    (hθ : θ ∈ FourierBox R (err (4*α) N)) (hu : 1 ≤ U)
    (hz : U = 1 ∨ θ ∉ region (S.fast x) (S.fast y) S.pairScale U) :
    Integrable (S.mix θ) (m.law.cols m.n) ∧
    char2 (S.law R) (Q m W N x) (Q m W N y) θ ≤
      S.height R C δ*U⁻¹^8+M*(err (4*α) N)^2 := by
  have ht : 0 ≤ N := by linarith [hn.1]
  have he := err_mono (show α ≤ b by linarith) ht
  have hs := S.space hn h₁ h₂ hθ
  obtain ⟨hi,hv⟩ := S.bound hc h hj hN hx hy (fun i => he.trans (h₁ i))
    (fun i => he.trans (h₂ i)) (pure_box ht hb hθ) hs hu hz
  have hp := gramFactor_pos R
  have hd' := packetError_pos B δ h.2.1 hs.2.1 hs.1 hs.2.2.1 m.N
  have hg := (mul_le_mul_of_nonneg_left (S.rough_load hN hn h₁ h₂) hd'.le).trans
    (remainder_bound hN hn ha hd h.2.1)
  refine ⟨hi,?_⟩
  rw [S.char_eq]
  apply (mul_le_mul_of_nonneg_left hv hp.le).trans
  rw [mul_add,← mul_assoc,height]
  apply add_le_add le_rfl
  exact (mul_le_mul_of_nonneg_left hg hp.le).trans (by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hm (sq_nonneg _))
end Selection

theorem box_zero (R : ℝ) {r : ℝ} (hr : 0 < r) : (0:ℝ × ℝ) ∈ FourierBox R r := by
  have hp : 0 ≤ 1/(price R*r) := by unfold price; positivity
  exact ⟨⟨neg_nonpos.mpr hp,hp⟩,⟨neg_nonpos.mpr hp,hp⟩⟩

theorem fourier_at (hc : 0 < c) (h : Ready B b c a δ C)
    (hj : Fresnel.Family m W K 44 b c a) (hN : m.N+1 = N) (hx : |x| ≤ K*N) (hy : |y| ≤ K*N)
    (hn : Ample α N) (ha : 0 < α) (hb : 4*α ≤ b) (hd : 1000000*α ≤ δ)
    (hM : 1 ≤ M) (hm : gramFactor R*tailCost B C ≤ M) (hs : shellCost R C δ ≤ M) :
    FourierAt m W N R x y (err α N) (err (4*α) N) M := by
  intro h₁ h₂
  obtain ⟨S⟩ := selection_exists m W N x y
  have ht : IsFiniteMeasure (S.law R) := S.finite R
    (S.estimate hc h hj hN hx hy hn ha hb hd h₁ h₂ hm (box_zero R (err_pos _ _))
      le_rfl (Or.inl rfl)).1
  exact ⟨S.law R,ht,S.dominates R,S.shells (err_pos _ _) h.2.1 hM hs
    fun _ hθ _ hu hz => (S.estimate hc h hj hN hx hy hn ha hb hd h₁ h₂ hm hθ hu hz).2⟩
end TwoPoint.Uniform
