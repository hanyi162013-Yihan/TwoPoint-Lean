import TwoPoint.LineShells
noncomputable section
open Real MeasureTheory Filter Finset
open scoped RealInnerProductSpace
namespace TwoPoint.Uniform
open Plane
variable {B D c a b h U δ C ε R N x y α : ℝ} {m : Sample B} {W : m.Ω}
  {θ : ℝ × ℝ} {i : Fin m.n}
variable {d l K t r M : ℝ}
open scoped ENNReal
open Fresnel
namespace Selection
variable (S : Selection m W N x x)

theorem solo_estimate (hc : 0 < c) (h : Ready B b c a δ C)
    (hj : Fresnel.Family m W K 44 b c a) (hN : m.N+1 = N) (hx : |x| ≤ K*N)
    (hn : Ample α N) (ha : 0 < α) (hb : 4*α ≤ b) (hd : 1000000*α ≤ δ)
    (h₁ : away m W N x (err α N)) (hm : gramFactor 0*tailCost B C ≤ M)
    (ht : t ∈ phaseBand (err (4*α) N)) (hu : 1 ≤ U) (hz : U = 1 ∨ t ∉ Line.zone S.pairScale U) :
    Integrable (S.solo t) (m.law.cols m.n) ∧ char1 S.soloLaw (Q m W N x) t ≤
      S.height 0 C δ*U⁻¹^8+M*(err (4*α) N)^2 := by
  have hθ : (t,(0:ℝ)) ∈ FourierBox 0 (err (4*α) N) := by
    refine ⟨?_,(box_zero 0 (err_pos (4*α) N)).2⟩
    simpa [price] using ht
  have ht' : 0 ≤ N := by linarith [hn.1]
  have he := err_mono (show α ≤ b by linarith) ht'
  have hs := S.space hn h₁ h₁ hθ
  obtain ⟨hi,hv⟩ := S.solo_bound hc h hj hN hx hn (fun i => he.trans (h₁ i)) (pure_box ht' hb hθ) hs hu hz
  have hp := gramFactor_pos 0
  have hd' := packetError_pos B δ h.2.1 hs.2.1 hs.1 hs.2.2.1 m.N
  have hg := (mul_le_mul_of_nonneg_left (S.rough_load hN hn h₁ h₁) hd'.le).trans
    (remainder_bound hN hn ha hd h.2.1)
  refine ⟨hi,?_⟩
  rw [S.solo_char]
  apply (mul_le_mul_of_nonneg_left hv hp.le).trans
  rw [mul_add,← mul_assoc,height]
  apply add_le_add le_rfl
  exact (mul_le_mul_of_nonneg_left hg hp.le).trans (by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hm (sq_nonneg _))
end Selection

def lineRegion (m : Sample B) (W : m.Ω) (N x l d r u : ℝ) :=
  {X : Col m.n | l ≤ ‖inverseAt m W N x (column X)‖^2 ∧
      ‖inverseAt m W N x (column X)‖^2 ≤ d ∧ |Q m W N x X-u| ≤ r}

theorem regular_line (hc : 0 < c) (h : Ready B b c a δ C)
    (hj : Fresnel.Family m W K 44 b c a) (hN : m.N+1 = N) (hx : |x| ≤ K*N)
    (hn : Ample α N) (ha : 0 < α) (hb : 4*α ≤ b) (hd : 1000000*α ≤ δ)
    (hM : 1 ≤ M) (hm : gramFactor 0*tailCost B C ≤ M) (hs : soloCost C δ ≤ M)
    (h₁ : away m W N x (err α N)) (hl : 0 < l)
    (ht : err (4*α) N ≤ t) (u : ℝ) :
    (m.law.cols m.n).real (lineRegion m W N x l d t u) ≤
      pairCost l d M*(oneStar m N x W^10*t+err (8*α) N) := by
  obtain ⟨S⟩ := selection_exists m W N x x
  have hz : (0:ℝ) ∈ phaseBand (err (4*α) N) := by
    simpa [price] using (box_zero 0 (err_pos (4*α) N)).1
  have ht' : IsFiniteMeasure S.soloLaw := S.solo_finite
    (S.solo_estimate hc h hj hN hx hn ha hb hd h₁ hm hz le_rfl (Or.inl rfl)).1
  obtain ⟨D⟩ := S.solo_shells (err_pos _ _) h.2.1 hM hs (f := char1 S.soloLaw (Q m W N x))
    fun _ hθ _ hu hh => (S.solo_estimate hc h hj hN hx hn ha hb hd h₁ hm hθ hu hh).2
  have hp := (err_pos _ _).trans_le ht
  have hv := scalar_smoothing S.soloLaw (Q_measurable _ _ _ _) hp
    (D.narrow (phase_mono (err_pos _ _) ht)) u
  apply (weighted_lower S.solo_cont.measurable (ν := S.soloLaw) rfl
    (A := lineRegion m W N x l d t u) (T := {X | |Q m W N x X-u| ≤ t}) (fun _ hx => hx.2.2)
    (by positivity : 0 < l^8*exp (-(2*d))) fun _ h => S.solo_lower hl h.1 h.2.1).trans
  unfold pairCost compareCost
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left (hv.trans ?_) (by positivity)
  have he : (err (4*α) N)^2 = err (8*α) N := by
    unfold err
    rw [← exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [he]
  linarith only [mul_pos (zero_lt_one.trans_le hM) (err_pos (8*α) N),
    show 0 ≤ M*oneStar m N x W^10*t by positivity]
end TwoPoint.Uniform
