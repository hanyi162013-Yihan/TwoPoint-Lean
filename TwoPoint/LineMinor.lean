import TwoPoint.LineCollected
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

theorem single_scale (hn : Ample α N) (hm : m.N+1 = N) (j : Fin m.n) :
    |S.stretch j| ≤ S.pairScale := by
  have hc : 1 < (m.n:ℝ) := show 1 < m.N by linarith [hn.1]
  have hd : 1 < m.n := by exact_mod_cast hc
  have : Nontrivial (Fin m.n) := Fintype.one_lt_card_iff_nontrivial.mp (by simpa)
  obtain ⟨i,hi⟩ := exists_ne j
  apply le_trans _ (S.stretch_pair j i hi.symm)
  rw [abs_mul,abs_of_nonneg (zero_le_one.trans (S.stretch_one i))]
  exact le_mul_of_one_le_right (abs_nonneg _) (S.stretch_one i)

def solo (t : ℝ) := Line.blend m W S.H S.stretch (S.reduced x) (S.reduced x)
  (symbol m W N x x (pure (t,0)))

theorem solo_bound (hc : 0 < c) (h : Ready B b c a δ C)
    (hj : Fresnel.Family m W K 44 b c a) (hN : m.N+1 = N) (hx : |x| ≤ K*N)
    (hn : Ample α N) (h₁ : away m W N x (err b N))
    (hb : (pure (t,0)).box (exp (b*N)))
    (hs : Space R D ε S.stretch (symbol m W N x x (pure (t,0)))) (hu : 1 ≤ U)
    (hz : U = 1 ∨ t ∉ Line.zone S.pairScale U) :
    Integrable (S.solo t) (m.law.cols m.n) ∧
    ‖∫ X, S.solo t X ∂m.law.cols m.n‖ ≤ (Fresnel.leading C δ * S.load / S.P)*U⁻¹^8+
      packetError B C δ R D ε m.N*S.load := by
  obtain ⟨F,L,hq⟩ := Line.choose (S.fast x) t _ S.top.1 hu hz
  have hA : (S.H ∪ F).card ≤ 44 :=
    (card_union_le _ _).trans (Nat.add_le_add S.top.1 hq.1.1)
  have hv := hj N x x hN hx hx h₁ h₁ _ _ hA hb
  rw [← S.stretch_prod]
  exact Line.collected_bound h hs S.top.1 hu (S.big hq.1) (fun _ => S.unit_of) hv rfl
    (S.residual hc hu hq.1) S.pair_pos (S.single_scale hn hN) hq
end Selection
end TwoPoint.Uniform
