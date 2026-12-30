import TwoPoint.KrylovGap
import TwoPoint.Reserve
/-! Uniform exclusion of compressible solutions of a monic equation
with bounded coefficients, by covering deterministic sparse supports. -/
noncomputable section
open MeasureTheory Real Filter Finset
namespace TwoPoint.Uniform
variable {B C D δ η : ℝ} {k : ℕ}

def thinPoly (m : Sample B) (k : ℕ) (C D η : ℝ) (w : Vec m.n) (S : Finset (Fin m.n)) :=
  {x | (∀ z, ‖m.normalized x z‖ ≤ C*‖z‖) ∧
    ∃ v f g, ‖v‖ = 1 ∧ ‖cut Sᶜ v‖ ≤ η ∧ CoeffBound k D f ∧ CoeffBound k D g ∧
      testPoly (m.normalized x) k v w f g = 0}

theorem thin_bound (m : Sample B) (w : Vec m.n) (S : Finset (Fin m.n))
    {L ε : ℝ} (hl : 0 ≤ L) (hh : 0 < η) (hh' : η ≤ 1/2) (he : η ≤ ε)
    (h : ∀ u, ‖u‖ = 1 → m.μ.real (badPoly m k C D ε w u) ≤ L) :
    m.μ.real (thinPoly m k C D η w S) ≤ (1+2/η)^S.card * L := by
  obtain ⟨V,hV,hcover⟩ := sparse_net S hh hh'
  let F := fun y : Sparse S => badPoly m k C D ε w y.val
  apply le_trans _ (mul_le_mul_of_nonneg_right hV hl)
  apply le_trans _ (finite_event_bound V F (fun y _ => h y.val y.property.1))
  apply measureReal_mono _ (measure_ne_top _ _)
  rintro x ⟨hH,v,f,g,hv,hu,hf,hg,h0⟩
  obtain ⟨y,hy,hvy⟩ := hcover v hv hu
  exact Set.mem_iUnion₂.mpr ⟨y,hy,hH,v,f,g,hvy.trans (by linarith),hf,hg,
    by rw [h0,norm_zero]; linarith⟩

def SpreadTest (k : ℕ) (D δ η : ℝ) : OpProperty := fun H w =>
  ∀ v f g, ‖v‖ = 1 → CoeffBound k D f → CoeffBound k D g →
    testPoly H k v w f g = 0 → dispersed v δ η

theorem monic_spread (B : ℝ) (k : ℕ) (hC : 0 < C) (hD : 0 < D) :
    ∃ δ η : ℝ, 0 < δ ∧ 0 < η ∧ Typical B C (SpreadTest k D δ η) := by
  obtain ⟨ε,A,a,he,hA,ha,h⟩ := bad_poly_tail B k hC hD
  let η := min ε (1/2)
  have hh : 0 < η := by unfold η; positivity
  let R := 1+2/η
  have hr : 0 < R := by unfold R; positivity
  obtain ⟨δ,hd,hd',hc⟩ := choose_cost hr ha
  refine ⟨δ,η,hd,hh,A,a/2,hA,by positivity,?_⟩
  filter_upwards [h] with N hN
  rintro m rfl w hw
  let l := ⌊δ*m.N⌋₊
  have hl : (l:ℝ) ≤ δ*m.N := Nat.floor_le (mul_nonneg hd.le m.positive.le)
  have hl' : l ≤ m.n := by
    exact_mod_cast (show (l:ℝ) ≤ m.N by nlinarith [m.positive])
  let S := powersetCard l (univ : Finset (Fin m.n))
  have hS : S.card = m.n.choose l := by simp [S]
  let F := thinPoly m k C D η w
  have hF : ∀ I ∈ S, m.μ.real (F I) ≤ R^l*(A*err a m.N) := by
    intro I hI
    have hb := thin_bound (k := k) (D := D) (C := C) m w I
      (mul_nonneg hA (err_pos a m.N).le) hh (min_le_right _ _) (min_le_left _ _)
      (fun u hu => hN m rfl w u hw hu)
    rwa [(mem_powersetCard.mp hI).2] at hb
  refine ⟨⋃ I ∈ S, F I,?_,?_⟩
  · apply (finite_event_bound S F hF).trans
    rw [hS]
    exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left (hc m.n l hl) hA)
  intro x hx hH v f g hv hf hg ht T hT
  by_contra! hu
  have ht' : T.card ≤ l := Nat.le_floor hT
  obtain ⟨I,hI,hi⟩ := exists_superset_card_eq ht'
    (by rw [Fintype.card_fin]; exact hl' : l ≤ Fintype.card (Fin m.n))
  have hsub : Iᶜ ⊆ Tᶜ := fun j hj => mem_compl.mpr fun h' => mem_compl.mp hj (hI h')
  exact hx (Set.mem_iUnion₂.mpr ⟨I,mem_powersetCard.mpr ⟨subset_univ _,hi⟩,
    hH,v,f,g,hv,(cut_mono hsub v).trans hu.le,hf,hg,ht⟩)
end TwoPoint.Uniform
