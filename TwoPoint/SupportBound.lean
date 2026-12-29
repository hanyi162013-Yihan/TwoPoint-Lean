import TwoPoint.ProbeNet

/-! Union bound on one deterministic support. -/
noncomputable section
open MeasureTheory Real Finset Submodule
namespace TwoPoint

theorem finite_event_bound {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (N : Finset ι) (F : ι → Set Ω) {p : ℝ}
    (h : ∀ i ∈ N, μ.real (F i) ≤ p) :
    μ.real (⋃ i ∈ N, F i) ≤ N.card*p := by
  apply (measureReal_biUnion_finset_le _ _).trans
  simpa using sum_le_sum h

variable {B C d ρ K η : ℝ}
namespace Sample
variable (s : Sample B) (w : Vec s.n)

def badSupport (C d ρ K η : ℝ) (S : Finset (Fin s.n)) : Set s.Ω :=
  {ω | Stable s w C d ρ ω ∧ ∃ x y v, Solution (s.normalized ω) w x K ∧
    Solution (s.normalized ω) w y K ∧ v ∈ span ℝ ({x,y} : Set (Vec s.n)) ∧
    ‖v‖ = 1 ∧ ‖cut Sᶜ v‖ ≤ η}

theorem support_bound (hw : ‖w‖ = 1) (hc : 0 < C) (hd : 0 < d)
    (hr : 0 < ρ) (hK : 0 ≤ K) (he : 0 < η) (he' : η ≤ 1/2)
    (hp : probeCost C (parameterRange C d ρ K)*η ≤ (blockRate B)^2/2)
    (N : Finset ℝ) (hN : ∀ a, |a| ≤ parameterRange C d ρ K → ∃ b ∈ N, |a-b| < η)
    (S : Finset (Fin s.n)) (hS : 2*S.card ≤ s.n) :
    s.μ.real (s.badSupport w C d ρ K η S) ≤
      (1+2/η)^S.card * (N.card^4*(3*err (blockRate B/2) s.N)) := by
  obtain ⟨V,hV,hcover⟩ := sparse_net S he he'
  let P := (N ×ˢ N) ×ˢ (N ×ˢ N)
  let F := fun (u : Sparse S) (q : (ℝ × ℝ) × (ℝ × ℝ)) =>
    {ω | ‖probe (s.normalized ω) u.val w q.1.1 q.1.2 q.2.1 q.2.2‖ ≤ (blockRate B)^2/2}
  have hpc : (P.card:ℝ) = (N.card:ℝ)^4 := by
    simp only [P,card_product,Nat.cast_mul]
    ring
  have hI : s.n ≤ 2*Sᶜ.card := by rw [card_compl,Fintype.card_fin]; omega
  have hfu : ∀ u ∈ V, s.μ.real (⋃ q ∈ P, F u q) ≤
      N.card^4*(3*err (blockRate B/2) s.N) := by
    intro u _
    rw [← hpc]
    apply finite_event_bound
    intro q _
    exact s.sparse_test Sᶜ u.val w _ _ _ _ hI u.property.1 u.property.2
  have hi := inverseCost_pos hc hd hr
  have hD : 0 < parameterRange C d ρ K := by unfold parameterRange; positivity
  have hsub : s.badSupport w C d ρ K η S ⊆ ⋃ u ∈ V, ⋃ q ∈ P, F u q := by
    rintro ω ⟨hs,x,y,v,hx,hy,hv,hunit,hsmall⟩
    obtain ⟨a,b,z,e,ha,hb,hz,hae,heq⟩ := solution_probe hw hunit hc hd hr hK hs hx hy hv
    obtain ⟨u,hu,hvu⟩ := hcover v hunit hsmall
    obtain ⟨A,hA,hA'⟩ := hN a ha
    obtain ⟨D,hbD,hbD'⟩ := hN b hb
    obtain ⟨Z,hZ,hZ'⟩ := hN z hz
    obtain ⟨E,hE,hE'⟩ := hN e hae
    have hm : ((A,D),(Z,E)) ∈ P := by simp [P,hA,hbD,hZ,hE]
    exact Set.mem_iUnion₂.mpr ⟨u,hu,Set.mem_iUnion₂.mpr ⟨_,hm,
      (probe_near u.property.1 hw hc hD hs.1 he ha hb heq hvu hA'.le hbD'.le hZ'.le hE'.le).trans hp⟩⟩
  apply (measureReal_mono hsub (measure_ne_top _ _)).trans
  exact (finite_event_bound V _ hfu).trans (mul_le_mul_of_nonneg_right hV
    (by have := err_pos (blockRate B/2) s.N; positivity))
end Sample
end TwoPoint
