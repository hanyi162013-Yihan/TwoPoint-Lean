import TwoPoint.SupportBound

/-! Lemma 10.2. The same event works for every solution span of a
given forcing vector, including lines and repeated shifts. -/
noncomputable section
open MeasureTheory Real Finset Submodule
namespace TwoPoint
variable {n : ℕ} {B C d ρ K η δ : ℝ}

def Spread (H : Vec n →ₗ[ℝ] Vec n) (w : Vec n) (K δ η : ℝ) :=
  ∀ x y v, Solution H w x K → Solution H w y K →
    v ∈ span ℝ ({x,y} : Set (Vec n)) → ‖v‖ = 1 →
    ∀ S : Finset (Fin n), (S.card:ℝ) ≤ δ*n → η ≤ ‖cut Sᶜ v‖

theorem cut_mono {S T : Finset (Fin n)} (h : S ⊆ T) (v : Vec n) :
    ‖cut S v‖ ≤ ‖cut T v‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [cut_sq,cut_sq]
  exact sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => sq_nonneg _)

theorem spread_tail (B : ℝ) (hc : 0 < C) (hd : 0 < d) (hr : 0 < ρ) (hK : 0 ≤ K) :
    ∃ δ η : ℝ, 0 < δ ∧ 0 < η ∧ Bound B fun s p z => ∃ w : Vec s.n, ‖w‖ = 1 ∧
      p = s.μ.real {ω | Stable s w C d ρ ω ∧ ¬ Spread (s.normalized ω) w K δ η} ∧ z = 0 := by
  let D := parameterRange C d ρ K
  let r := blockRate B
  have hcost : 0 < probeCost C D := by
    have hi := inverseCost_pos hc hd hr
    unfold probeCost D parameterRange
    positivity
  have hpos : 0 < r := blockRate_pos B
  let η := min (1/2) ((r^2/2)/probeCost C D)
  have he : 0 < η := by unfold η; positivity
  have he' : η ≤ 1/2 := min_le_left _ _
  have hp : probeCost C D*η ≤ r^2/2 := by
    rw [mul_comm]
    exact (le_div_iff₀ hcost).mp (min_le_right _ _)
  obtain ⟨N,hN⟩ := scalar_net D he
  let W := 1+2/η
  have hw' : 0 < W := by unfold W; positivity
  obtain ⟨δ,hδ,hδ',hcst⟩ := choose_cost hw' (show 0 < r/2 by positivity)
  have hn₀ := Nat.cast_nonneg (α := ℝ) N.card
  refine ⟨δ,η,hδ,he,1+(N.card:ℝ)^4*3,by linarith [pow_nonneg hn₀ 4],
    r/2/2,by positivity,?_⟩
  rintro s _ _ ⟨w,hw,rfl,rfl⟩
  let k := ⌊δ*s.N⌋₊
  have hk : (k:ℝ) ≤ δ*s.N := Nat.floor_le (mul_nonneg hδ.le s.positive.le)
  have hk' : 2*k ≤ s.n := by
    exact_mod_cast (show 2*(k:ℝ) ≤ s.N by nlinarith [s.positive])
  let L := powersetCard k (univ : Finset (Fin s.n))
  have hL : L.card = s.n.choose k := by rw [show L = _ from rfl,card_powersetCard,
    card_univ,Fintype.card_fin]
  let A := s.badSupport w C d ρ K η
  have hA : ∀ S ∈ L, s.μ.real (A S) ≤ W^k*(N.card^4*(3*err (r/2) s.N)) := by
    intro S hS
    have heq := (mem_powersetCard.mp hS).2
    have h := s.support_bound w hw hc hd hr hK he he' hp N hN S (by omega)
    rw [heq] at h
    exact h
  have hsub : {ω | Stable s w C d ρ ω ∧ ¬ Spread (s.normalized ω) w K δ η} ⊆
      ⋃ S ∈ L, A S := by
    rintro ω ⟨hs,hn⟩
    unfold Spread at hn
    push Not at hn
    obtain ⟨x,y,v,hx,hy,hv,hu,S,hS,hl⟩ := hn
    have hle : S.card ≤ k := Nat.le_floor hS
    obtain ⟨T,hST,hT⟩ := exists_superset_card_eq hle
      (by rw [Fintype.card_fin]; omega : k ≤ Fintype.card (Fin s.n))
    have hT' : T ∈ L := mem_powersetCard.mpr ⟨subset_univ _,hT⟩
    have hct : Tᶜ ⊆ Sᶜ := fun i hi => mem_compl.mpr
      (fun hm => (mem_compl.mp hi) (hST hm))
    exact Set.mem_iUnion₂.mpr ⟨T,hT',hs,x,y,v,hx,hy,hv,hu,(cut_mono hct v).trans hl.le⟩
  apply (measureReal_mono hsub (measure_ne_top _ _)).trans
  apply (finite_event_bound L A hA).trans
  rw [hL,zero_add]
  have h := mul_le_mul_of_nonneg_left (hcst s.n k hk)
    (show 0 ≤ (N.card:ℝ)^4*3 by positivity)
  unfold Sample.N at *
  linarith [err_pos (r/2/2) s.n]

theorem lemma102 (B K : ℝ) (hK : 0 ≤ K) :
    ∃ δ η a M : ℝ, 0 < δ ∧ 0 < η ∧ 0 < a ∧ 0 < M ∧
    Bound B fun s p z => ∃ w : Vec s.n, ‖w‖ = 1 ∧ p = s.μ.real
      {ω | ¬ (Spread (s.normalized ω) w K δ η ∧ SpansBounded (s.normalized ω) w K a M)} ∧
      z = 0 := by
  obtain ⟨C,d,ρ,hc,hd,hr,U,hu,c,hc',h⟩ := stable_tail B
  obtain ⟨δ,η,hδ,hη,V,hv,b,hb,h'⟩ := spread_tail B hc hd hr hK
  let a := ρ/(C+K)^2
  have ha : 0 < a := by unfold a; positivity
  let M := C+2*(C/a)
  refine ⟨δ,η,a,M,hδ,hη,ha,by unfold M; positivity,U+V,by linarith,min c b,by positivity,?_⟩
  rintro s _ _ ⟨w,hw,rfl,rfl⟩
  let E := {ω | ¬ Stable s w C d ρ ω}
  let F := {ω | Stable s w C d ρ ω ∧ ¬ Spread (s.normalized ω) w K δ η}
  have hs : {ω | ¬ (Spread (s.normalized ω) w K δ η ∧ SpansBounded (s.normalized ω) w K a M)}
      ⊆ E ∪ F := by
    intro ω hω
    by_cases ho : Stable s w C d ρ ω
    · exact Or.inr ⟨ho,fun hs => hω ⟨hs,stable_spans hw hc hr hK ho⟩⟩
    · exact Or.inl ho
  have he := h s (s.μ.real E) 0 ⟨w,hw,rfl,rfl⟩
  have hf := h' s (s.μ.real F) 0 ⟨w,hw,rfl,rfl⟩
  apply (measureReal_mono hs (measure_ne_top _ _)).trans
  apply (measureReal_union_le _ _).trans
  rw [add_mul]
  exact add_le_add (he.trans (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (err_mono (min_le_left _ _) s.positive.le)) (by linarith)))
    (hf.trans (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (err_mono (min_le_right _ _) s.positive.le)) (by linarith)))
end TwoPoint
