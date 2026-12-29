import TwoPoint.GridFailure

/-! The actual equation yields one of the two finite-dimensional families.
No measurable choice of a span or basis is needed. -/
noncomputable section
open Real MeasureTheory Finset Submodule
namespace TwoPoint.CountingPlan
variable {B δ η K M k A : ℝ} (P : CountingPlan B δ η K M) (s : Sample B)
  {r : ℕ} {w : Vec s.n} {ω : s.Ω}

theorem frame_witness (h : P.Ready s) (ho : ‖s.op ω‖ ≤ K*√s.N)
    (hr : r ≤ 2) (j : Fin r) {V : Fin s.n → Vec r}
    (hV : IsFrame V) (hs : FrameSpread δ η V)
    (hg : P.GridFailure (frameColumn V j)) (he : FrameEquation (s.normalized ω) w M V) :
    ω ∈ P.allLevels s w j := by
  have hr₀ : 0 < r := Nat.zero_lt_of_lt j.isLt
  obtain ⟨D,hD,hd⟩ := P.select_block h hr₀ hr hV hs
  rcases level_dichotomy (ν := s.law) s.pos hr₀ P.hL P.hb₂
      (stepWidth_large P.hK P.hM) hV hd with hsmall|⟨i,hi,ht,hlarge⟩
  · obtain ⟨I,hI,q,hq,hg⟩ := hg
    exact Set.mem_iUnion.mpr ⟨(D,I,q),Or.inr ⟨hI,hq,ho,V,⟨hV,hsmall,hg⟩,he⟩⟩
  · exact Set.mem_iUnion.mpr ⟨(D,∅,⟨i,by omega⟩),Or.inl ⟨hD,ht,ho,V,hlarge,he⟩⟩

theorem dimension_witness (h : P.Ready s) (ho : ‖s.op ω‖ ≤ K*√s.N)
    {L : Submodule ℝ (Vec s.n)} (hd : Module.finrank ℝ L = r)
    (hr₀ : 0 < r) (hr : r ≤ 2)
    (hs : ∀ v ∈ L, ‖v‖ = 1 → ∀ S : Finset (Fin s.n), (S.card:ℝ) ≤ δ*s.N → η ≤ ‖cut Sᶜ v‖)
    (hm : MapControl (s.normalized ω) w L M) (hh : ¬ Regular P.tolerances L) :
    ω ∈ P.allLevels s w (⟨0,hr₀⟩ : Fin r) := by
  obtain ⟨v,hv,hu,hg⟩ := P.failed_span h hs hh
  obtain ⟨e,he⟩ := first_basis hv hu hd hr₀
  apply P.frame_witness s h ho hr _ (basis_isFrame e)
    (basis_spread e P.he hs) _ (frame_equation e hm)
  rwa [he]

theorem witness (h : P.Ready s) (ho : ‖s.op ω‖ ≤ K*√s.N)
    (hs : Spread (s.normalized ω) w k δ η)
    (hb : SpansBounded (s.normalized ω) w k A M)
    (hh : ¬ GoodSpans P.tolerances (s.normalized ω) w k) :
    ω ∈ P.allLevels s w (0 : Fin 1) ∪ P.allLevels s w (0 : Fin 2) := by
  unfold GoodSpans at hh
  push Not at hh
  obtain ⟨x,y,hx,hy,hbad⟩ := hh
  let L := span ℝ ({x,y} : Set (Vec s.n))
  have hs' : ∀ v ∈ L, ‖v‖ = 1 → ∀ S : Finset (Fin s.n),
      (S.card:ℝ) ≤ δ*s.N → η ≤ ‖cut Sᶜ v‖ :=
    fun v => hs x y v hx hy
  have hm : MapControl (s.normalized ω) w L M := (hb x y hx hy).2
  have hd : 0 < Module.finrank ℝ L ∧ Module.finrank ℝ L ≤ 2 :=
    pair_dimension (y := y) hx.1
  rcases (show Module.finrank ℝ L = 1 ∨ Module.finrank ℝ L = 2 by omega) with h₁|h₂
  · exact Or.inl (P.dimension_witness s h ho h₁ (by decide) (by decide) hs' hm hbad)
  · exact Or.inr (P.dimension_witness s h ho h₂ (by decide) (by decide) hs' hm hbad)

theorem count_spans (h : P.Ready s) (hw : ‖w‖ = 1) (k A : ℝ) :
    s.μ.real {ω | ‖s.op ω‖ ≤ K*√s.N ∧ Spread (s.normalized ω) w k δ η ∧
      SpansBounded (s.normalized ω) w k A M ∧ ¬ GoodSpans P.tolerances (s.normalized ω) w k}
    ≤ 2*totalCost δ η M*err 10 s.N := by
  have hs := P.allLevels_bound s h hw (r := 1) (by decide) 0
  have ht := P.allLevels_bound s h hw (r := 2) (by decide) 0
  rw [mul_assoc,two_mul]
  apply le_trans _ ((measureReal_union_le _ _).trans (add_le_add hs ht))
  exact measureReal_mono (fun _ hh => P.witness s h hh.1 hh.2.1 hh.2.2.1 hh.2.2.2)
    (measure_ne_top _ _)
end TwoPoint.CountingPlan
