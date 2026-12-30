import TwoPoint.ShiftProduct
/-! Deterministic geometry of a span of arbitrary fixed order. -/
noncomputable section
open Real Submodule
namespace TwoPoint.Uniform
variable {n k : ℕ} {H : Operator n} {w v : Vec n} {L : Submodule ℝ (Vec n)}
  {C K D d δ η : ℝ}

def SolutionSpace (H : Operator n) (w : Vec n) (K : ℝ) (k : ℕ)
    (L : Submodule ℝ (Vec n)) :=
  ∃ f : Fin k → Vec n, (∀ i, Summand H w K (f i)) ∧ L = span ℝ (Set.range f)

theorem generated_space (h : v ∈ generated H w K k) :
    ∃ L, SolutionSpace H w K k L ∧ v ∈ L := by
  obtain ⟨f,hf,rfl⟩ := h
  exact ⟨_,⟨f,hf,rfl⟩,sum_mem fun i _ => subset_span (Set.mem_range_self i)⟩

theorem SolutionSpace.rank (h : SolutionSpace H w K k L) : Module.finrank ℝ L ≤ k := by
  classical
  obtain ⟨f,_,rfl⟩ := h
  exact (finrank_span_le_card (Set.range f)).trans
    (by simpa using (Finset.card_image_le (s := Finset.univ) (f := f)))

theorem SolutionSpace.invariant (h : SolutionSpace H w K k L) (hv : v ∈ L) :
    ∃ y ∈ L, ∃ z : ℝ, H v = y+z • w := by
  obtain ⟨f,hf,rfl⟩ := h
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨i,rfl⟩ := hv
    obtain ⟨a,t,_,he⟩ := hf i
    exact ⟨_,smul_mem _ a (subset_span (Set.mem_range_self i)),t,he⟩
  | zero => exact ⟨0,zero_mem _,0,by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨u,hu,t,he⟩ := hx
    obtain ⟨v,hv,s,hg⟩ := hy
    exact ⟨_,add_mem hu hv,t+s,by rw [map_add,he,hg,add_smul]; abel⟩
  | smul a x _ hx =>
    obtain ⟨u,hu,t,he⟩ := hx
    exact ⟨_,smul_mem _ a hu,a*t,by rw [map_smul,he,smul_add,smul_smul]⟩

theorem SolutionSpace.product (h : SolutionSpace H w K k L) :
    ∃ l : List ℝ, l.length = k ∧ (∀ a ∈ l, |a| ≤ K) ∧ ∀ v ∈ L, chain H l v ∈ Kry H w k := by
  obtain ⟨f,hf,rfl⟩ := h
  unfold Summand at hf
  choose a t ha he using hf
  let l := List.ofFn a
  have hl : l.length = k := List.length_ofFn
  refine ⟨l,hl,?_,?_⟩
  · intro b hb
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hb
    exact ha i
  have hs : span ℝ (Set.range f) ≤ (Kry H w k).comap (chain H l) := by
    apply span_le.mpr
    rintro _ ⟨i,rfl⟩
    change chain H l (f i) ∈ Kry H w k
    simpa only [hl] using annihilate H l (List.mem_ofFn.mpr ⟨i,rfl⟩) (he i)
  exact fun _ hv => hs hv

theorem SolutionSpace.distance (h : SolutionSpace H w K k L)
    (hC : 0 < C) (hK : 0 ≤ K) (hH : ∀ x, ‖H x‖ ≤ C*‖x‖)
    (hg : PowerGap H w k d) (hv : v ∈ L) : d/(C+K)^k ≤ ‖w-v‖ := by
  obtain ⟨l,hl,ha,hs⟩ := h.product
  obtain ⟨f,_,he⟩ := chain_coeff H hK l ha
  have hy : low H w f k-chain H l v ∈ Kry H w k :=
    (Kry H w k).sub_mem ⟨_,rfl⟩ (hs v hv)
  rw [div_le_iff₀' (by positivity)]
  have hh := chain_bound H hC hK hH l ha (w-v)
  rw [map_sub,he w,hl,add_sub_assoc] at hh
  exact (hg _ hy).trans hh
end TwoPoint.Uniform
