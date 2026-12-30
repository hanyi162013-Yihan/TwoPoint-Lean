import TwoPoint.RankRestriction
/-! Pass to actual ranks and match the geometric input to the counting
estimate using a single exceptional set for the prescribed data. -/
noncomputable section
open Real Finset MeasureTheory Filter
namespace TwoPoint.Uniform.Many
variable {n r : ℕ} {B δ η K M γ a b t L W : ℝ}
variable {p l : ℝ} {k : ℕ}

theorem all_estimate (B : ℝ) (hK : 0 < K) (hM : 0 < M) (hδ : 0 < δ)
    (hη : 0 < η) (hp : 0 < p) (hl : 0 < l) (hL : 0 < L) (k : ℕ) :
    Estimate (fun r => 0 < r ∧ r ≤ k) B K M δ η p l L := by
  induction k with
  | zero =>
    refine ⟨1,1,1,zero_lt_one,zero_lt_one,le_rfl,Eventually.of_forall ?_⟩
    intro N s _ w _ I d _ _
    refine ⟨∅,by rw [measureReal_empty,one_mul]; exact (err_pos _ _).le,?_⟩
    intro x _ r hr
    omega
  | succ k ih =>
    obtain ⟨b,c,C,hb,hc,hC,h⟩ := ih
    obtain ⟨u,v,D,hu,hv,hD,hh⟩ :=
      fixed_estimate B hK hM hδ hη hp hl hL (Nat.succ_pos k)
    refine ⟨min b u,min c v,C+D,by positivity,by positivity,by linarith,?_⟩
    filter_upwards [h,hh] with N hN hN'
    intro s hs w hw I d hI hd
    obtain ⟨E,hE,he⟩ := hN s hs w hw I d hI hd
    obtain ⟨F,hF,hf⟩ := hN' s hs w hw I d hI hd
    refine ⟨E ∪ F,by rw [add_mul]; exact (measureReal_union_le _ _).trans (add_le_add hE hF),?_⟩
    intro x hx r hr z hz
    rcases (show r ≤ k ∨ r = k+1 by omega) with ht|ht
    · exact (he x (fun h => hx (Or.inl h)) r ⟨hr.1,ht⟩ z hz).weaken
        (min_le_left _ _) (min_le_left _ _)
    exact (hf x (fun h => hx (Or.inr h)) r ht z hz).weaken (min_le_right _ _) (min_le_right _ _)

def OnSpans (H : Operator n) (w : Vec n) (K : ℝ) (k : ℕ) (I : Finset (Fin n))
    (d : Fin n → ℝ) (p b c : ℝ) :=
  ∀ v ∈ generated H w K k, ‖v‖ = 1 → Protected p b c I d v

theorem typical_spans (B : ℝ) (k : ℕ) (hK : 0 ≤ K) (hp : 0 < p) (hl : 0 < l) (hL : 0 < L) :
    ∃ b c C a : ℝ, 0 < b ∧ 0 < c ∧ 1 ≤ C ∧ 0 < a ∧
    ∀ᶠ N : ℝ in atTop, ∀ s : Sample B, s.N = N → ∀ w : Vec s.n, ‖w‖ = 1 →
      ∀ (I : Finset (Fin s.n)) (d : Fin s.n → ℝ), p*s.N ≤ I.card →
        (∀ i ∈ I, l ≤ d i ∧ d i ≤ L) →
        ∃ E : Set s.Ω, s.μ.real E ≤ C*err a N ∧ ∀ x ∉ E,
          ‖s.op x‖ ≤ 2*threshold B*√s.N ∧ OnSpans (s.normalized x) w K k I d p b c := by
  obtain ⟨D,M,δ,η,A,a,_,hM,hδ,hη,hA,ha,h⟩ := proposition63 B k hK
  have ht : 0 < 2*threshold B := by unfold threshold; positivity
  obtain ⟨b,c,C,hb,hc,hC,h'⟩ := all_estimate B ht hM hδ hη hp hl hL k
  refine ⟨b,c,A+C,min a 10,hb,hc,by linarith,by positivity,?_⟩
  filter_upwards [h,h'] with N hN hN'
  rintro s rfl w hw I d hI hd
  obtain ⟨E,hE,he⟩ := hN s rfl w hw
  obtain ⟨F,hF,hf⟩ := hN' s rfl w hw I d hI hd
  refine ⟨E ∪ F,?_,?_⟩
  · rw [add_mul]
    exact (measureReal_union_le _ _).trans (add_le_add
      (hE.trans (mul_le_mul_of_nonneg_left (err_mono (min_le_left _ _) s.positive.le) (by linarith)))
      (hF.trans (mul_le_mul_of_nonneg_left (err_mono (min_le_right _ _) s.positive.le) (by linarith))))
  intro x hx
  obtain ⟨ho,hg⟩ := he x (fun h => hx (Or.inl h))
  refine ⟨ho,?_⟩
  intro v hv hv'
  obtain ⟨S,hS,hs⟩ := generated_space hv
  have hr : 0 < Module.finrank ℝ S := by
    apply (Module.finrank_pos_iff_of_free _ _).mpr
    let z : S := ⟨v,hs⟩
    exact ⟨z,0,fun hz => (norm_ne_zero_iff.mp (by rw [show ‖z‖ = 1 from hv']; norm_num)) hz⟩
  exact hf x (fun h => hx (Or.inr h)) _ ⟨hr,hS.rank⟩ v ⟨ho,hv',S,rfl,hs,(hg S hS).2⟩
end TwoPoint.Uniform.Many
