import TwoPoint.DeletionVolume
/-! §4.2. The maximum product over at most 36 poles absorbs the
largest pair of factors and twenty powers of the remaining scale. -/
noncomputable section
open Finset Real
namespace TwoPoint.Uniform.Plane
variable {ι : Type*} [DecidableEq ι] [Fintype ι] {a : ι → ℝ} {H : Finset ι}

def TopPoles (a : ι → ℝ) (H : Finset ι) :=
  H.card ≤ 36 ∧ (∀ i ∈ H, 1 < a i) ∧
    ∀ I : Finset ι, I.card ≤ 36 → ∏ i ∈ I, a i ≤ ∏ i ∈ H, a i

omit [DecidableEq ι] in
theorem choose_poles (ha : ∀ i, 1 ≤ a i) : ∃ H, TopPoles a H := by
  let S := Finset.univ.filter (fun T : Finset ι => T.card ≤ 36)
  obtain ⟨T,hT,hm⟩ := exists_max_image S (fun T => ∏ i ∈ T, a i)
    ⟨∅,by simp [S]⟩
  refine ⟨T.filter (fun i => 1 < a i),(card_filter_le _ _).trans (mem_filter.mp hT).2,
    fun i hi => (mem_filter.mp hi).2,?_⟩
  intro I hI
  apply (hm I (mem_filter.mpr ⟨mem_univ _,hI⟩)).trans
  rw [prod_filter]
  apply le_of_eq
  refine prod_congr rfl fun i _ => ?_
  split_ifs with h
  · rfl
  exact le_antisymm (le_of_not_gt h) (ha i)

omit [Fintype ι] in
theorem ordered (ha : ∀ i, 1 ≤ a i) (h : TopPoles a H)
    {k : ι} (hk : k ∉ H) (hk' : 1 < a k) :
    H.card = 36 ∧ ∀ i ∈ H, a k ≤ a i := by
  have hp (S : Finset ι) : 0 < ∏ i ∈ S, a i :=
    prod_pos fun i _ => zero_lt_one.trans_le (ha i)
  constructor
  · by_contra hn
    have h₁ := h.1
    have h₂ := h.2.2 (insert k H) (by rw [card_insert_of_notMem hk]; omega)
    rw [prod_insert hk] at h₂
    exact (lt_mul_of_one_lt_left (hp H) hk').not_ge h₂
  intro i hi
  have h₁ := h.1
  have h₂ := h.2.2 (insert k (H.erase i)) (by
    apply (card_insert_le _ _).trans
    rw [card_erase_of_mem hi]
    have := card_pos.mpr ⟨i,hi⟩
    omega)
  rw [prod_insert (fun h' => hk (mem_of_mem_erase h')),← mul_prod_erase H a hi] at h₂
  exact le_of_mul_le_mul_right h₂ (hp _)

omit [Fintype ι] in
theorem product_lower {L : ℝ} (hL : 0 ≤ L) (S : Finset ι) (h : ∀ i ∈ S, L ≤ a i) :
    L^S.card ≤ ∏ i ∈ S, a i := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [card_insert_of_notMem hi,pow_succ',prod_insert hi]
    have h₁ := h i (mem_insert_self _ _)
    exact mul_le_mul h₁ (ih fun j hj => h j (mem_insert_of_mem hj)) (by positivity) (hL.trans h₁)

omit [Fintype ι] in
theorem pair_absorption (ha : ∀ i, 1 ≤ a i) (h : TopPoles a H) {L : ℝ} (hl : 1 ≤ L)
    (hm : L = 1 ∨ H.card = 36 ∧ ∀ i ∈ H, L ≤ a i)
    (i j : ι) (hij : i ≠ j) :
    |a i*a j| ≤ (∏ k ∈ H, a k)/L^20 := by
  have hp : 0 < L := by linarith
  have hi : 0 < a i := zero_lt_one.trans_le (ha _)
  have hj : 0 < a j := zero_lt_one.trans_le (ha _)
  rw [abs_of_pos (by positivity),le_div_iff₀ (by positivity)]
  rcases hm with rfl|⟨hc,hm⟩
  · simpa [hij] using h.2.2 {i,j} (by simp [hij])
  have h₁ : 20 ≤ (H \ {i,j}).card := by
    have h₂ := le_card_sdiff ({i,j} : Finset ι) H
    rw [hc,card_pair hij] at h₂
    omega
  obtain ⟨S,hS,hc'⟩ := exists_subset_card_eq h₁
  have h₃ : L^20 ≤ ∏ k ∈ S, a k := by
    rw [← hc']
    exact product_lower hp.le S fun k hk => hm _ (mem_sdiff.mp (hS hk)).1
  have hd : Disjoint ({i,j} : Finset ι) S :=
    disjoint_left.mpr fun _ hk hs => (mem_sdiff.mp (hS hs)).2 hk
  apply (mul_le_mul_of_nonneg_left h₃ (mul_pos hi hj).le).trans
  have h₄ := h.2.2 ({i,j} ∪ S) (by rw [card_union_of_disjoint hd,card_pair hij,hc']; decide)
  rwa [prod_union hd,prod_pair hij] at h₄

theorem pole_budget (ha : ∀ i, 1 ≤ a i) (h : TopPoles a H) :
    ∃ L : ℝ, 1 ≤ L ∧ (∀ i ∉ H, a i ≤ L) ∧
      ∀ i j, i ≠ j → |a i*a j| ≤ (∏ k ∈ H, a k)/L^20 := by
  by_cases he : ∃ k ∉ H, 1 < a k
  · obtain ⟨k,hk,hk'⟩ := he
    obtain ⟨l,hl,hm⟩ := exists_max_image Hᶜ a ⟨k,mem_compl.mpr hk⟩
    have hp := hk'.trans_le (hm _ (mem_compl.mpr hk))
    exact ⟨a l,hp.le,fun i hi => hm _ (mem_compl.mpr hi),
      pair_absorption ha h hp.le (Or.inr (ordered ha h (mem_compl.mp hl) hp))⟩
  push Not at he
  exact ⟨1,le_rfl,he,pair_absorption ha h le_rfl (Or.inl rfl)⟩
end TwoPoint.Uniform.Plane
