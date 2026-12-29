import TwoPoint.DelocalizationNet
import TwoPoint.BoundedEqual

/-! Lemma 2.1 from the entry assumptions alone. This proof uses only
constant-scale anti-concentration and a rectangular block. It is
independent of the arithmetic regularity conclusion of Theorem 3.1. -/
noncomputable section
open Real Finset MeasureTheory Filter
namespace TwoPoint
variable {B K b δ η : ℝ}

theorem Sample.delocalized_of (s : Sample B) (ω : s.Ω) (hb : 0 < b)
    (h : ‖s.op ω‖ ≤ K*√s.N) (hs : Spread (s.normalized ω) s.probe K δ η)
    (hw : ω ∉ s.weakEvent K (min δ (1/8)) η b) : Delocalized (s.normalized ω) b := by
  intro v hv a ha
  have hupper := normalized_upper s ω h
  have hA : |a| ≤ K := by
    have h' := hupper v
    rwa [ha,norm_smul,Real.norm_eq_abs,hv,mul_one,mul_one] at h'
  have hsol : Solution (s.normalized ω) s.probe v K :=
    ⟨hv,a,0,hA,by simpa using ha⟩
  have hdisp : dispersed v (min δ (1/8)) η := by
    intro S hS
    exact hs v v v hsol hsol (Submodule.subset_span (by simp)) hv S
      (hS.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) s.positive.le))
  let S := univ.filter fun i => b/√s.N ≤ |v i|
  by_contra! hbad
  change 8*S.card < 7*s.n at hbad
  obtain ⟨T,hST,hT⟩ := exists_superset_card_eq (show S.card ≤ 7*s.n/8 by omega)
    (by rw [Fintype.card_fin]; omega : 7*s.n/8 ≤ Fintype.card (Fin s.n))
  have hsmall : ‖cut Tᶜ v‖ ≤ b := by
    have hp := s.positive
    have hsq : ∀ i ∈ Tᶜ, (v i)^2 ≤ (b/√s.N)^2 := by
      intro i hi
      have hlt : |v i| < b/√s.N :=
        lt_of_not_ge fun hy => mem_compl.mp hi (hST (mem_filter.mpr ⟨mem_univ _,hy⟩))
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hlt.le 2
    have hc : (Tᶜ.card:ℝ) ≤ s.N :=
      by exact_mod_cast (card_le_univ Tᶜ).trans_eq (Fintype.card_fin _)
    apply le_of_sq_le_sq _ hb.le
    rw [cut_sq]
    apply (sum_le_sum hsq).trans
    rw [sum_const,nsmul_eq_mul]
    apply (mul_le_mul_of_nonneg_right hc (sq_nonneg _)).trans
    rw [div_pow,sq_sqrt hp.le,mul_div_cancel₀ _ hp.ne']
  exact hw (Set.mem_iUnion₂.mpr ⟨T,mem_powersetCard.mpr ⟨subset_univ _,hT⟩,
    hupper,v,a,hv,hA,ha,hdisp,hsmall⟩)

theorem lemma21 (B : ℝ) : Lemma21 B := by
  let K := 2*threshold B
  have hK : 0 < K := by unfold K threshold; positivity
  obtain ⟨δ,η,a,M,hδ,hη,_,_,U,hU,c,hc,hsp⟩ := lemma102 B K hK.le
  let d := min δ (1/8)
  have hd : 0 < d := by unfold d; positivity
  let D := diffuseMoment B (reserveMass d (η/2))
  obtain ⟨b,hb,hb',hb'',hcost⟩ := deloc_cost hη (show 0 < D from diffuseMoment_pos _ _) hK
  obtain ⟨N,hN⟩ := scalar_net K hb
  let q := min 1 c
  have hq : 0 < q := by unfold q; positivity
  refine ⟨b,hb,bound_large (C := 2+U+N.card)
    (by linarith [Nat.cast_nonneg (α := ℝ) N.card]) hq ?_ ?_⟩
  · rintro s _ _ ⟨rfl,rfl⟩
    exact ⟨measureReal_le_one,le_rfl⟩
  filter_upwards [eventually_ge_atTop (reserveStart B d ((6*K+1)*b))] with n hn
  rintro s rfl _ _ ⟨rfl,rfl⟩
  let E := {ω | K*√s.N < ‖s.op ω‖}
  let F := {ω | ¬ (Spread (s.normalized ω) s.probe K δ η ∧
    SpansBounded (s.normalized ω) s.probe K a M)}
  let G := s.weakEvent K d η b
  have hs : {ω | ¬ Delocalized (s.normalized ω) b} ⊆ E ∪ (F ∪ G) := by
    intro ω hω
    by_contra h
    have ho : ‖s.op ω‖ ≤ K*√s.N := le_of_not_gt fun hh => h (Or.inl hh)
    have hf : Spread (s.normalized ω) s.probe K δ η ∧
        SpansBounded (s.normalized ω) s.probe K a M :=
      not_not.mp fun hh => h (Or.inr (Or.inl hh))
    exact hω (s.delocalized_of ω hb ho hf.1 fun hh => h (Or.inr (Or.inr hh)))
  have he : s.μ.real E ≤ 2*err q s.N := (op_tail s).trans
    (mul_le_mul_of_nonneg_left (err_mono ((min_le_left _ _).trans (by norm_num))
      s.positive.le) (by norm_num))
  have hf : s.μ.real F ≤ U*err q s.N := by
    have h := hsp s _ 0 ⟨s.probe,s.probe_unit,rfl,rfl⟩
    rw [zero_add] at h
    exact h.trans (mul_le_mul_of_nonneg_left (err_mono (min_le_right _ _) s.positive.le)
      (by linarith))
  have hg : s.μ.real G ≤ N.card*err q s.N :=
    (s.weak_event hK hd (min_le_right _ _) hη hb hb' hb'' hn N hN hcost).trans
      (mul_le_mul_of_nonneg_left (err_mono (min_le_left _ _) s.positive.le) (by positivity))
  apply (measureReal_mono hs (measure_ne_top _ _)).trans
  apply (measureReal_union_le E (F ∪ G)).trans
  linarith [measureReal_union_le (μ := s.μ) F G]

theorem full_from_arithmetic (H : Theorem31 B (2*threshold B+2)) :
    FullGap B ∧ Simplicity B := full_from_structure (lemma21 B) H

theorem Paper.full_from_arithmetic (H : Theorem31 B (2*threshold B+2)) :
    Paper.fullGaps B ∧ Simplicity B := Paper.full_from_structure (lemma21 B) H
end TwoPoint
