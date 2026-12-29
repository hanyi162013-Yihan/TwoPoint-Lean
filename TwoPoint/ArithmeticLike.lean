import TwoPoint.SpreadRows

/-! The like-sign estimate in §8.1 from Theorem 3.1. The trial-vector
test sums over the minor spectrum once and does not sum over the full
spectrum. All constants are uniform in the entry distribution. -/
noncomputable section
open MeasureTheory Real Filter Finset
namespace TwoPoint
variable {B : ℝ}

theorem one_row_cost {c d n m b ε : ℝ} (hc : 0 < c) (hd : d ≤ c/4)
    (hn : 2 ≤ n) (hm : m = n-1) (hb : 0 < b) (he : 0 ≤ ε)
    (habs : n*err (c/2) n ≤ err (c/4) n) :
    m*(ε/n/√n*(√n/b)+err c m) ≤ ε/b+err d n := by
  have hn' : 0 < n := by linarith
  have he' : err c m ≤ err (c/2) n := exp_le_exp.mpr (by nlinarith)
  have hm' : m ≤ n := by linarith
  rw [mul_add]
  apply add_le_add
  · apply (mul_le_mul_of_nonneg_right hm' (by positivity : 0 ≤ ε/n/√n*(√n/b))).trans
    exact le_of_eq (by field_simp)
  · exact (mul_le_mul hm' he' (err_pos _ _).le hn'.le).trans
      (habs.trans (err_mono hd hn'.le))

theorem like_of_arithmetic (H : Theorem31 B (2*threshold B)) : LikeBound B := by
  obtain ⟨C,c,hC,hc,hcol⟩ := minor_bound H
  let K := 2*threshold B
  have hK : 0 < K := by unfold K threshold; positivity
  obtain ⟨δ,η,a,M,hδ,hη,_,_,U,hU,q,hq,hs⟩ := lemma102 B K hK.le
  let b := η/2
  have hb : 0 < b := by unfold b; positivity
  let d := min (min 4 q) (c/4)
  have hd : 0 < d := by unfold d; positivity
  have hC' : 0 < C := by linarith
  let D := 2+U+C*(1/b+1)/δ
  have hD : 1 ≤ D := by
    unfold D
    linarith [show 0 < C*(1/b+1)/δ by positivity]
  refine bound_large hD hd ?_ ?_
  · rintro s _ ε ⟨hε,rfl⟩
    exact ⟨measureReal_le_one,hε⟩
  filter_upwards [eventually_ge_atTop (2:ℝ),absorb 1 (show c/4 < c/2 by linarith)] with n hn hcost
  rintro s rfl _ ε ⟨hε,rfl⟩
  rw [Real.rpow_one] at hcost
  let E := {ω | K*√s.N < ‖s.op ω‖}
  let F := {ω | ¬ (Spread (s.normalized ω) s.probe K δ η ∧
    SpansBounded (s.normalized ω) s.probe K a M)}
  let r := err d s.N
  have hr : 0 < r := err_pos _ _
  have hn' := s.positive
  have h₁ : s.μ.real E ≤ 2*r := (op_tail s).trans
    (mul_le_mul_of_nonneg_left (err_mono (by unfold d; simp) hn'.le) (by norm_num))
  have h₂ : s.μ.real F ≤ U*r := by
    have hf := hs s _ 0 ⟨s.probe,s.probe_unit,rfl,rfl⟩
    rw [zero_add] at hf
    exact hf.trans (mul_le_mul_of_nonneg_left (err_mono (by unfold d; simp) hn'.le) (by linarith))
  have h₃ : s.μ.real (E ∪ F) ≤ (2+U)*r := by
    rw [add_mul]
    exact (measureReal_union_le _ _).trans (add_le_add h₁ h₂)
  have hk : ∀ k : Fin s.n, 0 < (keep k).card := by
    intro k
    rw [keep_card]
    have : 2 ≤ s.n := by exact_mod_cast hn
    omega
  let e := ε/s.N/√s.N
  let R := fun k => s.rowEvent k (hk k) (K*√s.N) (√s.N/b) e
  have hR : ∀ k, s.μ.real (R k) ≤ C*(ε/b+r) := by
    intro k
    let m := s.blockSample (hk k)
    have hm : m.N = s.N-1 := by
      change ((keep k).card : ℝ) = _
      rw [keep_card,Nat.cast_sub s.pos,Nat.cast_one]
    apply (preimage_prob (s.deletion_law k (hk k)) _ (measure_ne_top _ _)).trans
    apply (hcol m _ _ _ (by positivity) (by unfold e; positivity)).trans
    exact mul_le_mul_of_nonneg_left
      (one_row_cost hc (min_le_right _ _) hn hm hb hε hcost) hC'.le
  apply (average_rows s.μ s.pos (E := E ∪ F) R
    (fun k => s.rowEvent_measurable k (hk k) _ _ _) hδ hR ?_).trans
  · apply (add_le_add h₃ le_rfl).trans
    change _ ≤ D*(ε+r)
    unfold D
    have hU' : 0 ≤ U := by linarith
    field_simp
    linarith [show 0 ≤ C*r by positivity,show 0 ≤ C*ε*b by positivity,
      show 0 ≤ (2+U)*b*δ*ε by positivity]
  · rintro ω ⟨i,j,hij,hgap⟩ hgood
    have ho : ‖s.op ω‖ ≤ K*√s.N := le_of_not_gt (fun h => hgood (Or.inl h))
    have hspread : Spread (s.normalized ω) s.probe K δ η :=
      (not_not.mp (fun h => hgood (Or.inr h)) :
        Spread (s.normalized ω) s.probe K δ η ∧ SpansBounded (s.normalized ω) s.probe K a M).1
    have hi := s.basis_solution ω ho i
    have hmem : s.basis ω i ∈ Submodule.span ℝ ({s.basis ω i,s.basis ω i} : Set (Vec s.n)) :=
      Submodule.subset_span (Set.mem_insert _ _)
    have hmany := many_rows s.pos hη (hspread _ _ _ hi hi hmem hi.1)
    refine ⟨_,hmany,?_⟩
    intro k hmem'
    have hg : |s.ev ω i-s.ev ω j| ≤ e := by
      have hn0 := Real.sqrt_pos.mpr hn'
      unfold e
      rw [le_div_iff₀ hn0,mul_comm]
      unfold Sample.eig at hgap
      rwa [← mul_sub,abs_mul,abs_of_pos hn0] at hgap
    exact s.row_witness k (hk k) ω hij hb ((eigenvalue_le_norm s ω i).trans ho)
      hg (mem_filter.mp hmem').2
end TwoPoint
