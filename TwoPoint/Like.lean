import TwoPoint.Singular
import TwoPoint.Deletion
import TwoPoint.Errors

/-! §8.1. The probability at each eligible row costs O(ε/n).
Average before summing indices, so the leading power of n cancels. -/
noncomputable section
open Finset MeasureTheory Filter
namespace TwoPoint
variable {B : ℝ}

def Sample.adjacent (s : Sample B) (k : s.Index) (ε : ℝ) : Set s.Ω :=
  {ω | ∃ j : s.Index, k.val+1 = j.val ∧ s.ordered ω k - s.ordered ω j ≤ ε/s.N}

theorem adjacent_cover (s : Sample B) (ε : ℝ) :
    s.closeEig ε ⊆ ⋃ k ∈ (univ : Finset s.Index), s.adjacent k ε := by
  rintro ω ⟨i,j,hij,h⟩
  obtain ⟨e,he⟩ := s.ordered_match ω
  obtain ⟨a,b,hab,_,_,hle⟩ := adjacent_pair (s.ordered_antitone ω)
    (J := Set.univ) inferInstance (t := ε/s.N) (e.injective.ne hij)
    (Set.mem_univ _) (Set.mem_univ _) (by rwa [he,he])
  exact Set.mem_iUnion₂.mpr ⟨a,mem_univ _,b,hab,hle⟩

/-- A minor eigenvalue between two close consecutive eigenvalues can be
used directly in (2.5). N is √n, and e is the unscaled gap threshold. -/
theorem interlaced_linear {η η' η₂ N b e z : ℝ} (h : η₂ ≤ η') (h' : η' ≤ η)
    (hg : η-η₂ ≤ e) (hN : 0 ≤ N) (hb : 0 < b)
    (hl : |z| ≤ N/b*|η-η'|) : |z| ≤ N/b*e := by
  refine hl.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [abs_of_nonneg (sub_nonneg.mpr h')]
  linarith

def EligibleRows (B : ℝ) : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∃ c : ℝ, 0 < c ∧ ∀ s : Sample B, ∀ k : s.Index,
    ∀ ε : ℝ, 0 ≤ ε → ∃ (E : Set s.Ω) (R : Fin s.n → Set s.Ω),
      MeasurableSet (s.adjacent k ε \ E) ∧
      (∀ j, MeasurableSet (s.adjacent k ε ∩ R j)) ∧
      (∀ ω ∈ s.adjacent k ε \ E, 3*s.N ≤
        4*∑ j, (s.adjacent k ε ∩ R j).indicator (1 : s.Ω → ℝ) ω) ∧
      s.μ.real E ≤ C*err c s.N ∧
      ∀ j, s.μ.real (s.adjacent k ε ∩ R j) ≤ C*(ε/s.N+err c s.N)

theorem like_of_rows (H : EligibleRows B) : LikeBound B := by
  obtain ⟨C,hC,c,hc,h⟩ := H
  have hc' : 0 < c/2 := by linarith
  have hC' : 0 < C := by linarith
  refine bound_large (C := 3*C) (by linarith) hc' ?_ ?_
  · rintro s _ ε ⟨hε,rfl⟩
    exact ⟨measureReal_le_one,hε⟩
  filter_upwards [absorb 1 (by linarith : c/2 < c)] with n hn
  rintro s rfl _ ε ⟨hε,rfl⟩
  rw [Real.rpow_one] at hn
  have hs := s.positive
  have he := err_pos c s.N
  have hk : ∀ k, s.μ.real (s.adjacent k ε) ≤ 3*C*(ε/s.N+err c s.N) := by
    intro k
    obtain ⟨E,R,hm,hm',hw,hE,hR⟩ := h s k ε hε
    refine (row_average s.μ s.pos R hm hm' hw).trans ?_
    refine (add_le_add (mul_le_mul_of_nonneg_left
      (sum_le_sum fun j _ => hR j) (by positivity : 0 ≤ 4/(3*s.N))) hE).trans ?_
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    change 4/(3*s.N)*(s.N*(C*(ε/s.N+err c s.N))) + C*err c s.N ≤ _
    rw [← mul_assoc, show 4/(3*s.N)*s.N = 4/3 by field_simp]
    linarith [mul_nonneg hC'.le (div_nonneg hε hs.le),mul_pos hC' he]
  refine (measureReal_mono (adjacent_cover s ε) (measure_ne_top _ _)).trans ?_
  apply (measureReal_biUnion_finset_le _ _).trans
  apply (sum_le_sum fun k _ => hk k).trans
  rw [sum_const,card_univ,nsmul_eq_mul]
  simp only [Sample.Index,Fintype.card_fin]
  change s.N*(3*C*(ε/s.N+err c s.N)) ≤ _
  rw [mul_left_comm,mul_add,mul_div_cancel₀ _ hs.ne']
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hn) (by positivity)

end TwoPoint
