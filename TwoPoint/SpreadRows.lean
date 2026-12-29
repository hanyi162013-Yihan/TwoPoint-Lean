import TwoPoint.MinorWitness

/-! Any fixed positive fraction of usable rows suffices for the
like-sign estimate. Lemma 10.2 provides such a fraction for a single
eigenvector, so this part does not require the common-row lemma. -/
noncomputable section
open MeasureTheory Real Finset Filter
namespace TwoPoint
variable {B : ℝ} {n : ℕ}

theorem many_rows {v : Vec n} (hn : 0 < n) {δ η : ℝ} (hη : 0 < η)
    (hs : ∀ S : Finset (Fin n), (S.card:ℝ) ≤ δ*n → η ≤ ‖cut Sᶜ v‖) :
    δ*n ≤ ((univ.filter (fun j => η/2/√(n:ℝ) ≤ |v j|)).card:ℝ) := by
  let S := univ.filter (fun j => η/2/√(n:ℝ) ≤ |v j|)
  by_contra! h
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hh := pow_le_pow_left₀ hη.le (hs S h.le) 2
  rw [cut_sq] at hh
  have hb : ∀ j ∈ Sᶜ, (v j)^2 ≤ (η/2/√(n:ℝ))^2 := by
    intro j hj
    have hu : |v j| < η/2/√(n:ℝ) := by simpa [S] using hj
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hu.le 2
  have hc : (Sᶜ.card:ℝ) ≤ n := by exact_mod_cast (card_le_univ Sᶜ).trans_eq (Fintype.card_fin _)
  have hl := hh.trans (sum_le_sum hb)
  rw [sum_const,nsmul_eq_mul] at hl
  have ht := hl.trans (mul_le_mul_of_nonneg_right hc (sq_nonneg _))
  rw [div_pow,sq_sqrt hn'.le,mul_div_cancel₀ _ hn'.ne'] at ht
  nlinarith

theorem average_rows {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (hn : 0 < n) {A E : Set Ω}
    (R : Fin n → Set Ω) (hm : ∀ j, MeasurableSet (R j))
    {C δ : ℝ} (hd : 0 < δ) (hp : ∀ j, μ.real (R j) ≤ C)
    (h : ∀ ω ∈ A, ω ∉ E → ∃ S : Finset (Fin n),
      δ*n ≤ (S.card:ℝ) ∧ ∀ j ∈ S, ω ∈ R j) :
    μ.real A ≤ μ.real E + C/δ := by
  let f := fun ω => ∑ j, (R j).indicator (1 : Ω → ℝ) ω
  have hb : ∀ j, Integrable ((R j).indicator (1 : Ω → ℝ)) μ :=
    fun j => (integrable_const (1:ℝ)).indicator (hm j)
  have hi : Integrable f μ := integrable_finsetSum univ (fun j _ => hb j)
  have h0 : ∀ j ω, 0 ≤ (R j).indicator (1 : Ω → ℝ) ω :=
    fun j ω => Set.indicator_nonneg (fun _ _ => zero_le_one) _
  have hs : A ⊆ E ∪ {ω | δ*n ≤ f ω} := by
    intro ω hω
    by_cases he : ω ∈ E
    · exact Or.inl he
    obtain ⟨S,hS,hS'⟩ := h ω hω he
    apply Or.inr
    apply hS.trans
    unfold f
    apply le_trans _ (sum_le_univ_sum_of_nonneg (s := S) (fun j => h0 j ω))
    rw [show (∑ j ∈ S, (R j).indicator (1 : Ω → ℝ) ω) = ∑ _j ∈ S, (1:ℝ) from
      sum_congr rfl fun j hj => Set.indicator_of_mem (hS' j hj) _]
    simp
  apply (measureReal_mono hs (measure_ne_top _ _)).trans
  apply (measureReal_union_le _ _).trans
  apply add_le_add le_rfl
  have hu := mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun ω => sum_nonneg fun j _ => h0 j ω) hi (δ*n)
  have hf : (∫ ω, f ω ∂μ) ≤ n*C := by
    unfold f
    rw [integral_finsetSum _ (fun j _ => hb j)]
    simp_rw [integral_indicator_one (hm _)]
    simpa using sum_le_sum (s := univ) (fun j _ => hp j)
  rw [le_div_iff₀ hd]
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < n by exact_mod_cast hn)
  exact (le_of_eq (by ring)).trans (hu.trans hf)
end TwoPoint
