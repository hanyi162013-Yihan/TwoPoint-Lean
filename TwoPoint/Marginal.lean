import TwoPoint.Thickening
import TwoPoint.NormBound
/-! The second factorial measure alone suffices. Project to one coordinate,
pay for the norm tail before projecting, and handle dimension one separately. -/
noncomputable section
open MeasureTheory Set Metric Finset
namespace TwoPoint.Uniform
variable {B K a c C : ℝ} (s : Sample B)

theorem sum_off_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι × ι → ℝ) :
    (∑ ij : {p : ι × ι // p.1 ≠ p.2}, f ij.val) + ∑ i : ι, f (i,i) = ∑ ij, f ij := by
  let p := fun ij : ι × ι => ij.1 ≠ ij.2
  rw [← sum_subtype (p := p) (univ.filter p) (by simp) f]
  have h := sum_filter_add_sum_filter_not univ p f
  have hd : (∑ ij with ¬p ij, f ij) = ∑ i : ι, f (i,i) := by
    rw [sum_filter,Fintype.sum_prod_type]
    simp [p]
  rwa [hd] at h

theorem marginal (U : Set ℝ) :
    α₂ s (U ×ˢ Set.univ) = (s.N-1)*α₁ s U := by
  let f := fun ij : Fin s.n × Fin s.n => s.μ.real (levels s ij.1 ⁻¹' U)
  have h := sum_off_diagonal f
  rw [Fintype.sum_prod_type] at h
  have he : α₂ s (U ×ˢ Set.univ) = ∑ ij : PairLabel s, f ij.val := by
    unfold α₂ mass
    refine sum_congr rfl fun i _ => congrArg s.μ.real ?_
    ext ω
    simp [orderedPair,levels]
  rw [he,sub_mul,one_mul,eq_sub_iff_add_eq]
  simpa only [f,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_sum,α₁,mass] using h

theorem truncate_second (U : Set ℝ) (K : ℝ) :
    (s.N-1)*α₁ s U ≤ α₂ s (U ×ˢ closedBall 0 (K*s.N)) + s.N^2*s.μ.real (s.outside K) := by
  rw [← marginal]
  apply le_trans (b := ∑ i : PairLabel s,
    (s.μ.real (orderedPair s i ⁻¹' (U ×ˢ closedBall (0:ℝ) (K*s.N))) + s.μ.real (s.outside K)))
  · refine sum_le_sum fun i _ => le_trans ?_ (measureReal_union_le _ _)
    apply measureReal_mono _ (measure_ne_top _ _)
    intro ω h
    by_cases he : K*s.N < |s.eig ω i.val.2|
    · exact Or.inr ⟨_,he⟩
    exact Or.inl ⟨h.1,by simpa [orderedPair,Real.dist_eq] using le_of_not_gt he⟩
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,card_univ]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (pair_card s) measureReal_nonneg)

theorem first_from_second (hK : 0 ≤ K) (hC : 1 ≤ C) (ha : 0 < a) (hc : 0 < c)
    (H : ∀ s : Sample B, VolumeBound (α₂ s) C (err a s.N) (err c s.N))
    {D d : ℝ} (hD : 1 ≤ D) (hd : 0 < d)
    (ht : ∀ s : Sample B, s.μ.real (s.outside K) ≤ D*err d s.N) :
    ∃ L q : ℝ, C ≤ L ∧ 0 < q ∧ q ≤ c ∧
      ∀ s : Sample B, VolumeBound (α₁ s) L (err a s.N) (err q s.N) := by
  let q := min c (d/2)
  have hq : 0 < q := by unfold q; positivity
  have hqc : q ≤ c := min_le_left _ _
  have hqd : q < d := (min_le_right _ _).trans_lt (by linarith)
  obtain ⟨M,hM⟩ := Filter.eventually_atTop.1 (absorb 1 hqd)
  let Z := max 2 M
  have hZ : 2 ≤ Z := le_max_left _ _
  have hCp : 0 < C := by linarith
  have hDp : 0 < D := by linarith
  let L := max (Z/err q Z) (4*C*(K+1)+2*D)
  have hL : 4*C*(K+1)+2*D ≤ L := le_max_right _ _
  have hLC : C ≤ L := by nlinarith
  refine ⟨L,q,hLC,hq,hqc,?_⟩
  intro s U hU V hV hvol
  have hn := s.positive
  have he := err_pos q s.N
  rcases le_total s.N Z with hz|hz
  · have he' : err q Z ≤ err q s.N := Real.exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left hz (by linarith))
    have h₁ : α₁ s U ≤ s.N := by simpa [α₁] using mass_le_card s.μ (levels s) U
    apply (h₁.trans hz).trans
    rw [← div_le_iff₀ (by positivity : 0 < V+err q s.N)]
    exact (div_le_div_of_nonneg_left (by linarith) (err_pos q Z)
      (he'.trans (le_add_of_nonneg_left hV))).trans (le_max_left _ _)
  have h₁ := hM s.N ((le_max_right 2 M).trans hz)
  rw [Real.rpow_one] at h₁
  have h₂ : s.N^2*s.μ.real (s.outside K) ≤ s.N*(D*err q s.N) := by
    apply (mul_le_mul_of_nonneg_left (ht s) (sq_nonneg _)).trans
    rw [show s.N^2*(D*err d s.N) = s.N*(D*(s.N*err d s.N)) by ring]
    gcongr
  have hr := err_pos a s.N
  have h₃ := H s _ (hU.prod measurableSet_closedBall) _ (by positivity)
    (prod_volume hr.le hV hvol (thick_volume 0 (K*s.N) hr.le))
  have h₄ : 2*(K*s.N+err a s.N) ≤ 2*(K+1)*s.N := by
    linarith [err_le_one ha.le hn.le]
  have h₅ := (truncate_second s U K).trans (add_le_add h₃ h₂)
  have h₆ := h₅.trans (add_le_add (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left h₄ hV) (err_mono hqc hn.le)) hCp.le) le_rfl)
  have h₇ : 0 ≤ α₁ s U := by unfold α₁ mass; exact Finset.sum_nonneg fun _ _ => measureReal_nonneg
  apply le_of_mul_le_mul_left _ (show 0 < s.N/2 by positivity)
  apply (mul_le_mul_of_nonneg_right (show s.N/2 ≤ s.N-1 by linarith) h₇).trans
  apply h₆.trans
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hL (by positivity : 0 ≤ V+err q s.N)) (by positivity : 0 ≤ s.N/2))
  linarith [show 0 ≤ C*err q s.N by positivity,show 0 ≤ D*s.N*V by positivity,show 0 ≤ C*K*s.N*err q s.N by positivity,
    mul_le_mul_of_nonneg_right s.one (show 0 ≤ C*err q s.N by positivity)]
end TwoPoint.Uniform
