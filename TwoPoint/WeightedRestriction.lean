import TwoPoint.AllRanks
import TwoPoint.Proposition32
import TwoPoint.MinorBound
/-! Theorem 2.1 (2.2) and Proposition 3.2 without arithmetic hypotheses. -/
noncomputable section
open MeasureTheory Real Filter Finset
namespace TwoPoint.Uniform
variable {n k q : ℕ} {B K p l L b c : ℝ} {H : Operator n} {w v : Vec n}

theorem scaled_probe (s : Sample B) (w : Vec s.n) :
    ∃ z : Vec s.n, ‖z‖ = 1 ∧ ∃ a : ℝ, w = a • z := by
  by_cases hw : w = 0
  · exact ⟨s.probe,s.probe_unit,0,by rw [hw,zero_smul]⟩
  exact ⟨unitDirection w,unitDirection_norm hw,‖w‖,
    (smul_inv_smul₀ (norm_ne_zero_iff.mpr hw) w).symm⟩

theorem generated_scaled {a : ℝ} :
    generated H (a • w) K k ⊆ generated H w K k := by
  rintro u ⟨f,hf,he⟩
  refine ⟨f,fun i => ?_,he⟩
  obtain ⟨s,t,hs,ht⟩ := hf i
  exact ⟨s,t*a,hs,by rw [ht,mul_smul]⟩

theorem Many.OnSpans.restriction {I : Finset (Fin n)} {d : Fin n → ℝ} {a : ℝ}
    (h : Many.OnSpans H w K k I d p b c) :
    Restrictions H (a • w) K k I d b c := by
  intro u hu hr
  by_cases he : u = 0
  · rw [he,norm_zero,zero_pow (by decide : 2 ≠ 0),min_eq_left (Nat.cast_nonneg _),mul_zero]
    exact sum_nonneg fun _ _ => sq_nonneg _
  have hv := short_smul (generated_scaled hu) ‖u‖⁻¹
  have hh := (h _ hv (unitDirection_norm he)).2 ‖u‖ (norm_nonneg _) hr
  rwa [smul_inv_smul₀ (norm_ne_zero_iff.mpr he)] at hh

theorem small_dimension {a C T N : ℝ} (ha : 0 < a) (hC : 1 ≤ C) (hn : N ≤ T) :
    1 ≤ max C (err a T)⁻¹ * err a N := by
  have he : err a T ≤ err a N := exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left hn (by linarith))
  rw [← inv_mul_cancel₀ (err_pos a T).ne']
  exact mul_le_mul (le_max_right _ _) he (err_pos _ _).le
    (zero_le_one.trans (hC.trans (le_max_left _ _)))

theorem weighted_restriction (B : ℝ) (k : ℕ) (hK : 0 ≤ K) (hp : 0 < p)
    (hl : 0 < l) (hL : 0 < L) : WeightedRestriction B K p l L k := by
  obtain ⟨b,c,C,a,hb,hc,hC,ha,h⟩ := Many.typical_spans B k hK hp hl hL
  obtain ⟨T,hT⟩ := eventually_atTop.mp h
  refine ⟨b,c,max C (err a T)⁻¹,a,hb,hc,hC.trans (le_max_left _ _),ha,?_⟩
  intro s I w d hI hd
  rcases le_total T s.N with hn|hn
  · obtain ⟨z,hz,u,rfl⟩ := scaled_probe s w
    obtain ⟨E,hE,he⟩ := hT s.N hn s rfl z hz I d hI hd
    apply le_trans _ (hE.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (err_pos _ _).le))
    exact measureReal_mono (fun x hx => by
      by_contra hh
      exact hx (he x hh).2.restriction) (measure_ne_top _ _)
  exact measureReal_le_one.trans (small_dimension ha hC hn)

theorem proposition32 (B : ℝ) (q : ℕ) (hK : 1 ≤ K) : Proposition32 B K q := by
  have hk : 0 < K := by linarith
  have hs := (smallConst_bounds B).1
  exact proposition32_of_restriction hK (weighted_restriction B _
    (by unfold spanRange threshold; positivity) (by positivity) zero_lt_one
    (by unfold upperScale; positivity))
end TwoPoint.Uniform
