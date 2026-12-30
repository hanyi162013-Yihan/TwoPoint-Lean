import TwoPoint.FactorialReduction
/-! Unconditional factorial estimate on every separated bulk region,
for arbitrary Borel sets. There is no lower bound on the side lengths
of the boxes used to describe the set. -/
noncomputable section
open MeasureTheory Set Metric Real Filter
namespace TwoPoint.Uniform
variable {B K Δ : ℝ}

def bulkRegion (K Δ : ℝ) (s : Sample B) : Set (ℝ × ℝ) :=
  {z | |z.1| ≤ K*s.N ∧ |z.2| ≤ K*s.N ∧ Δ ≤ |z.1-z.2|}

theorem bulk_factorial (B : ℝ) (hK : 0 < K) (hk : K < 2) (hΔ : 0 < Δ) :
    Regional B (bulkRegion K Δ) := by
  let κ := (2-K)/2
  have hκ : 0 < κ := by unfold κ; linarith
  obtain ⟨C,hC,c,hc,H⟩ := (results B).2.2.1 κ (Δ/2) hκ (by unfold κ; linarith) (by positivity)
  let a := c/2
  have ha : 0 < a := by unfold a; positivity
  have he : Tendsto (err a) atTop (nhds 0) := by
    unfold err
    simpa only [neg_mul,mul_comm a,Function.comp_def,id_eq]
      using tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.atTop_mul_const ha)
  obtain ⟨M,hM⟩ := eventually_atTop.1
    (he.eventually (gt_mem_nhds (show 0 < min κ (Δ/4) by positivity)))
  let D := max C (err c M)⁻¹
  have hD : C ≤ D := le_max_left _ _
  refine regional_of_windows ha (hC.trans hD) hc ?_
  intro s
  have hn := s.positive
  have hC' : 0 < C := by linarith
  have hD' : 0 < D := by linarith
  have hr := err_pos a s.N
  have hp := err_pos c s.N
  rcases le_total s.N M with hm|hm
  · refine ⟨Set.univ,?_,?_⟩
    · have hle : err c M ≤ err c s.N :=
        exp_le_exp.mpr (mul_le_mul_of_nonpos_left hm (by linarith))
      rw [probReal_univ]
      exact (inv_mul_cancel₀ (err_pos c M).ne').symm.le.trans
        (mul_le_mul (le_max_right _ _) hle (err_pos _ _).le hD'.le)
    intro x y _ _
    simp only [sdiff_univ,measureReal_empty]
    positivity
  refine ⟨∅,by rw [measureReal_empty]; positivity,?_⟩
  rintro x y _ ⟨⟨u,v⟩,⟨hu,hv,hd⟩,hdist⟩
  simp only [Prod.dist_eq,Real.dist_eq,max_le_iff,abs_le] at hdist
  change |u| ≤ K*s.N at hu
  change |v| ≤ K*s.N at hv
  change Δ ≤ |u-v| at hd
  have h₁ := (lt_min_iff.mp (hM _ hm)).1
  have h₂ := (lt_min_iff.mp (hM _ hm)).2
  have h₃ : K*s.N+err a s.N ≤ (2-κ)*s.N := by
    have h := mul_le_mul_of_nonneg_left s.one hκ.le
    unfold κ at *
    linarith
  have hx : |x| ≤ (2-κ)*s.N := by
    rw [abs_le] at hu ⊢
    constructor <;> linarith
  have hy : |y| ≤ (2-κ)*s.N := by
    rw [abs_le] at hv ⊢
    constructor <;> linarith
  have hxy : Δ/2 ≤ |x-y| := by
    rw [le_abs] at hd ⊢
    rcases hd with hd|hd
    · left; linarith
    · right; linarith
  rw [sdiff_empty]
  apply (H s _ _ ⟨x,y,_,_,hx,hy,hxy,hr.le,hr.le,rfl,rfl⟩).trans
  have heq : err c s.N = err a s.N*err a s.N := by
    unfold err a
    rw [← Real.exp_add]
    congr 1
    ring
  rw [heq]
  exact mul_le_mul (by exact hD) (by nlinarith [sq_nonneg (err a s.N)]) (by positivity) hD'.le
end TwoPoint.Uniform
