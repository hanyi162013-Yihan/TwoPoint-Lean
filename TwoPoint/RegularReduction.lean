import TwoPoint.RegularDeletion
import TwoPoint.RevisedResults

/-! The reduction of all upper bounds in §1 to just the k = 2
conditional estimate at one exponentially small scale. -/
noncomputable section
open MeasureTheory Real Set Filter
namespace TwoPoint.Uniform
variable {B : ℝ}

theorem exclusions (B : ℝ) :
    ∃ b K : ℝ, 0 < b ∧ 0 ≤ K ∧ ∀ α : ℝ, 0 < α →
      ∃ L q : ℝ, 1 ≤ L ∧ 0 < q ∧ ∀ᶠ N : ℝ in atTop, ∀ s : Sample B, s.N = N →
        s.μ.real (excluded s b K (err α N)) ≤ L*err q N := by
  obtain ⟨b,hb,C,hC,c,hc,H⟩ := TwoPoint.lemma21 B
  let K := 2*threshold B
  obtain ⟨D,hD,d,hd,G⟩ := norm_bound B
  refine ⟨b,K,hb,by unfold K threshold; positivity,?_⟩
  intro α ha
  obtain ⟨L,q,hL,hq,F⟩ := pole_eventually B ha hb K
  let u := min c (min d q)
  refine ⟨C+(D+L),u,by linarith,by unfold u; positivity,?_⟩
  filter_upwards [F] with N hN
  rintro s rfl
  have h₁ := H s _ _ ⟨rfl,rfl⟩
  have h₂ := G s _ _ ⟨rfl,rfl⟩
  rw [zero_add] at h₁ h₂
  apply (measureReal_union_le _ _).trans
  rw [add_mul,add_mul]
  apply add_le_add (h₁.trans (mul_le_mul_of_nonneg_left
    (err_mono (min_le_left _ _) s.positive.le) (by linarith)))
  apply (measureReal_union_le _ _).trans
  exact add_le_add (h₂.trans (mul_le_mul_of_nonneg_left
    (err_mono (by unfold u; simp) s.positive.le) (by linarith)))
    ((hN s rfl).trans (mul_le_mul_of_nonneg_left
    (err_mono (by unfold u; simp) s.positive.le) (by linarith)))

theorem windows_of_regular (H : RegularValues B) : DisjointWindows B := by
  obtain ⟨b,K,hb,hK,hE⟩ := exclusions B
  have hR : 1 ≤ cap b := le_max_left _ _
  obtain ⟨α,D,hα,hD,hd⟩ := averaged_regular H (by linarith : 1 ≤ K+1) hR
  obtain ⟨L,q,hL,hq,he⟩ := hE α hα
  have hr : 0 < cap b := by linarith
  have hs : 0 < slack (cap b) := by unfold slack; positivity
  have ht : Tendsto (err (4*α-α)) atTop (nhds 0) := by
    have ha : 0 < 4*α-α := by linarith
    unfold err
    simpa only [neg_mul,mul_comm (4*α-α),Function.comp_def,id_eq] using
      tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.atTop_mul_const ha)
  obtain ⟨M,hM⟩ := eventually_atTop.1 (hd.and (he.and
    ((eventually_ge_atTop (1024:ℝ)).and
    (ht.eventually (gt_mem_nhds (div_pos hs hr))))))
  let C := max D (max L (err q M)⁻¹)
  have hC : D ≤ C := le_max_left _ _
  have hC' : 0 < C := by linarith
  refine ⟨4*α,C,q,by positivity,hD.trans hC,hq,?_⟩
  intro s
  have hn := s.positive
  have he' := err_pos (4*α) s.N
  rcases le_total s.N M with hm|hm
  · refine ⟨Set.univ,?_,?_⟩
    · have hle : err q M ≤ err q s.N :=
        exp_le_exp.mpr (mul_le_mul_of_nonpos_left hm (by linarith))
      rw [probReal_univ]
      exact (inv_mul_cancel₀ (err_pos q M).ne').symm.le.trans
        (mul_le_mul (by unfold C; simp) hle (err_pos _ _).le hC'.le)
    intro x y _ _
    rw [sdiff_univ,measureReal_empty]
    positivity
  obtain ⟨hg,hf,hN,hsmall⟩ := hM _ hm
  refine ⟨excluded s b K (err α s.N),(hf s rfl).trans
    (mul_le_mul_of_nonneg_right (by unfold C; simp) (err_pos _ _).le),?_⟩
  intro x y hxy _
  apply le_trans _ (mul_le_mul_of_nonneg_right hC (sq_nonneg _))
  have ht' : err (4*α) s.N / err α s.N * cap b ≤ slack (cap b) := by
    rw [err_div]
    exact ((lt_div_iff₀ hr).mp hsmall).le
  exact deletion_cost s hN hb (err_pos α _) he' (err_mono (by linarith) hn.le)
    (err_le_one (by positivity) hn.le) ht' hxy hD (fun m hn' => hg m hn' x y)

theorem factorial_of_regular (H : RegularValues B) : Nonempty (FactorialBound B) :=
  factorial_of_windows (windows_of_regular H)
end TwoPoint.Uniform
