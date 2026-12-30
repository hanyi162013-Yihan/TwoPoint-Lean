import TwoPoint.AnnulusRows
/-! A size cutoff on the sum does not require a lower bound. When
the sum vanishes the relevant directions are purely spectral. -/
noncomputable section
open MeasureTheory Real Set
namespace TwoPoint.Uniform
variable {B : ℝ} {n : ℕ}

theorem sum_tail (ν : EntryLaw B) (hn : 0 < n) :
    (ν.twins n).real {z | 4*threshold B*√(n:ℝ) < ‖diffSum z‖} ≤ 4*err 4 n := by
  let S := {x : Col n | 2*threshold B*√(n:ℝ) < ‖column x‖}
  have hsub : {z : Col n × Col n | 4*threshold B*√(n:ℝ) < ‖diffSum z‖} ⊆
      (Prod.fst ⁻¹' S) ∪ (Prod.snd ⁻¹' S) := by
    intro z hz
    change 4*threshold B*√(n:ℝ) < ‖column z.1+column z.2‖ at hz
    by_contra h
    have h₁ : ‖column z.1‖ ≤ 2*threshold B*√(n:ℝ) := le_of_not_gt fun h' => h (Or.inl h')
    have h₂ : ‖column z.2‖ ≤ 2*threshold B*√(n:ℝ) := le_of_not_gt fun h' => h (Or.inr h')
    linarith [norm_add_le (column z.1) (column z.2)]
  apply (measureReal_mono hsub (measure_ne_top _ _)).trans
  apply (measureReal_union_le _ _).trans
  apply (add_le_add ((preimage_prob measurePreserving_fst S (measure_ne_top _ _)).trans
    (column_tail ν hn)) ((preimage_prob measurePreserving_snd S (measure_ne_top _ _)).trans
    (column_tail ν hn))).trans
  exact le_of_eq (by ring)

theorem root_error {c a D m : ℝ} (hd : 0 ≤ D) (hm : 0 ≤ m)
    (h : D ≤ err a m+err (smallConst B/8) m+4*err 4 m) :
    √(err c m+D) ≤ 3*err (min c (min a (min (smallConst B/8) 4))/2) m := by
  let v := min c (min a (min (smallConst B/8) 4))
  have he : err (v/2) m ^ 2 = err v m := by
    unfold err
    rw [sq,← exp_add]
    congr 1
    ring
  have h₁ : v ≤ c := min_le_left _ _
  have h₂ : v ≤ a := (min_le_right _ _).trans (min_le_left _ _)
  have h₃ : v ≤ min (smallConst B/8) 4 := (min_le_right _ _).trans (min_le_right _ _)
  have hp := err_pos c m
  have hp' := err_pos (v/2) m
  apply le_of_sq_le_sq _ (mul_nonneg (by norm_num) hp'.le)
  rw [mul_pow,he,sq_sqrt (by positivity)]
  linarith [err_mono h₁ hm,err_mono h₂ hm,err_mono (h₃.trans (min_le_left _ _)) hm,
    err_mono (h₃.trans (min_le_right _ _)) hm]
end TwoPoint.Uniform
