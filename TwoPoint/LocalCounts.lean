import TwoPoint.Descent
import TwoPoint.CountWindows

/-! Lemma 4.1. Two heights give upper and lower bounds for the number
of eigenvalues, counting multiplicity. -/
noncomputable section
open MeasureTheory Real Finset
namespace TwoPoint
variable {B K r c C t x L : ℝ}

theorem Sample.count_from_heights (s : Sample B) (ω : s.Ω) (hr : 0 < r)
    (ht : 0 < t) (hL : L = 4/r)
    (hu : s.passes ω x r t) (hl : s.passes ω x r (t/L)) :
    CountRange (s.eig ω) x t (r/L) 4 := by
  have hn := s.positive
  have h₁ := hu.2
  have h₂ := hl.1
  rw [stieltjes,transform_im] at h₁ h₂
  have hLp : 0 < L := by rw [hL]; positivity
  have hk : 2*(2/s.N)/L ≤ (2*r/s.N)/2 := by
    rw [hL]
    exact le_of_eq (by field_simp; ring)
  have h := bulk_counts (s.levels ω √s.N x) ht hLp hk
    (by rw [div_mul_cancel₀ _ hn.ne']; exact h₁)
    (by rw [div_mul_cancel₀ _ hn.ne']; exact h₂)
  change 2*r/s.N*s.N*t/(2*L) ≤ (pointCount (s.eig ω) x t:ℝ) ∧
    (pointCount (s.eig ω) x t:ℝ) ≤ 2*(2/s.N)*s.N*t at h
  rw [div_mul_cancel₀ _ hn.ne',mul_assoc 2 (2/s.N) s.N,div_mul_cancel₀ _ hn.ne'] at h
  unfold CountRange
  exact ⟨by linarith [show r/L*t = 2*r*t/(2*L) by ring],by linarith⟩

theorem count_large (B : ℝ) (hK : 0 < K) (hK' : K < 2) :
    ∃ c C T : ℝ, 0 < c ∧ 4 ≤ C ∧ 0 < T ∧
      ∀ (s : Sample B) (x t : ℝ), |x| ≤ K*s.N → T ≤ t → t ≤ s.N →
        s.μ.real {ω | ¬ CountRange (s.eig ω) x t c C} ≤ C*err c t := by
  obtain ⟨r,b,D,T,hr,hr',hb,hD,hT,h⟩ := stieltjes_bulk B hK hK'
  let L := 4/r
  have hL : 1 ≤ L := (le_div_iff₀ hr).mpr (by linarith)
  have hLp : 0 < L := by linarith
  let c := min (r/L) (b/L)
  let C := max 4 (2*D)
  refine ⟨c,C,T*L,by unfold c; positivity,le_max_left _ _,mul_pos (by linarith) hLp,?_⟩
  intro s x t hx ht hu
  have ht' : T ≤ t := (le_mul_of_one_le_right (by linarith : 0 ≤ T) hL).trans ht
  have htp : 0 < t := by linarith
  have htl : t/L ≤ t := div_le_self htp.le hL
  have hsub : {ω | ¬ CountRange (s.eig ω) x t c C} ⊆
      {ω | ¬ s.passes ω x r t} ∪ {ω | ¬ s.passes ω x r (t/L)} := by
    intro ω hw
    by_contra h'
    simp only [Set.mem_union,Set.mem_ofPred_eq,not_or,not_not] at h'
    obtain ⟨h₁,h₂⟩ := s.count_from_heights ω hr htp rfl h'.1 h'.2
    exact hw ⟨(mul_le_mul_of_nonneg_right (min_le_left _ _) htp.le).trans h₁,
      h₂.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) htp.le)⟩
  apply (measureReal_mono hsub (measure_ne_top _ _)).trans
  apply (measureReal_union_le _ _).trans
  apply (add_le_add (h s x t hx ht' hu)
    (h s x (t/L) hx ((le_div_iff₀ hLp).mpr ht) (htl.trans hu))).trans
  have he : err b (t/L) = err (b/L) t := by unfold err; congr 1; ring
  have h₁ := err_mono (show c ≤ b from (min_le_right _ _).trans (div_le_self hb.le hL)) htp.le
  have h₂ := err_mono (show c ≤ b/L from min_le_right _ _) htp.le
  rw [he]
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right 4 (2*D)) (err_pos c t).le)
  linarith [mul_le_mul_of_nonneg_left h₁ hD.le,mul_le_mul_of_nonneg_left h₂ hD.le]

theorem lemma41 (B : ℝ) : LocalCounts B := by
  intro K hK hK'
  obtain ⟨c,C,T,hc,hC,_,h⟩ := count_large B hK hK'
  let D := max C (err c T)⁻¹
  have hd : C ≤ D := le_max_left _ _
  refine ⟨1,c,D,by norm_num,hc,by linarith,?_⟩
  intro s x t hx ht hu
  rw [one_mul] at hu
  rcases le_total T t with hl|hl
  · apply le_trans _ ((h s x t hx hl hu).trans (mul_le_mul_of_nonneg_right hd (err_pos _ _).le))
    apply measureReal_mono _ (measure_ne_top _ _)
    exact fun _ hw he => hw ⟨he.1,he.2.trans (mul_le_mul_of_nonneg_right hd ht.le)⟩
  · apply measureReal_le_one.trans
    have he : err c T ≤ err c t :=
      exp_le_exp.mpr (mul_le_mul_of_nonpos_left hl (neg_nonpos.mpr hc.le))
    exact (inv_mul_cancel₀ (err_pos c T).ne').symm.le.trans
      (mul_le_mul (le_max_right _ _) he (err_pos _ _).le (by linarith))

end TwoPoint
