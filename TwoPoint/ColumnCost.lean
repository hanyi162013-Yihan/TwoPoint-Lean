import TwoPoint.FixedCost

/-! Conditional column estimates for the precise random-width events
in §2. The only analytic input in addition to a good minor is the
kernel integral of Lemma 5.2. No width independence is used. -/
noncomputable section
open MeasureTheory Real Set
namespace TwoPoint.Sample
variable {B q c C K L E b δ ε H J l r : ℝ} {p : Tolerances}
variable (s : Sample B) (ω : s.Ω)

theorem column_one (hg : s.goodMinor p K q C c ω)
    (hq : 0 < q) (hq' : q ≤ 1) (hμ : q ≤ p.μ) (hC : 0 ≤ C)
    (hroom : frequencyRoom B p s.N) (hb : 0 < b) (a : ℝ)
    (hl : |√s.N*l| ≤ K*s.N) (ho : s.offSpectrum ω (√s.N*l))
    (hH : s.Width ω (√s.N*l) H) (hδ : err (p.b/2) s.N ≤ δ)
    (hL : 0 ≤ L) (hE : 0 ≤ E) (h : KernelOne s.law p q (s.resolvent ω (√s.N*l)) L E) :
    (s.law.cols s.n).real (s.quadraticEvent ω l b δ a) ≤ widthCost *
      (2*fixedCost B p C c s.N (widthFactor b*δ*H*L) E) := by
  have hd := (err_pos _ _).trans_le hδ
  have hH' := zero_lt_one.trans_le hH.one
  have hf := zero_lt_one.trans_le (widthFactor_one hb)
  apply s.widths_one ω a hb hd.le (fixedCost_nonneg hC (by positivity) hE) hH
  intro j v hv
  have hu := binWidth_pos hb hd hH' j
  have hc := binWidth_cut hb hd hH.large hH'.le hδ j
  apply (s.lemma33_one ω hg hq hq' hμ hC hroom hv (s.resolvent_response ω _ ho hl)
    _ hu hc).trans
  exact pay_width hC hL hE (by positivity) j (binWidth_one_le hb hd.le hH'.le j)
    (by norm_num) (by norm_num) (h _ hu)

theorem column_two (hg : s.goodMinor p K q C c ω)
    (hq : 0 < q) (hq' : q ≤ 1) (hμ : q ≤ p.μ) (hC : 0 ≤ C)
    (hroom : frequencyRoom B p s.N) (hb : 0 < b) (a : ℝ)
    (hl : |√s.N*l| ≤ K*s.N) (hr : |√s.N*r| ≤ K*s.N)
    (ho : s.offSpectrum ω (√s.N*l)) (ho' : s.offSpectrum ω (√s.N*r))
    (hH : s.Width ω (√s.N*l) H) (hJ : s.Width ω (√s.N*r) J)
    (hδ : err (p.b/2) s.N ≤ δ) (hε : err (p.b/2) s.N ≤ ε)
    (hL : 0 ≤ L) (hE : 0 ≤ E)
    (h : KernelTwo s.law p q (s.resolvent ω (√s.N*l)) (s.resolvent ω (√s.N*r)) L E) :
    (s.law.cols s.n).real (s.quadraticEvent ω l b δ a ∩ s.quadraticEvent ω r b ε a) ≤ widthCost *
      (2*fixedCost B p C c s.N ((widthFactor b*δ*H)*(widthFactor b*ε*J)*L) E) := by
  have hd := (err_pos _ _).trans_le hδ
  have he := (err_pos _ _).trans_le hε
  have hH' := zero_lt_one.trans_le hH.one
  have hJ' := zero_lt_one.trans_le hJ.one
  have hf := zero_lt_one.trans_le (widthFactor_one hb)
  apply s.widths_two ω a hb hd.le he.le (fixedCost_nonneg hC (by positivity) hE) hH hJ
  intro j v hv
  have hu := binWidth_pos hb hd hH' j
  have ht := binWidth_pos hb he hJ' j
  have hc := binWidth_cut hb hd hH.large hH'.le hδ j
  have hc' := binWidth_cut hb he hJ.large hJ'.le hε j
  apply (s.lemma33_two ω hg hq hq' hμ hC hroom hv (s.resolvent_response ω _ ho hl)
    (s.resolvent_response ω _ ho' hr) _ _ hu ht hc hc').trans
  rw [mul_assoc (256*tiltBound B) (binWidth b δ H j) (binWidth b ε J j)]
  exact pay_width hC hL hE (by positivity) j
    (binWidth_two_le hb hd.le he.le hH'.le hJ'.le j) (by norm_num) le_rfl (h _ _ hu ht)
end TwoPoint.Sample
