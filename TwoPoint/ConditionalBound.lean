import TwoPoint.ColumnParameters

/-! Proposition 5.3 with parameters for either spectral window. The
width multiplier h and the cutoff U may depend on the minor. -/
noncomputable section
open Real MeasureTheory
namespace TwoPoint.Sample
variable {B K l r U d H δ ε : ℝ} (s : Sample B) (ω : s.Ω) (P : ColumnParameters)

def ready (K : ℝ) :=
  s.goodMinor P.p K P.q P.C P.c ω ∧ frequencyRoom B P.p s.N

theorem conditional_one (hg : s.ready ω P K) (a : ℝ)
    (hl : |√s.N*l| ≤ K*s.N) (ho : s.offSpectrum ω (√s.N*l))
    (hδ : err (P.p.b/2) s.N ≤ δ) (hH : 0 < H) (hU : 1 ≤ U) (hd : 0 < d)
    (hw : s.Width ω (√s.N*l) (H*s.poleScale ω (√s.N*l)))
    (ht : s.TailOne ω P.p P.q d (√s.N*l) U) :
    (s.law.cols s.n).real (s.quadraticEvent ω l P.b δ a) ≤
      P.cost B d 1*(δ*H*U*(s.poleScale ω (√s.N*l))^(7/8:ℝ)+err (P.rate B d) s.N) := by
  have hS := zero_lt_one.trans_le (s.scale_one ω (√s.N*l))
  have hU' := zero_lt_one.trans_le hU
  have hL := boxMain_nonneg B P.q P.p d 1
  have hE := boxLoss_pos B P.q P.p 1
  have he := err_pos (boxRate B P.q P.p d) s.N
  have hδ' := (err_pos _ _).trans_le hδ
  have hk := s.boxes_one hg.1.1 P.hq P.hq' hd hU ho ht
  apply (s.column_one ω hg.1 P.hq P.hq' P.hμ P.hC hg.2 P.hb a hl ho hw hδ
    (by positivity) (by positivity) hk).trans
  apply le_trans _ (P.collect s.positive.le (by positivity) 1)
  rw [← width_resolvent hS,ColumnParameters.price]
  exact le_of_eq (by ring_nf)

theorem conditional_two (hg : s.ready ω P K) (a : ℝ)
    (hl : |√s.N*l| ≤ K*s.N) (hr : |√s.N*r| ≤ K*s.N)
    (ho : s.offSpectrum ω (√s.N*l)) (ho' : s.offSpectrum ω (√s.N*r))
    (hδ : err (P.p.b/2) s.N ≤ δ) (hε : err (P.p.b/2) s.N ≤ ε)
    (hH : 0 < H) (hU : 1 ≤ U) (hd : 0 < d)
    (hw : s.Width ω (√s.N*l) (H*s.poleScale ω (√s.N*l)))
    (hw' : s.Width ω (√s.N*r) (H*s.poleScale ω (√s.N*r)))
    (ht : s.TailTwo ω P.p P.q d (√s.N*l) (√s.N*r) U) :
    (s.law.cols s.n).real (s.quadraticEvent ω l P.b δ a ∩ s.quadraticEvent ω r P.b ε a) ≤
      P.cost B d 2*(δ*ε*H^2*U^2*(s.poleScale ω (√s.N*l)*s.poleScale ω (√s.N*r))^(7/8:ℝ)
        +err (P.rate B d) s.N) := by
  have hS := zero_lt_one.trans_le (s.scale_one ω (√s.N*l))
  have hT := zero_lt_one.trans_le (s.scale_one ω (√s.N*r))
  have hU' := zero_lt_one.trans_le hU
  have hL := boxMain_nonneg B P.q P.p d 2
  have hE := boxLoss_pos B P.q P.p 2
  have he := err_pos (boxRate B P.q P.p d) s.N
  have hδ' := (err_pos _ _).trans_le hδ
  have hε' := (err_pos _ _).trans_le hε
  have hk := s.boxes_two hg.1.1 P.hq P.hq' hd hU ho ho' ht
  apply (s.column_two ω hg.1 P.hq P.hq' P.hμ P.hC hg.2 P.hb a hl hr ho ho' hw hw' hδ hε
    (by positivity) (by positivity) hk).trans
  apply le_trans _ (P.collect s.positive.le (by positivity) 2)
  rw [← width_resolvent (mul_pos hS hT),ColumnParameters.price]
  exact le_of_eq (by ring_nf)
end TwoPoint.Sample
