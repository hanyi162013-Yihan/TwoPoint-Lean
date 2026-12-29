import TwoPoint.BulkWidth

/-! Lemma 5.1 and the high-frequency cutoff for both bulk kernels.
This file uses counts only on the dyadic scales above L. -/
noncomputable section
open MeasureTheory Real Finset
namespace TwoPoint
variable {B C c L r a b x y T g : ℝ}

def Sides {ι : Type*} [Fintype ι] (f : ι → ℝ) (a t c : ℝ) :=
  ∀ b : ℝ, ∃ I : Finset ι, c*t ≤ I.card ∧ ∀ i ∈ I,
    0 < |f i-a| ∧ |f i-a| ≤ t ∧
      ((f i ≤ a ∧ a ≤ b) ∨ (b ≤ a ∧ a ≤ f i))

structure Sample.BulkScale (s : Sample B) (ω : s.Ω) (a r c C L : ℝ) : Prop where
  one : 1 ≤ L
  large : L ≤ r*s.N
  upper : ∀ j : ℕ, (pointCount (s.eig ω) a (L*2^j):ℝ) ≤ C*(L*2^j)
  sides : ∀ j : ℕ, L*2^j ≤ r*s.N → Sides (s.eig ω) a (L*2^j) c

def bulkRate (P : ColumnParameters) (B c r : ℝ) :=
  kernelRate B P.q (columnRate B P.p) (1/2)*(c/2*r)

theorem bulkRate_pos (P : ColumnParameters) (B : ℝ) (hc : 0 < c) (hr : 0 < r) :
    0 < bulkRate P B c r :=
  mul_pos (kernelRate_pos B P.hq (columnRate_pos _ _) (by norm_num)) (by positivity)

theorem bulk_min {m : ℝ} (hL : 1 ≤ L) (hr : 0 < r) (hr' : r ≤ 1)
    (hg : 0 < g) (ht : 0 ≤ T) :
    r*min m (√(T/(L^2/g))) ≤ min (r*m) (√(g*T)) := by
  refine le_min (mul_le_mul_of_nonneg_left (min_le_left _ _) hr.le) ?_
  apply (mul_le_mul_of_nonneg_left (min_le_right _ _) hr.le).trans
  apply (mul_le_of_le_one_left (sqrt_nonneg _) hr').trans
  apply sqrt_le_sqrt
  rw [div_div_eq_mul_div,mul_comm T]
  exact div_le_self (by positivity) (one_le_pow₀ hL)

namespace Sample
variable (s : Sample B) {ω : s.Ω} (P : ColumnParameters)

theorem bulk_tail (hc : 0 < c) (hr : 0 < r) (hr' : r ≤ 1) (hab : a ≠ b)
    (h : s.BulkScale ω a r c C L) (hxy : |y| ≤ |x|) :
    TailAt (bulkRate P B c r) s.N (L^2/sep a b) |x|
      (kernelF s.law P.q (columnRate B P.p) (x • s.resolvent ω a+y • s.resolvent ω b)) := by
  intro hx
  have hg := sep_pos hab
  have ht : L^2 ≤ sep a b * |x| := by
    rw [mul_comm]; exact (div_le_iff₀ hg).mp hx
  obtain ⟨I,hI,hi⟩ := bulk_directions (s.eig ω) hxy h.one h.large hc.le ht
    (fun j hj => h.sides j hj b)
  have hd := columnRate_pos B P.p
  have hk := kernelRate_pos B P.hq hd (by norm_num : (0:ℝ) < 1/2)
  apply (kernel_decay s.law P.hq P.hq' hd (s.double_action ω a b x y) I
    (by norm_num : (0:ℝ) < 1/2) hi).trans
  have hm := (mul_le_mul_of_nonneg_left (bulk_min (m := s.N) h.one hr hr' hg (abs_nonneg x))
    (by positivity : 0 ≤ c/2)).trans hI
  apply exp_le_exp.mpr
  apply (mul_le_mul_of_nonpos_left hm (neg_nonpos.mpr hk.le)).trans
  unfold bulkRate
  exact le_of_eq (by ring)

theorem bulk_tail_one (hc : 0 < c) (hr : 0 < r) (hr' : r ≤ 1)
    (h : s.BulkScale ω a r c C L) :
    s.TailOne ω P.p P.q (bulkRate P B c r) a (L^2) := by
  intro x
  have hs : sep a (a+1) = 1 := by
    rw [sep,show a-(a+1) = -1 by ring]; norm_num
  have ht := s.bulk_tail P hc hr hr' (show a ≠ a+1 by linarith) h
    (show |(0:ℝ)| ≤ |x| by simp)
  simpa only [hs,div_one,zero_smul,add_zero] using ht

theorem bulk_tail_two (hc : 0 < c) (hr : 0 < r) (hr' : r ≤ 1) (hab : a ≠ b)
    (h : s.BulkScale ω a r c C L) (h' : s.BulkScale ω b r c C L) :
    s.TailTwo ω P.p P.q (bulkRate P B c r) a b (L^2/sep a b) := by
  intro x y
  rcases le_total |x| |y| with hxy|hxy
  · rw [max_eq_right hxy,show sep a b = sep b a by unfold sep; rw [abs_sub_comm],
      add_comm (x • _)]
    exact s.bulk_tail P hc hr hr' hab.symm h' hxy
  · rw [max_eq_left hxy]
    exact s.bulk_tail P hc hr hr' hab h hxy
end Sample
end TwoPoint
