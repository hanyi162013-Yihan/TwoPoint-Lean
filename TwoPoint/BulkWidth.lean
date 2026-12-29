import TwoPoint.BoundedResults

/-! Dyadic summation of the squared resolvent coefficients for §5.1.
The count bound can be continued beyond the bulk window by the
deterministic estimate that the total count is m. -/
noncomputable section
open MeasureTheory Real Finset
namespace TwoPoint
variable {B C c L M x : ℝ}

def pointCount {ι : Type*} [Fintype ι] (f : ι → ℝ) (x t : ℝ) :=
  (univ.filter (fun i => |f i-x| ≤ t)).card

namespace Sample
variable (s : Sample B) (ω : s.Ω)

def hsPart (x t : ℝ) :=
  ∑ i ∈ univ.filter (fun i => |s.eig ω i-x| ≤ t), (s.reciprocal ω x i)^2

theorem hs_add (_hC : 0 < C) {t : ℝ} (ht : 0 < t)
    (h : (pointCount (s.eig ω) x (2*t):ℝ) ≤ C*(2*t)) :
    s.hsPart ω x (2*t) ≤ s.hsPart ω x t+2*C/t := by
  let I := univ.filter (fun i => |s.eig ω i-x| ≤ t)
  let J := univ.filter (fun i => |s.eig ω i-x| ≤ 2*t)
  have hi : I ⊆ J := by
    intro i hi
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2.trans (by linarith)⟩
  have hj : ((J \ I).card:ℝ) ≤ C*(2*t) :=
    (Nat.cast_le.mpr (card_le_card (sdiff_subset (s := J) (t := I)))).trans h
  have hh : ∀ i ∈ J \ I, (s.reciprocal ω x i)^2 ≤ t⁻¹^2 := by
    intro i hmem
    have hx : t < |s.eig ω i-x| := lt_of_not_ge fun h' =>
      (mem_sdiff.mp hmem).2 (mem_filter.mpr ⟨mem_univ _,h'⟩)
    rw [← sq_abs,reciprocal,abs_inv]
    exact pow_le_pow_left₀ (by positivity) (by simpa only [one_div] using one_div_le_one_div_of_le ht hx.le) _
  change (∑ i ∈ J, (s.reciprocal ω x i)^2) ≤ (∑ i ∈ I, (s.reciprocal ω x i)^2)+_
  rw [← sum_sdiff hi,add_comm]
  apply add_le_add le_rfl
  apply (sum_le_sum hh).trans
  rw [sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right hj (sq_nonneg _)).trans_eq (by field_simp)

theorem bulk_width (hC : 0 < C) (hL : 1 ≤ L) (ha : s.offSpectrum ω x)
    (h : ∀ j : ℕ, (pointCount (s.eig ω) x (L*2^j):ℝ) ≤ C*(L*2^j)) :
    s.Width ω x (√(1+5*C)*√L*s.poleScale ω x) := by
  have hl := zero_lt_one.trans_le hL
  have hs := s.scale_one ω x
  have hs' := zero_lt_one.trans_le hs
  have h₁ : s.hsPart ω x L ≤ C*L*(s.poleScale ω x)^2 := by
    have hc : (pointCount (s.eig ω) x L:ℝ) ≤ C*L := by simpa using h 0
    have hp (i : Fin s.n) : (s.reciprocal ω x i)^2 ≤ (s.poleScale ω x)^2 := by
      simpa only [sq_abs,poleScale] using pow_le_pow_left₀ (abs_nonneg _)
        ((s.reciprocal_le ω x ha i).trans (le_max_right 1 _)) 2
    apply (sum_le_sum (fun i _ => hp i)).trans
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hc (sq_nonneg _)
  have h₂ (j : ℕ) : s.hsPart ω x (L*2^j)+4*C/(L*2^j) ≤
      C*L*(s.poleScale ω x)^2+4*C/L := by
    induction j with
    | zero => simpa using h₁
    | succ j ih =>
      have hc := h (j+1)
      rw [show L*2^(j+1) = 2*(L*2^j) by ring] at hc ⊢
      have ht : 0 < L*2^j := by positivity
      have hb := s.hs_add ω hC ht hc
      rw [show 4*C/(2*(L*2^j)) = 2*C/(L*2^j) by ring]
      linarith [show 4*C/(L*2^j) = 2*(2*C/(L*2^j)) by ring]
  obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt
    (∑ i, |s.eig ω i-x|) (by norm_num : (1:ℝ) < 2)
  have hall : univ.filter (fun i => |s.eig ω i-x| ≤ L*2^j) = univ := by
    refine filter_true_of_mem (fun i hi => ?_)
    exact ((single_le_sum (fun _ _ => abs_nonneg _) hi).trans hj.le).trans
      (le_mul_of_one_le_left (by positivity) hL)
  have h₃ := h₂ j
  unfold hsPart at h₃
  rw [hall] at h₃
  have hv : 1 ≤ L*(s.poleScale ω x)^2 :=
    one_le_mul_of_one_le_of_one_le hL (one_le_pow₀ hs)
  refine ⟨le_mul_of_one_le_left hs'.le (one_le_mul_of_one_le_of_one_le
    (one_le_sqrt.mpr (by linarith)) (one_le_sqrt.mpr hL)),?_⟩
  rw [mul_pow,mul_pow,sq_sqrt (by positivity),sq_sqrt hl.le]
  unfold hsSq
  have h₄ : 4*C/L ≤ 4*C := div_le_self (by positivity) hL
  linarith [show 0 < 4*C/(L*2^j) by positivity, mul_le_mul_of_nonneg_left hv hC.le]
end Sample
end TwoPoint
