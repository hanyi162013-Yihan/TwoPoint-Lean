import TwoPoint.PackingCost
import TwoPoint.SecondMoment

/-! The level covering estimate, Lemma 12.5. The lower concentration
test at 2t suffices to cover a level. The upper test will only be
needed later, when bounding the probability at a center. -/
noncomputable section
open Real MeasureTheory Finset Filter
namespace TwoPoint
variable {B C s α N K m L δ b t : ℝ} {d l r q : ℕ}

theorem level_cutoff (hδ : 0 < δ) (hb : 0 < b) (hb' : b ≤ δ/4) (hN : 0 < N)
    (hL : 8 ≤ L) (ht : err b N ≤ t) (hd : δ*N ≤ d) (hl : N ≤ 2*l)
    (h₁ : N ≤ q) (h₂ : (q:ℝ) ≤ 2*N) :
    err 1 ((l:ℝ)*d) ≤ (L*t)^q/8 := by
  have hp := (err_pos _ _).trans_le ht
  have hq : 0 < q := by exact_mod_cast hN.trans_le h₁
  have h : err 1 ((l:ℝ)*d) ≤ t^q := by
    apply le_trans _ (pow_le_pow_left₀ (err_pos _ _).le ht q)
    rw [err,err,← exp_nat_mul,exp_le_exp]
    linarith [mul_le_mul_of_nonneg_right h₂ (mul_pos hb hN).le,
      mul_le_mul_of_nonneg_right hb' (sq_nonneg N),
      mul_le_mul hl hd (mul_pos hδ hN).le (by positivity)]
  apply h.trans
  rw [mul_pow,le_div_iff₀ (by norm_num),mul_comm (t^q)]
  have hLq : L ≤ L^q := by
    simpa using pow_le_pow_right₀ (show 1 ≤ L by linarith) (show 1 ≤ q from hq)
  exact mul_le_mul_of_nonneg_right (hL.trans hLq) (by positivity)

def levelFactor (B C s m : ℝ) := coverFactor C (momentFactor B s (m/4))

theorem levelFactor_pos (B C s m : ℝ) : 0 < levelFactor B C s m :=
  coverFactor_pos (momentFactor_pos _ _ _) _

set_option maxHeartbeats 600000 in
theorem RectangleControl.lemma125 (H : RectangleControl B C s α)
    (hK : 0 < K) (hm : 0 < m) (hδ : 0 < δ) (hL : 8 ≤ L) (hL' : 4/√m ≤ L) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ N : ℝ in atTop, ∀ {d l r : ℕ}, N = (d:ℝ)+l →
      δ*N ≤ d → N ≤ 2*l → ((d+d:ℕ):ℝ) ≤ α*l → 0 < r → r ≤ 2 →
      ∀ (ν : EntryLaw B) (t : ℝ), err b N ≤ t → t ≤ 1/L →
      ∀ {ι : Type} (Z : ι → RawFrame d l r),
        (∀ i, CenterAt ν N K m t ((L*t)^(r*(d+l))) (Z i)) →
        ∃ J : Finset ι, (J.card:ℝ) ≤ (levelFactor B C s m/(L^2*t))^(r*(d+l)) ∧
          ∀ i, ∃ j ∈ J, frameSize (Z i-Z j) ≤ 16*N*t^2 := by
  have hL₀ : 0 < L := by linarith
  have hL₁ : 1 ≤ L := by linarith
  obtain ⟨b₀,hb₀,h⟩ := H.proposition124 (show 0 < K+2 by positivity)
    (show 0 < m/4 by positivity) hδ (show 0 < 4*L by positivity)
  let b := min b₀ (δ/4)
  have hb : 0 < b := by unfold b; positivity
  refine ⟨b,hb,?_⟩
  filter_upwards [h,eventually_gt_atTop 0] with N h' hN
  intro d l r he hd hl htall hr₀ hr ν t ht ht' ι Z hZ
  have htp := (err_pos _ _).trans_le ht
  have ht₁ : t ≤ 1 := ht'.trans (one_div_le_one_div_of_le zero_lt_one hL₁ |>.trans (by norm_num))
  have htm : 16*t^2 ≤ m := by
    have htl : 4*t ≤ √m := by
      have hh := (div_le_iff₀ (by positivity)).mp hL'
      apply le_of_mul_le_mul_left _ hL₀
      linarith [(le_div_iff₀ hL₀).mp ht']
    linarith [pow_le_pow_left₀ (by positivity) htl 2,sq_sqrt hm.le]
  have hq : N ≤ ((r*(d+l):ℕ):ℝ) ∧ ((r*(d+l):ℕ):ℝ) ≤ 2*N := by
    have h₀ : (1:ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r from hr₀)
    have h₂ : (r:ℝ) ≤ 2 := by exact_mod_cast hr
    push_cast
    rw [← he]
    exact ⟨le_mul_of_one_le_left hN.le h₀,mul_le_mul_of_nonneg_right h₂ hN.le⟩
  have hcut := level_cutoff hδ hb (min_le_right _ _) hN hL ht hd hl hq.1 hq.2
  obtain ⟨E,hE,hbad,hsec⟩ := h' he hd hl htall hr₀ hr
  have ht₄ : err b₀ N ≤ 4*t := (err_mono (show b ≤ b₀ from min_le_left _ _) hN.le).trans
    (by linarith)
  apply bounded_packing_cover Z (by positivity)
  intro J hsep
  apply (H.frame_count ν Z J hN htp ht₁ htm he.symm hr (by positivity : 0 < (L*t)^(r*(d+l)))
    hcut (fun i _ => hZ i) hsep hE hbad (hsec ν (4*t) ht₄)).trans
  rw [Nat.mul_assoc 2 r (d+l)]
  exact cover_cost H.positive.1 (momentFactor_pos _ _ _) htp hL₁ hN hq.1 hq.2
end TwoPoint
