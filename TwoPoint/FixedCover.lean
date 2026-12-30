import TwoPoint.FixedPacking
import TwoPoint.FrameCover
/-! The level cover (7.8) for every fixed number of columns. -/
noncomputable section
open Real MeasureTheory Finset Filter
namespace TwoPoint.Uniform.Many
variable {B C s α N K m L δ b t W : ℝ} {d l r q : ℕ}

theorem cover_cost (hC : 0 < C) (hW : 0 < W) (ht : 0 < t) (hL : 1 ≤ L)
    (hN : 0 < N) (h₁ : N ≤ q) (h₂ : (q:ℝ) ≤ factor r*N) :
    (err (4*L*factor r) N + (W*(4*t))^(2*q)/(err (2*C) N*(L*t)^q/8)^2) /
      ((cubePrice*exp (-1)*(t/factor r))^q/2) ≤ (factor r*coverFactor C W/(L^2*t))^q := by
  have hc := cubePrice_pos
  have hp : 0 < L := by linarith
  have hf := factor_pos r
  have heq : err (4*L*factor r) N = err (4*L) (factor r*N) := by unfold err; congr 1; ring
  rw [heq]
  have h₂' : (q:ℝ) ≤ 2*(factor r*N) := by linarith [mul_pos hf hN]
  have hh := add_le_add (cover_bad hL (coverLoss_one hC hW) h₂')
    (cover_markov hC hW ht hL hN h₁)
  apply (div_le_div_of_nonneg_right hh (by positivity)).trans
  rw [← two_mul,pow_mul,div_div_eq_mul_div]
  let F := (coverLoss C W/L)^2/(cubePrice*exp (-1)*(t/factor r))
  have hF : 0 ≤ F := by unfold F; positivity
  have he : (4:ℝ) ≤ 4^q := by
    have hh : 0 < q := by exact_mod_cast (hN.trans_le h₁)
    simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4) (show 1 ≤ q from hh)
  have h : factor r*coverFactor C W/(L^2*t) = 4*F := by
    unfold F coverFactor
    field_simp
  rw [h,mul_pow 4]
  apply le_trans _ (mul_le_mul_of_nonneg_right he (pow_nonneg hF _))
  unfold F
  rw [div_pow]
  exact le_of_eq (by ring)

theorem level_cutoff (hδ : 0 < δ) (hb : 0 < b) (hb' : b ≤ δ/2/factor r) (hN : 0 < N)
    (hL : 8 ≤ L) (ht : err b N ≤ t) (hd : δ*N ≤ d) (hl : N ≤ 2*l)
    (h₁ : N ≤ q) (h₂ : (q:ℝ) ≤ factor r*N) :
    err 1 ((l:ℝ)*d) ≤ (L*t)^q/8 := by
  have hp := (err_pos _ _).trans_le ht
  have hq : 0 < q := by exact_mod_cast hN.trans_le h₁
  have h : err 1 ((l:ℝ)*d) ≤ t^q := by
    apply le_trans _ (pow_le_pow_left₀ (err_pos _ _).le ht q)
    rw [err,err,← exp_nat_mul,exp_le_exp]
    have hbr := (le_div_iff₀ (factor_pos r)).mp hb'
    linarith [mul_le_mul_of_nonneg_right h₂ (mul_pos hb hN).le,
      mul_le_mul_of_nonneg_right hbr (sq_nonneg N),
      mul_le_mul hl hd (mul_pos hδ hN).le (by positivity)]
  apply h.trans
  rw [mul_pow,le_div_iff₀ (by norm_num),mul_comm (t^q)]
  have hLq : L ≤ L^q := by
    simpa using pow_le_pow_right₀ (show 1 ≤ L by linarith) (show 1 ≤ q from hq)
  exact mul_le_mul_of_nonneg_right (hL.trans hLq) (by positivity)

set_option maxHeartbeats 600000 in
theorem level_cover (r : ℕ) (H : RectangleControl B C s α)
    (hK : 0 < K) (hm : 0 < m) (hδ : 0 < δ) (hL : 8 ≤ L) (hL' : 4/√m ≤ L) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ N : ℝ in atTop, ∀ {d l : ℕ}, N = (d:ℝ)+l →
      δ*N ≤ d → N ≤ 2*l → ((d+d:ℕ):ℝ) ≤ α*l → 0 < r →
      ∀ (ν : EntryLaw B) (t : ℝ), err b N ≤ t → t ≤ 1/L →
      ∀ {ι : Type} (Z : ι → RawFrame d l r),
        (∀ i, CenterAt ν N K m t ((L*t)^(r*(d+l))) (Z i)) →
        ∃ J : Finset ι, (J.card:ℝ) ≤ (factor r*levelFactor B C s m/(L^2*t))^(r*(d+l)) ∧
          ∀ i, ∃ j ∈ J, frameSize (Z i-Z j) ≤ 16*N*t^2 := by
  have hL₀ : 0 < L := by linarith
  have hL₁ : 1 ≤ L := by linarith
  have hf := factor_pos r
  obtain ⟨b₀,hb₀,h⟩ := second_moment r H (show 0 < K+2 by positivity)
    (show 0 < m/4 by positivity) hδ (show 0 < 4*L*factor r by positivity)
  let b := min b₀ (δ/2/factor r)
  have hb : 0 < b := by unfold b; positivity
  refine ⟨b,hb,?_⟩
  filter_upwards [h,eventually_gt_atTop 0] with N h' hN
  intro d l he hd hl htall hr₀ ν t ht ht' ι Z hZ
  have htp := (err_pos _ _).trans_le ht
  have ht₁ : t ≤ 1 := ht'.trans (one_div_le_one_div_of_le zero_lt_one hL₁ |>.trans (by norm_num))
  have htm : 16*t^2 ≤ m := by
    have htl : 4*t ≤ √m := by
      have hh := (div_le_iff₀ (by positivity)).mp hL'
      apply le_of_mul_le_mul_left _ hL₀
      linarith [(le_div_iff₀ hL₀).mp ht']
    linarith [pow_le_pow_left₀ (by positivity) htl 2,sq_sqrt hm.le]
  have hq : N ≤ ((r*(d+l):ℕ):ℝ) ∧ ((r*(d+l):ℕ):ℝ) ≤ factor r*N := by
    have h₀ : (1:ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r from hr₀)
    have h₂ : (r:ℝ) ≤ factor r := by unfold factor; linarith
    push_cast
    rw [← he]
    exact ⟨le_mul_of_one_le_left hN.le h₀,mul_le_mul_of_nonneg_right h₂ hN.le⟩
  have hcut := level_cutoff hδ hb (min_le_right _ _) hN hL ht hd hl hq.1 hq.2
  obtain ⟨E,hE,hbad,hsec⟩ := h' he hd hl htall hr₀
  have ht₄ : err b₀ N ≤ 4*t := (err_mono (show b ≤ b₀ from min_le_left _ _) hN.le).trans
    (by linarith)
  apply bounded_packing_cover Z (by positivity)
  intro J hsep
  apply (frame_count H ν Z J hN htp ht₁ htm he.symm (by positivity : 0 < (L*t)^(r*(d+l)))
    hcut (fun i _ => hZ i) hsep hE hbad (hsec ν (4*t) ht₄)).trans
  rw [Nat.mul_assoc 2 r (d+l)]
  exact cover_cost H.positive.1 (momentFactor_pos _ _ _) htp hL₁ hN hq.1 hq.2
end TwoPoint.Uniform.Many
