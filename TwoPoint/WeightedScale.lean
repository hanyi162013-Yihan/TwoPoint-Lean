import TwoPoint.WeightedGrid
/-! Discretize the norm in steps of h√n. The index set has at most
1 + exp(bn) elements and is the same for every coordinate set. -/
noncomputable section
open Real Finset MeasureTheory Filter
namespace TwoPoint.Uniform.Many
variable {n r : ℕ} {B δ η K M γ a b t L W : ℝ}
variable {l h c R Q F : ℝ} {I : Finset (Fin n)} {d : Fin n → ℝ} {v : Vec n}

theorem Fine.choose (hf : Fine r l L γ a c h) (hl : 0 < l) (hc : 0 < c)
    (hn : 0 < (n:ℝ)) (hh : 1 ≤ h*√(n:ℝ)) (hR : c*√(n:ℝ) ≤ R) (hr : R ≤ exp (b*n)) :
    ∃ q : Fin (⌊exp (b*n)⌋₊+1), 0 < (q.val:ℝ) ∧ c/2 ≤ q.val*h ∧
      err b n ≤ mesh r l/q.val ∧ mesh r l/q.val ≤ 1 ∧
      q.val*h*√(n:ℝ) ≤ R ∧ R ≤ q.val*h*√(n:ℝ)+h*√(n:ℝ) := by
  let u := h*√(n:ℝ)
  have hu : 0 < u := by linarith
  have hp := hf.1
  have hm := mesh_one r hl
  have hR' := lt_of_lt_of_le (by positivity) hR
  let q := ⌊R/u⌋₊
  have hq : (q:ℝ)*u ≤ R := (le_div_iff₀ hu).mp (Nat.floor_le (by positivity))
  have hq' : R ≤ (q:ℝ)*u+u := by
    linarith [(div_lt_iff₀ hu).mp (show R/u < (q:ℝ)+1 from Nat.lt_floor_add_one _)]
  have hc' : c/2 ≤ (q:ℝ)*h := by
    apply le_of_mul_le_mul_right _ (sqrt_pos.mpr hn)
    unfold u at hq'
    linarith [mul_le_mul_of_nonneg_right (show 2*h ≤ c by
      linarith [hf.2.1,mul_le_mul_of_nonneg_right hm hp.le]) (sqrt_nonneg (n:ℝ))]
  have hm' : mesh r l ≤ q := le_of_mul_le_mul_right (by linarith [hf.2.1]) hp
  have hq₀ : 0 < (q:ℝ) := by linarith
  have hq₁ : (q:ℝ) ≤ exp (b*n) := (le_mul_of_one_le_right hq₀.le hh).trans (hq.trans hr)
  refine ⟨⟨q,Nat.lt_succ_of_le (Nat.le_floor hq₁)⟩,hq₀,hc',?_,(div_le_one hq₀).mpr hm',?_,?_⟩
  · rw [err,neg_mul,exp_neg,← one_div]
    exact (one_div_le_one_div_of_le hq₀ hq₁).trans (div_le_div_of_nonneg_right hm hq₀.le)
  · simpa only [mul_assoc] using hq
  simpa only [mul_assoc] using hq'

theorem to_points (hl : 0 < l) (hL : 0 < L) (hg : 0 < γ)
    (hd : ∀ i ∈ I, l ≤ d i ∧ d i ≤ L) (hI : γ*n ≤ I.card)
    (hv : ‖v‖ = 1) (hh : 0 < h) (hn : 0 < (n:ℝ))
    {q : ℝ} (hq : 1 ≤ q)
    (hQ : q*h*√(n:ℝ) ≤ R) (hr : R ≤ q*h*√(n:ℝ)+h*√(n:ℝ))
    (he : √(latticeCost I d (R • v)) ≤ h*√(n:ℝ)) (r : ℕ) :
    ∃ z ∈ points d L γ (q*h) I, ‖cut I v-z‖ ≤ 3*(mesh r l/q/factor r) := by
  have hq' := zero_lt_one.trans_le hq
  have hp : 0 < q*h*√(n:ℝ) := by positivity
  obtain ⟨z,hz,hd'⟩ := weighted_round hl hL hd (R • v)
  rw [norm_smul,Real.norm_of_nonneg (hp.le.trans hQ),hv,mul_one] at hz
  have hb : ‖integerVector z‖ ≤ (2*L+1)*(q*h*√(n:ℝ)) := by
    have hj := mul_le_mul_of_nonneg_right hq (by positivity : 0 ≤ h*√(n:ℝ))
    linarith [mul_le_mul_of_nonneg_left (show R ≤ 2*(q*h*√(n:ℝ)) by linarith) hL.le]
  refine ⟨_,mem_image_of_mem _ (in_ball hL hg hI hb),?_⟩
  apply (undo_close hv hp hQ hr (hd'.trans (div_le_div_of_nonneg_right he hl.le))).trans
  have hf := factor_pos r
  have hm := zero_lt_one.trans_le (mesh_one r hl)
  apply le_trans (le_of_eq (b := mesh r l/q/factor r) ?_)
  · linarith [show 0 < mesh r l/q/factor r by positivity]
  unfold mesh
  field_simp
end TwoPoint.Uniform.Many
