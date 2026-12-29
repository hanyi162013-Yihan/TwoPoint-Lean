import TwoPoint.GridCover

/-! The lattice saving absorbs the constants in all the columns. The
remaining width costs have total degree seven. -/
noncomputable section
open MeasureTheory Real Finset
namespace TwoPoint
variable {B L K M W c t a R b : ℝ} {n r m : ℕ}

def gridLoss (c W L : ℝ) := max 1 (gridFactor c * (W*L))

theorem grid_saving (hc : 0 < c) (hW : 0 < W) (hL : 0 < L) (ha : 0 < a)
    (ha' : gridLoss c W L ^ 4 * a ≤ exp (-40))
    (hr : r ≤ 2) (hm : (n:ℝ) ≤ 2*m) :
    (gridFactor c*(W*L))^(r*n)*a^m ≤ err 20 n := by
  let F := gridLoss c W L
  have hf : 1 ≤ F := le_max_left _ _
  have he : gridFactor c*(W*L) ≤ F := le_max_right _ _
  have hF : 0 < F := by linarith
  have hG := gridFactor_pos hc
  have hm' : n ≤ 2*m := by exact_mod_cast hm
  have hq : r*n ≤ 4*m := by nlinarith
  have hh := (pow_le_pow_left₀ (by positivity) he (r*n)).trans (pow_le_pow_right₀ hf hq)
  apply (mul_le_mul_of_nonneg_right hh (pow_nonneg ha.le m)).trans
  rw [pow_mul,← mul_pow]
  apply (pow_le_pow_left₀ (by positivity : 0 ≤ F^4*a) ha' m).trans
  rw [← exp_nat_mul,err,exp_le_exp]
  linarith

theorem grid_price (hc : 0 < c) (hM : 0 < M) (hW : 0 < W) (hL : 0 < L)
    (ha : 0 < a) (ha' : gridLoss c W L ^ 4 * a ≤ exp (-40)) (ht : err b n ≤ t) (hb : b ≤ 1)
    (hr : r ≤ 2) (hm : (n:ℝ) ≤ 2*m) :
    (gridFactor c/t)^(r*n+1)*a^m*(paramCount M t*(W*L*t)^(r*n)) ≤
      gridFactor c*(1+2*M)^6*err 13 n := by
  have hp := gridFactor_pos hc
  have htp := (err_pos _ _).trans_le ht
  have hdiv : gridFactor c/t ≤ gridFactor c*exp n := by
    apply (div_le_div_of_nonneg_left hp.le (err_pos 1 n)
      ((err_mono hb (Nat.cast_nonneg n)).trans ht)).trans
    rw [err,neg_one_mul,exp_neg,div_inv_eq_mul]
  have he : (gridFactor c/t)^(r*n)*(W*L*t)^(r*n) = (gridFactor c*(W*L))^(r*n) := by
    rw [← mul_pow,show gridFactor c/t*(W*L*t) = gridFactor c*(W*L) by field_simp]
  have h := grid_saving hc hW hL ha ha' hr hm
  have hh := mul_le_mul (mul_le_mul hdiv (paramCount_bound hM ht hb)
    (by unfold paramCount; positivity) (by positivity)) h (by positivity) (by positivity)
  rw [← he] at hh
  rw [pow_succ]
  apply le_trans (le_of_eq (by ring : _ =
    gridFactor c/t * paramCount M t * ((gridFactor c/t)^(r*n)*(W*L*t)^(r*n)*a^m)))
  apply hh.trans
  rw [err,err,mul_mul_mul_comm,mul_assoc,← exp_add,← exp_add]
  exact le_of_eq (by congr 2; ring)

theorem Sample.small_level (s : Sample B) {w : Vec s.n} (hw : ‖w‖ = 1)
    (hK : 0 < K) (hM : 0 < M) (hc : 0 < c) (hL : 0 < L) (hb : b ≤ 1)
    (ha : 0 < a) (ha' : a ≤ c/10) (h₀ : gridLoss c (equationFactor K M) L ^ 4*a ≤ exp (-40))
    (hn : 1 ≤ a*√s.N) (hR : c*√s.N ≤ R) (hR' : R ≤ exp (b*s.N))
    (hr : r ≤ 2) (j : Fin r) (D I : Finset (Fin s.n)) (hI : s.N ≤ 2*I.card) :
    s.μ.real (s.classEvent w K M (lowerLevel s.law D I j L b a R)) ≤
      gridFactor c*(1+2*M)^6 * err 13 s.N := by
  let t := a*√s.N/R
  obtain ⟨hp,ht,htc,ht'⟩ := grid_scale s.pos hc ha ha' hR (show t = a*√s.N/R by rfl)
  have hcut : err b s.N ≤ t := by
    apply le_trans _ (div_le_div_of_nonneg_right hn hp.le)
    rw [err,neg_mul,exp_neg,← one_div]
    exact one_div_le_one_div_of_le hp hR'
  have hn' := grid_cover s.pos hr hc ha hp hI (show t = a*√s.N/R by rfl)
    ht' htc j (S := lowerLevel s.law D I j L b a R) (fun _ h => ⟨h.1,h.2.2⟩)
  apply le_trans _ (grid_price hc hM (equationFactor_pos hK hM) hL ha h₀ hcut hb hr hI)
  exact s.test_class hw hK hM hL ht (by linarith) (Nat.zero_lt_of_lt j.isLt) hr (D := D)
    (fun _ h => ⟨h.1,h.2.1 _ (hcut.trans (le_mul_of_one_le_left ht.le
      (by linarith [stepWidth_large hK hM])))⟩) hn'
end TwoPoint
