import TwoPoint.FixedCover
import TwoPoint.FixedEquation
import TwoPoint.LargeLevel
/-! The large concentration levels in Lemma 8.2. -/
noncomputable section
open Real Finset MeasureTheory Filter
namespace TwoPoint.Uniform.Many
variable {B C s α β K m M L W F t b N : ℝ} {n r : ℕ}

theorem net_cost_bound (hM : 0 < M) (ht : err b n ≤ t) (hb : 0 < b)
    (hb' : b ≤ 1/factor (params r)) :
    netCost r M t ≤ (1+2*M)^(params r) * exp n := by
  unfold netCost
  rw [div_pow]
  apply (div_le_div_of_nonneg_left (by positivity) (pow_pos (err_pos b n) _)
    (pow_le_pow_left₀ (err_pos b n).le ht _)).trans
  rw [err,← exp_nat_mul,div_eq_mul_inv,← exp_neg]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [exp_le_exp]
  linarith [mul_le_mul_of_nonneg_right (rank_scale hb hb') (Nat.cast_nonneg (α := ℝ) n)]

def UpperNets (r : ℕ) (ν : EntryLaw B) (n : ℕ) (α β K m W L F b : ℝ) :=
  0 < r → ∀ D : Finset (Fin n), AdmissibleBlock α β D →
    ∀ t : ℝ, err b n ≤ t → t ≤ 1/L →
    FrameNet (upperLevel ν D r L W K m t) t ((F/(L^2*t))^(r*n))

set_option maxHeartbeats 600000 in
theorem upper_nets (r : ℕ) (H : RectangleControl B C s α)
    (hK : 0 < K) (hm : 0 < m) (hβ : 0 < β) (hL : 8 ≤ L) (hL' : 4/√m ≤ L) (W : ℝ) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ N : ℝ in atTop, ∀ ν : EntryLaw B, ∀ n : ℕ, (n:ℝ) = N →
      UpperNets r ν n α β K m W L (factor r*levelFactor B C s m) b := by
  obtain ⟨b₀,hb₀,hc⟩ := level_cover r H hK hm hβ hL hL'
  refine ⟨b₀,hb₀,?_⟩
  filter_upwards [hc,eventually_gt_atTop 0] with N h hN
  intro ν n he hr₀ D hD t ht ht'
  subst N
  let S := upperLevel ν D r L W K m t
  have hn : D.card+Dᶜ.card = n := by simp
  have hh : ∀ V : S, CenterAt ν n K m t ((L*t)^(r*(D.card+Dᶜ.card))) (splitFrame D V.val) := by
    intro V
    refine ⟨?_,V.property.2.1,?_⟩
    · rw [splitFrame_size,V.property.1.energy_eq,card_split,mul_comm]
    · rw [hn]
      exact V.property.2.2.1
  obtain ⟨J,hJ,hnet⟩ := h (card_split D).symm hD.1 hD.2.1 hD.2.2 hr₀ ν t ht ht'
    (fun V : S => splitFrame D V.val) hh
  rw [hn] at hJ
  refine ⟨J,hJ,fun V => ?_⟩
  obtain ⟨U,hU,hd⟩ := hnet V
  rw [splitFrame_dist] at hd
  refine ⟨U,hU,le_of_mul_le_mul_left ?_ hN⟩
  linarith [mul_nonneg hN.le (sq_nonneg t)]

theorem large_price (hM : 0 < M) (hW : 0 < W) (hF : 0 < F) (hL : 0 < L)
    (hp : exp 20*(F*W) ≤ L) (ht : err b n ≤ t) (hb : 0 < b) (hb' : b ≤ 1/factor (params r)) (hr : 0 < r) :
    (F/(L^2*t))^(r*n)*(netCost r M t*(W*L*t)^(r*n)) ≤
      (1+2*M)^(params r) * err 14 n := by
  have htp := (err_pos _ _).trans_le ht
  rw [mul_left_comm,level_cost htp hL]
  have he : F*W/L ≤ exp (-20) := by
    rw [exp_neg,← one_div,div_le_div_iff₀ hL (exp_pos _)]
    linarith
  apply (mul_le_mul (net_cost_bound hM ht hb hb')
    (pow_le_pow_left₀ (by positivity) he _) (by positivity) (by positivity)).trans
  rw [mul_assoc,← exp_nat_mul,← exp_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [err,exp_le_exp]
  have hr' : (n:ℝ) ≤ ((r*n:ℕ):ℝ) := by exact_mod_cast Nat.le_mul_of_pos_left n hr
  linarith [Nat.cast_nonneg (α := ℝ) n]

theorem large_level (x : Sample B) {w : Vec x.n} (hw : ‖w‖ = 1)
    (hK : 0 < K) (hM : 0 < M) (hF : 0 < F) (hL : 1 ≤ L)
    (hp : exp 20*(F*priceEq r K M) ≤ L) (hb : 0 < b) (hb' : b ≤ 1/factor (params r))
    (ht : err b x.N ≤ t) (ht' : t ≤ 1/L) (hr₀ : 0 < r)
    {D : Finset (Fin x.n)} {R : ℝ} (hD : AdmissibleBlock α β D)
    (hn : UpperNets r x.law x.n α β R m (width r K M) L F b) :
    x.μ.real (x.classEvent w K M (upperLevel x.law D r L (width r K M) R m t)) ≤
      (1+2*M)^(params r) * err 14 x.N := by
  have hl := zero_lt_one.trans_le hL
  have h := hn hr₀ D hD t ht ht'
  have ht₁ : t ≤ 1 := ht'.trans ((one_div_le_one_div_of_le zero_lt_one hL).trans (by norm_num))
  apply le_trans _ (large_price hM (price_pos r hK hM) hF hl hp ht hb hb' hr₀)
  exact test_class x hw hK hM hl ((err_pos _ _).trans_le ht) ht₁ hr₀
    (D := D) (fun _ hv => ⟨hv.1,hv.2.2.2⟩) h
end TwoPoint.Uniform.Many
