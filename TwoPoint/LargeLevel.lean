import TwoPoint.ConcentrationLevel

/-! Large thresholds, equations (13.1) and (13.2). -/
noncomputable section
open Real MeasureTheory Finset Filter
namespace TwoPoint
variable {B C s α β K m M L W F t b N : ℝ} {n r : ℕ}

def AdmissibleBlock (α β : ℝ) (D : Finset (Fin n)) :=
  β*n ≤ D.card ∧ (n:ℝ) ≤ 2*Dᶜ.card ∧ ((D.card+D.card:ℕ):ℝ) ≤ α*Dᶜ.card

def UpperNets (ν : EntryLaw B) (n : ℕ) (α β K m W L F b : ℝ) :=
  ∀ (r : ℕ), 0 < r → r ≤ 2 → ∀ D : Finset (Fin n), AdmissibleBlock α β D →
    ∀ t : ℝ, err b n ≤ t → t ≤ 1/L →
    FrameNet (upperLevel ν D r L W K m t) t ((F/(L^2*t))^(r*n))

set_option maxHeartbeats 600000 in
theorem RectangleControl.upper_nets (H : RectangleControl B C s α)
    (hK : 0 < K) (hm : 0 < m) (hβ : 0 < β) (hL : 8 ≤ L) (hL' : 4/√m ≤ L) (W : ℝ) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ N : ℝ in atTop, ∀ ν : EntryLaw B, ∀ n : ℕ, (n:ℝ) = N →
      UpperNets ν n α β K m W L (levelFactor B C s m) b := by
  obtain ⟨b₀,hb₀,hc⟩ := H.lemma125 hK hm hβ hL hL'
  refine ⟨b₀,hb₀,?_⟩
  filter_upwards [hc,eventually_gt_atTop 0] with N h hN
  intro ν n he r hr₀ hr D hD t ht ht'
  subst N
  let S := upperLevel ν D r L W K m t
  have hn : D.card+Dᶜ.card = n := by simp
  have hh : ∀ V : S, CenterAt ν n K m t ((L*t)^(r*(D.card+Dᶜ.card))) (splitFrame D V.val) := by
    intro V
    refine ⟨?_,V.property.2.1,?_⟩
    · rw [splitFrame_size,V.property.1.energy_eq,card_split,mul_comm]
    · rw [hn]
      exact V.property.2.2.1
  obtain ⟨J,hJ,hnet⟩ := h (card_split D).symm hD.1 hD.2.1 hD.2.2 hr₀ hr ν t ht ht'
    (fun V : S => splitFrame D V.val) hh
  rw [hn] at hJ
  refine ⟨J,hJ,fun V => ?_⟩
  obtain ⟨U,hU,hd⟩ := hnet V
  rw [splitFrame_dist] at hd
  refine ⟨U,hU,le_of_mul_le_mul_left ?_ hN⟩
  linarith [mul_nonneg hN.le (sq_nonneg t)]

theorem paramCount_bound (hM : 0 < M) (ht : err b n ≤ t) (hb : b ≤ 1) :
    paramCount M t ≤ (1+2*M)^6 * exp (6*(n:ℝ)) := by
  unfold paramCount
  rw [div_pow]
  have h := pow_le_pow_left₀ (err_pos 1 n).le
    ((err_mono hb (Nat.cast_nonneg n)).trans ht) 6
  apply (div_le_div_of_nonneg_left (by positivity) (pow_pos (err_pos 1 n) _) h).trans
  rw [err,← exp_nat_mul,div_eq_mul_inv,← exp_neg]
  exact le_of_eq (by congr 2; push_cast; ring)

theorem large_price (hM : 0 < M) (hW : 0 < W) (hF : 0 < F) (hL : 0 < L)
    (hp : exp 20*(F*W) ≤ L) (ht : err b n ≤ t) (hb : b ≤ 1) (hr : 0 < r) :
    (F/(L^2*t))^(r*n)*(paramCount M t*(W*L*t)^(r*n)) ≤
      (1+2*M)^6 * err 14 n := by
  have htp := (err_pos _ _).trans_le ht
  rw [mul_left_comm,level_cost htp hL]
  have he : F*W/L ≤ exp (-20) := by
    rw [exp_neg,← one_div,div_le_div_iff₀ hL (exp_pos _)]
    linarith
  apply (mul_le_mul (paramCount_bound hM ht hb)
    (pow_le_pow_left₀ (by positivity) he _) (by positivity) (by positivity)).trans
  rw [mul_assoc,← exp_nat_mul,← exp_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [err,exp_le_exp]
  have hr' : (n:ℝ) ≤ ((r*n:ℕ):ℝ) := by exact_mod_cast Nat.le_mul_of_pos_left n hr
  linarith

theorem Sample.large_level (x : Sample B) {w : Vec x.n} (hw : ‖w‖ = 1)
    (hK : 0 < K) (hM : 0 < M) (hF : 0 < F) (hL : 1 ≤ L)
    (hp : exp 20*(F*equationFactor K M) ≤ L) (hb : b ≤ 1)
    (ht : err b x.N ≤ t) (ht' : t ≤ 1/L) (hr₀ : 0 < r) (hr : r ≤ 2)
    {D : Finset (Fin x.n)} {R : ℝ} (hD : AdmissibleBlock α β D)
    (hn : UpperNets x.law x.n α β R m (stepWidth K M) L F b) :
    x.μ.real (x.classEvent w K M (upperLevel x.law D r L (stepWidth K M) R m t)) ≤
      (1+2*M)^6 * err 14 x.N := by
  have hl := zero_lt_one.trans_le hL
  have h := hn r hr₀ hr D hD t ht ht'
  have ht₁ : t ≤ 1 := ht'.trans ((one_div_le_one_div_of_le zero_lt_one hL).trans (by norm_num))
  apply le_trans _ (large_price hM (equationFactor_pos hK hM) hF hl hp ht hb hr₀)
  exact x.test_class hw hK hM hl ((err_pos _ _).trans_le ht) ht₁ hr₀ hr
    (D := D) (fun _ hv => ⟨hv.1,hv.2.2.2⟩) h
end TwoPoint
