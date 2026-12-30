import TwoPoint.FixedCode

/-! Low concentration levels with any family of centers on at least γn coordinates. -/
noncomputable section
open Real Finset MeasureTheory Filter
namespace TwoPoint.Uniform.Many
variable {n r : ℕ} {B δ η K M γ a b t L W : ℝ}

def Discount (r : ℕ) (γ W a : ℝ) :=
  ∀ n m : ℕ, γ*n ≤ (m:ℝ) → W^(r*n)*a^m ≤ err 20 n

theorem discount_exists (r : ℕ) (hg : 0 < γ) (hw : 0 < W) :
    ∃ a, 0 < a ∧ a ≤ 1 ∧ Discount r γ W a := by
  let F := (r:ℝ)*|log W|+20
  have hf : 0 < F := by unfold F; positivity
  refine ⟨exp (-(F/γ)),exp_pos _,exp_le_one_iff.mpr (by exact neg_nonpos.mpr (by positivity)),?_⟩
  intro n m hm
  conv_lhs => lhs; lhs; rw [← exp_log hw]
  rw [← exp_nat_mul,← exp_nat_mul,← exp_add,err,exp_le_exp,Nat.cast_mul]
  have h := mul_le_mul_of_nonneg_right hm (show 0 ≤ F/γ by positivity)
  rw [show γ*n*(F/γ) = (n:ℝ)*F by field_simp] at h
  unfold F at h
  linarith [mul_le_mul_of_nonneg_left (le_abs_self (log W)) (by positivity : 0 ≤ (r:ℝ)*n)]

def low (ν : EntryLaw B) (D I : Finset (Fin n)) (j : Fin r) (L b t : ℝ)
    (A : Finset (Vec I.card)) :=
  {V : Fin n → Vec r | IsFrame V ∧ SmallThreshold ν D L (err b n) V ∧
    ∃ x ∈ A, ‖cut I (frameColumn V j)-x‖ ≤ 3*(t/factor r)}

theorem small_price (hM : 0 < M) (hW : 0 < W) (hL : 0 < L)
    (ha : 0 < a) (hs : Discount r γ (codeBase r*(W*L)) a)
    (ht : err b n ≤ t) (hb : 0 < b) (hb' : b ≤ 1/factor (params r))
    {m : ℕ} (hm : γ*n ≤ (m:ℝ)) :
    (codeBase r/t)^(r*n)*a^m*(netCost r M t*(W*L*t)^(r*n)) ≤
      (1+2*M)^(params r)*err 14 n := by
  have htp := (err_pos _ _).trans_le ht
  have hG := zero_lt_one.trans_le (code_one r)
  have h := hs n m hm
  have he : (codeBase r/t)^(r*n)*(W*L*t)^(r*n) = (codeBase r*(W*L))^(r*n) := by
    rw [← mul_pow,show codeBase r/t*(W*L*t) = codeBase r*(W*L) by field_simp]
  rw [← he] at h
  apply le_trans (le_of_eq (by ring : _ = netCost r M t *
    ((codeBase r/t)^(r*n)*(W*L*t)^(r*n)*a^m)))
  apply (mul_le_mul (net_cost_bound hM ht hb hb') h (by positivity) (by positivity)).trans
  rw [mul_assoc,err,err,← exp_add]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α := ℝ) n]))
    (by positivity)

theorem small_level (s : Sample B) {w : Vec s.n} (hw : ‖w‖ = 1)
    (hK : 0 < K) (hM : 0 < M) (hL : 0 < L) (hb : 0 < b) (hb' : b ≤ 1/factor (params r))
    (ha : 0 < a) (hs : Discount r γ (codeBase r*(priceEq r K M*L)) a)
    (ht : err b s.N ≤ t) (ht' : t ≤ 1)
    (j : Fin r) (D I : Finset (Fin s.n)) (hI : γ*s.N ≤ I.card)
    (A : Finset (Vec I.card)) (hA : (A.card:ℝ) ≤ (codeBase r/t*a)^I.card) :
    s.μ.real (s.classEvent w K M (low s.law D I j L b t A)) ≤
      (1+2*M)^(params r)*err 14 s.N := by
  have hp := (err_pos _ _).trans_le ht
  apply le_trans _ (small_price hM (price_pos r hK hM) hL ha hs ht hb hb' hI)
  apply test_class s hw hK hM hL hp ht' (Nat.zero_lt_of_lt j.isLt) (D := D)
    (fun _ h => ⟨h.1,h.2.1 _ (ht.trans (le_mul_of_one_le_left hp.le
      (by linarith [width_large r hK hM])))⟩)
  exact first_cover j hp ht' ha A hA (fun _ h => ⟨h.1,h.2.2⟩)

end TwoPoint.Uniform.Many
