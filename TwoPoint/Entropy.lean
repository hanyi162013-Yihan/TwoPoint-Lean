import TwoPoint.Errors

/-! Absorb a binomial number of nets into an exponential probability.
The binomial theorem avoids a separate asymptotic estimate for factorials. -/
noncomputable section
open Real Finset
namespace TwoPoint

theorem choose_cost {D c : ℝ} (hd : 0 < D) (hc : 0 < c) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/2 ∧ ∀ n k : ℕ, (k:ℝ) ≤ δ*n →
      (n.choose k:ℝ)*D^k*err c n ≤ err (c/2) n := by
  let t := c/4
  have ht : 0 < t := by unfold t; positivity
  let A := D/t
  have ha : 0 < A := by unfold A; positivity
  let δ := min (1/2) (t/A)
  have hδ : 0 < δ := by unfold δ; positivity
  have hδ' : δ ≤ 1/2 := min_le_left _ _
  refine ⟨δ,hδ,hδ',?_⟩
  intro n k hk
  have hn := Nat.cast_nonneg (α := ℝ) n
  have hk' : k ≤ n := by exact_mod_cast (show (k:ℝ) ≤ n by nlinarith)
  have hb : (n.choose k:ℝ)*t^k ≤ exp ((n:ℝ)*t) := by
    apply le_trans _ (show (t+1)^n ≤ _ by
      rw [exp_nat_mul]; exact pow_le_pow_left₀ (by positivity) (add_one_le_exp _) _)
    rw [add_pow,mul_comm]
    simpa only [one_pow,mul_one] using single_le_sum
      (f := fun m => t^m*1^(n-m)*(n.choose m:ℝ))
      (fun _ _ => by positivity) (mem_range.mpr (Nat.lt_succ_of_le hk'))
  have hu : A^k ≤ exp ((n:ℝ)*t) := by
    have he : δ*A ≤ t := (le_div_iff₀ ha).mp (min_le_right _ _)
    apply (pow_le_pow_left₀ ha.le (show A ≤ exp A by linarith [add_one_le_exp A]) k).trans
    rw [← exp_nat_mul]
    exact exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_right hk ha.le,
      mul_le_mul_of_nonneg_right he hn])
  rw [show D=t*A by unfold A; field_simp,mul_pow,← mul_assoc]
  apply (mul_le_mul_of_nonneg_right (mul_le_mul hb hu (by positivity)
    (exp_pos _).le) (err_pos c n).le).trans
  unfold err t
  rw [← exp_add,← exp_add]
  exact le_of_eq (by congr 1; ring)

end TwoPoint
