import TwoPoint.WeightedScale

/-! At small scales discard the large coordinates. The zero code controls
the mass on every set of the remaining size at once. -/
noncomputable section
open Real Finset MeasureTheory Filter
namespace TwoPoint.Uniform.Many
variable {n r : ℕ} {B δ η K M γ a b t L W : ℝ}
variable {l h c R Q F : ℝ} {I : Finset (Fin n)} {d : Fin n → ℝ} {v : Vec n}
variable {p : ℝ}

def localScale (p L : ℝ) := √p/(4*L)

theorem localScale_pos (hp : 0 < p) (hL : 0 < L) : 0 < localScale p L := by
  unfold localScale
  positivity

theorem local_cost (hn : 0 < n) (hl : 0 < l) (hL : 0 < L) (hp : 0 < p)
    (hI : p*n ≤ I.card) (hd : ∀ i ∈ I, l ≤ d i ∧ d i ≤ L)
    (hv : ‖v‖ = 1) (ht : 0 < t)
    (hm : ∀ J : Finset (Fin n), p/2*n ≤ J.card → t ≤ ‖cut J v‖)
    (hr : 0 ≤ R) (hR : R ≤ localScale p L*√(n:ℝ)) :
    (l*t)^2*R^2 ≤ latticeCost I d (R • v) := by
  obtain ⟨T,hT,hu⟩ := large_coords hn hp hv
  have hn' : 0 < (n:ℝ) := by positivity
  have hj : p/2*n ≤ (↑(I \ T).card:ℝ) := by
    have hh : (I.card:ℝ) ≤ ((I \ T).card:ℝ)+T.card := by
      exact_mod_cast (show I.card ≤ (I \ T).card+T.card by
        rw [card_sdiff]
        have := card_le_card (inter_subset_left (s₁ := T) (s₂ := I))
        omega)
    linarith
  have he := pow_le_pow_left₀ ht.le (hm _ hj) 2
  rw [cut_sq] at he
  rw [mul_pow,mul_right_comm]
  apply le_trans (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ l^2*R^2))
  rw [mul_sum,latticeCost]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (show I \ T ⊆ I from sdiff_subset) (fun _ _ _ => sq_nonneg _))
  apply sum_le_sum
  intro i hi
  obtain ⟨hi',hi''⟩ := mem_sdiff.mp hi
  obtain ⟨hi₁,hi₂⟩ := hd i hi'
  change l^2*R^2*(v i)^2 ≤ tor (d i*(R*v i))^2
  have hd' := hl.le.trans hi₁
  have hsmall : |d i*(R*v i)| ≤ 1/2 := by
    apply le_of_sq_le_sq _ (by norm_num)
    rw [sq_abs,mul_pow,mul_pow]
    apply (mul_le_mul (pow_le_pow_left₀ hd' hi₂ 2)
      (mul_le_mul (pow_le_pow_left₀ hr hR 2) (hu i hi'') (sq_nonneg _) (sq_nonneg _))
      (by positivity) (sq_nonneg _)).trans
    rw [localScale,mul_pow,div_pow,sq_sqrt hp.le,sq_sqrt hn'.le]
    field_simp
    norm_num
  rw [tor_small hsmall,sq_abs,mul_pow,mul_pow,← mul_assoc]
  gcongr

end TwoPoint.Uniform.Many
