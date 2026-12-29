import TwoPoint.FrameCode

/-! Cardinality of the lattice codes. The constant depends on the
spread cutoff c, independently of the lattice tolerance a. -/
noncomputable section
open Real Finset
namespace TwoPoint
variable {n r : ℕ} {a c t : ℝ} {I : Finset (Fin n)}

def gridFactor (c : ℝ) := 3 + exp 1*(2*(1/c+6))

theorem gridFactor_bound (hc : 0 < c) : 3 ≤ gridFactor c := by
  unfold gridFactor
  exact le_add_of_nonneg_right (by positivity)

theorem gridFactor_pos (hc : 0 < c) : 0 < gridFactor c :=
  lt_of_lt_of_le (by norm_num) (gridFactor_bound hc)

theorem grid_card (k : ℕ) (hc : 0 < c) (ha : 0 < a) (ht : 0 < t) (htc : t*c ≤ a) :
    ((latticeBall (Fin k) (6*a/t)).card:ℝ) ≤ (gridFactor c/t*a)^k := by
  have h := latticeBall_card (Fin k) (show 0 < 6*a/t by positivity)
  rw [Fintype.card_fin] at h
  apply h.trans
  apply pow_le_pow_left₀ (by positivity)
  unfold gridFactor
  field_simp
  linarith [mul_le_mul_of_nonneg_right htc (exp_pos 1).le,mul_pos ha hc]

abbrev GridCode (j : Fin r) (I : Finset (Fin n)) (a t : ℝ)
    (A : Finset ℝ) (Y : Finset (Vec Iᶜ.card)) (Z : Finset (Vec n)) :=
  ↥(latticeBall (Fin I.card) (6*a/t)) × ↥A × ↥Y × (↥(others j) → ↥Z)

theorem code_size (hc : 0 < c) (ha : 0 < a) (ht : 0 < t) (ht' : t ≤ 1) (htc : t*c ≤ a)
    (j : Fin r) {A : Finset ℝ} {Y : Finset (Vec Iᶜ.card)} {Z : Finset (Vec n)}
    (hA : (A.card:ℝ) ≤ 1+2*1/t) (hY : (Y.card:ℝ) ≤ (1+2*1/t)^Iᶜ.card)
    (hZ : (Z.card:ℝ) ≤ (1+2*1/t)^n) :
    (Fintype.card (GridCode j I a t A Y Z):ℝ) ≤ (gridFactor c/t)^(r*n+1)*a^I.card := by
  let D := gridFactor c/t
  have hp := gridFactor_pos hc
  have hd : 1+2*1/t ≤ D := by
    unfold D
    field_simp
    linarith [gridFactor_bound hc]
  have hg := grid_card I.card hc ha ht htc
  have h₁ := hA.trans hd
  have h₂ := hY.trans (pow_le_pow_left₀ (by positivity) hd _)
  have h₃ := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) Z.card)
    (hZ.trans (pow_le_pow_left₀ (by positivity) hd _)) (others j).card
  have hD : 0 < D := by unfold D; positivity
  simp only [GridCode,Fintype.card_prod,Fintype.card_fun,Fintype.card_coe,Nat.cast_mul,Nat.cast_pow]
  apply (mul_le_mul hg (mul_le_mul h₁ (mul_le_mul h₂ h₃ (by positivity) (by positivity))
    (by positivity) hD.le) (by positivity) (by positivity)).trans
  have he : I.card + Iᶜ.card + n*(others j).card = r*n := by
    have hh : I.card + Iᶜ.card = n := by simp
    have hj : (others j).card+1 = r := (card_erase_add_one (mem_univ j)).trans (by simp)
    rw [hh]
    nlinarith [congrArg (fun k => k*n) hj]
  change (D*a)^I.card * (D * (D^Iᶜ.card * (D^n)^(others j).card)) ≤ D^(r*n+1)*a^I.card
  rw [← he,pow_succ,pow_add,pow_add,pow_mul,mul_pow]
  exact le_of_eq (by ring)
end TwoPoint
