import TwoPoint.FixedLarge
import TwoPoint.FrameCode
/-! The first column is approximated on a prescribed set of coordinates.
The centers for this part can be any finite set. -/
noncomputable section
open Real Finset
namespace TwoPoint.Uniform.Many
variable {n r : ℕ} {t R a : ℝ}

private theorem close_pair {k : ℕ} {x y z : Vec k} {b : ℝ} (h₁ : ‖x-z‖ ≤ b) (h₂ : ‖y-z‖ ≤ b) :
    ‖x-y‖^2 ≤ (2*b)^2 := by
  apply pow_le_pow_left₀ (norm_nonneg _)
  rw [norm_sub_rev] at h₂
  linarith [norm_sub_le_norm_sub_add_norm_sub x z y]

set_option maxHeartbeats 400000 in
theorem code_diameter {I : Finset (Fin n)} {j : Fin r} {x : Vec I.card} {y : Vec Iᶜ.card}
    {Z : ↥(others j) → Vec n} {V W : Fin n → Vec r}
    (hv : CodeFits I j t x y Z V) (hw : CodeFits I j t x y Z W) :
    energy (V-W) ≤ (8*(factor r*t))^2 := by
  have h₁ := close_pair hv.1 hw.1
  have h₂ := close_pair hv.2.1 hw.2.1
  rw [← map_sub] at h₁ h₂
  have hh : ‖frameColumn (V-W) j‖^2 ≤ 40*t^2 := by
    rw [frameColumn_sub]
    linarith only [h₁,h₂,cut_compl I (frameColumn V j-frameColumn W j)]
  have ho : ∑ k ∈ others j, ‖frameColumn (V-W) k‖^2 ≤ ∑ _k ∈ others j, (2*t)^2 :=
    sum_le_sum fun k hk => by
      rw [frameColumn_sub]
      exact close_pair (hv.2.2 ⟨k,hk⟩) (hw.2.2 ⟨k,hk⟩)
  rw [sum_const,nsmul_eq_mul] at ho
  have hc : ((others j).card:ℝ) ≤ (factor r)^2 :=
    (show ((others j).card:ℝ) ≤ r by exact_mod_cast
      ((card_le_univ (others j)).trans_eq (Fintype.card_fin r))).trans (rank_square r)
  rw [← frameColumn_energy,energy,← sum_erase_add _ _ (mem_univ j)]
  change (∑ k ∈ others j, ‖frameColumn (V-W) k‖^2) + ‖frameColumn (V-W) j‖^2 ≤ _
  linarith only [hh,ho,mul_le_mul_of_nonneg_right hc (sq_nonneg (2*t)),sq_nonneg t,
    mul_le_mul_of_nonneg_right (one_le_pow₀ (factor_one r) (n := 2)) (sq_nonneg t)]
abbrev FirstCode (j : Fin r) (I : Finset (Fin n)) (A : Finset (Vec I.card))
    (Y : Finset (Vec Iᶜ.card)) (Z : Finset (Vec n)) :=
  ↥A × ↥Y × (↥(others j) → ↥Z)

theorem first_count {I : Finset (Fin n)} (j : Fin r) (ha : 0 < a) (hR : 0 < R)
    {A : Finset (Vec I.card)} {Y : Finset (Vec Iᶜ.card)} {Z : Finset (Vec n)}
    (hA : (A.card:ℝ) ≤ (R*a)^I.card) (hY : (Y.card:ℝ) ≤ R^Iᶜ.card)
    (hZ : (Z.card:ℝ) ≤ R^n) :
    (Fintype.card (FirstCode j I A Y Z):ℝ) ≤ R^(r*n)*a^I.card := by
  have he : I.card + Iᶜ.card + n*(others j).card = r*n := by
    have hh : I.card + Iᶜ.card = n := by simp
    have hj : (others j).card+1 = r := (card_erase_add_one (mem_univ j)).trans (by simp)
    rw [hh]
    nlinarith [congrArg (fun k => k*n) hj]
  simp only [FirstCode,Fintype.card_prod,Fintype.card_fun,Fintype.card_coe,Nat.cast_mul,Nat.cast_pow]
  have hz := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) Z.card) hZ (others j).card
  apply (mul_le_mul hA (mul_le_mul hY hz (by positivity) (by positivity)) (by positivity)
    (by positivity)).trans
  rw [← he,pow_add,pow_add,pow_mul,mul_pow]
  exact le_of_eq (by ring)

def codeBase (r : ℕ) := 1+2*factor r
theorem code_one (r : ℕ) : 1 ≤ codeBase r :=
  le_add_of_nonneg_right (mul_nonneg (by norm_num) (factor_pos _).le)

theorem first_cover {I : Finset (Fin n)} (j : Fin r)
    (ht : 0 < t) (ht' : t ≤ 1) (ha : 0 < a)
    (A : Finset (Vec I.card)) (hA : (A.card:ℝ) ≤ (codeBase r/t*a)^I.card)
    {S : Set (Fin n → Vec r)} (hs : ∀ V ∈ S, IsFrame V ∧
      ∃ x ∈ A, ‖cut I (frameColumn V j)-x‖ ≤ 3*(t/factor r)) :
    FrameNet S t ((codeBase r/t)^(r*n)*a^I.card) := by
  have hf := factor_pos r
  have hu : 0 < t/factor r := by positivity
  have hd := zero_lt_one.trans_le (code_one r)
  have hh : 1+2*1/(t/factor r) ≤ codeBase r/t := by
    unfold codeBase
    field_simp
    linarith
  obtain ⟨Y,hY,hy⟩ := ball_cover zero_lt_one hu Iᶜ.card
  obtain ⟨Z,hZ,hz⟩ := ball_cover zero_lt_one hu n
  let P := fun p : FirstCode j I A Y Z =>
    CodeFits I j (t/factor r) p.1.val p.2.1.val (fun k => (p.2.2 k).val)
  apply net_by_code (first_count j ha (by positivity) hA
    (hY.trans (pow_le_pow_left₀ (by positivity) hh _))
    (hZ.trans (pow_le_pow_left₀ (by positivity) hh _))) P
  · intro V hV
    obtain ⟨hF,x,hx,hx'⟩ := hs V hV
    obtain ⟨y,hy',hy''⟩ := hy (cut Iᶜ (frameColumn V j))
      ((cut_le _ _).trans (hF.column_norm j).le)
    choose z hz' hz'' using fun k : ↥(others j) => hz _ (hF.column_norm k.val).le
    exact ⟨(⟨x,hx⟩,⟨y,hy'⟩,fun k => ⟨z k,hz' k⟩),hx',hy'',hz''⟩
  intro i V W hV hW
  simpa only [mul_div_cancel₀ _ hf.ne'] using code_diameter hV hW
end TwoPoint.Uniform.Many
