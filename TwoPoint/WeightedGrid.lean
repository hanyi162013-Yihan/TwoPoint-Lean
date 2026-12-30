import TwoPoint.WeightedRound
/-! Counting rescaled lattice points. The rank, proportion and weight
bounds are fixed. The radius is chosen after the frame discount. -/
noncomputable section
open Real Finset MeasureTheory Filter
namespace TwoPoint.Uniform.Many
variable {n r : ℕ} {B δ η K M γ a b t L W : ℝ}
variable {l h c R Q F : ℝ} {I : Finset (Fin n)} {d : Fin n → ℝ} {v : Vec n}

def radius (L γ : ℝ) := (2*L+1)/√γ
def mesh (r : ℕ) (l : ℝ) := factor r*(1+1/l)
def points (d : Fin n → ℝ) (L γ Q : ℝ) (I : Finset (Fin n)) :=
  (latticeBall (Fin I.card) (radius L γ*Q)).image
    (fun z => (Q*√(n:ℝ))⁻¹ • undo I d z)

theorem radius_pos (hL : 0 < L) (hg : 0 < γ) : 0 < radius L γ := by
  unfold radius
  positivity

theorem mesh_one (r : ℕ) (hl : 0 < l) : 1 ≤ mesh r l :=
  one_le_mul_of_one_le_of_one_le (factor_one _) (le_add_of_nonneg_right (by positivity))

theorem in_ball (hL : 0 < L) (hg : 0 < γ) (hI : γ*n ≤ I.card) {z : Fin I.card → ℤ}
    (hz : ‖integerVector z‖ ≤ (2*L+1)*(Q*√(n:ℝ))) :
    z ∈ latticeBall (Fin I.card) (radius L γ*Q) := by
  rw [mem_latticeBall,Fintype.card_fin]
  change ∑ i, (integerVector z i)^2 ≤ _
  rw [coord_energy]
  apply (pow_le_pow_left₀ (norm_nonneg _) hz 2).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right hI (sq_nonneg _))
  rw [radius,mul_pow,mul_pow,mul_pow,div_pow,sq_sqrt hg.le,sq_sqrt (Nat.cast_nonneg n)]
  exact le_of_eq (by field_simp)

def Fine (r : ℕ) (l L γ a c h : ℝ) :=
  0 < h ∧ 2*mesh r l*h ≤ c ∧ 2*exp 1*(2/c+radius L γ)*mesh r l*h ≤ a

theorem fine_exists (r : ℕ) (hl : 0 < l) (hL : 0 < L) (hg : 0 < γ) (ha : 0 < a)
    (hc : 0 < c) : ∃ h, Fine r l L γ a c h := by
  have hm := zero_lt_one.trans_le (mesh_one r hl)
  have hp := radius_pos hL hg
  let D := 2*exp 1*(2/c+radius L γ)*mesh r l
  have hd : 0 < D := by unfold D; positivity
  let h := min (c/(2*mesh r l)) (a/D)
  exact ⟨h,by unfold h; positivity,(le_div_iff₀' (by positivity)).mp (min_le_left _ _),
    (le_div_iff₀' hd).mp (min_le_right _ _)⟩

theorem Fine.count (hf : Fine r l L γ a c h) (hl : 0 < l) (hL : 0 < L)
    (hg : 0 < γ) (ha : 0 < a) (hc : 0 < c) (I : Finset (Fin n)) (d : Fin n → ℝ)
    {q : ℝ} (hq : 0 < q) (hq' : c/2 ≤ q*h) :
    ((points d L γ (q*h) I).card:ℝ) ≤ (codeBase r/(mesh r l/q)*a)^I.card := by
  have hm := zero_lt_one.trans_le (mesh_one r hl)
  have hp := radius_pos hL hg
  have hh := hf.1
  unfold points
  apply le_trans (Nat.cast_le.mpr card_image_le)
  apply le_trans (latticeBall_card (Fin I.card) (by positivity))
  rw [Fintype.card_fin]
  apply pow_le_pow_left₀ (by positivity)
  have hi : 1 ≤ 2/c*(q*h) := by rw [div_mul_eq_mul_div,le_div_iff₀ hc]; linarith
  apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (add_le_add_left hi (radius L γ*(q*h))) (by norm_num : (0:ℝ) ≤ 2)) (exp_pos _).le)
  rw [div_div_eq_mul_div,div_mul_eq_mul_div (codeBase r*q),le_div_iff₀ hm]
  have hh' := mul_le_mul_of_nonneg_left hf.2.2 hq.le
  linarith [mul_le_mul_of_nonneg_right (code_one r) (by positivity : 0 ≤ q*a)]

end TwoPoint.Uniform.Many
