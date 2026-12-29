import TwoPoint.RegularFrame
import TwoPoint.Cut

/-! A deterministic row selection for Lemma 12.1. For each direction
we reserve rows of moderate norm with a large scalar projection. -/
noncomputable section
open Real Finset
open scoped RealInnerProductSpace
namespace TwoPoint
variable {n r d : ℕ} {δ η K : ℝ}

def FrameSpread (δ η : ℝ) (V : Fin n → Vec r) :=
  ∀ u : Vec r, ‖u‖ = 1 → ∀ S : Finset (Fin n), (S.card:ℝ) ≤ δ*n →
    η^2 ≤ ∑ i ∈ Sᶜ, ⟪V i,u⟫^2

def trimRows (D : Finset (Fin n)) (V : Fin n → Vec r) :=
  fun i => V (idx D i)

def rowCutoff (δ : ℝ) := √(4/δ)

theorem rowCutoff_pos (hδ : 0 < δ) : 0 < rowCutoff δ := by unfold rowCutoff; positivity

theorem direction_rows (hδ : 0 < δ) (hη : 0 < η) (hn : 0 < n) (hr : r ≤ 2)
    {V : Fin n → Vec r} (hV : IsFrame V) (h : FrameSpread δ η V)
    (u : Vec r) (hu : ‖u‖ = 1) :
    δ*n/2 ≤ ((univ.filter (fun i => ‖√(n:ℝ) • V i‖ ≤ rowCutoff δ ∧
      η/2 ≤ |⟪√(n:ℝ) • V i,u⟫|)).card:ℝ) := by
  let X := fun i => √(n:ℝ) • V i
  let T := univ.filter (fun i => rowCutoff δ < ‖X i‖)
  let R := univ.filter (fun i => ‖X i‖ ≤ rowCutoff δ ∧ η/2 ≤ |⟪X i,u⟫|)
  have hN : 0 < (n:ℝ) := by exact_mod_cast hn
  have hE : ∑ i, ‖X i‖^2 = (n:ℝ)*r := by
    simp only [X,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,sq_sqrt hN.le,← mul_sum]
    rw [← hV.energy_eq]
    rfl
  have ht : (T.card:ℝ) ≤ δ*n/2 := by
    have ht' : ∑ _i ∈ T, rowCutoff δ^2 ≤ ∑ i, ‖X i‖^2 :=
      (sum_le_sum (s := T) fun i hi => pow_le_pow_left₀ (rowCutoff_pos hδ).le
        (mem_filter.mp hi).2.le 2).trans (sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _)
    rw [hE,sum_const,nsmul_eq_mul,rowCutoff,sq_sqrt (by positivity),← mul_div_assoc,
      div_le_iff₀ hδ] at ht'
    have hr' : (r:ℝ) ≤ 2 := by exact_mod_cast hr
    linarith [mul_le_mul_of_nonneg_right hr' (mul_pos hN hδ).le]
  change δ*n/2 ≤ (R.card:ℝ)
  by_contra! hb
  have hs : ((T ∪ R).card:ℝ) ≤ δ*n := by
    have hh : ((T ∪ R).card:ℝ) ≤ (T.card:ℝ)+R.card := by exact_mod_cast card_union_le T R
    linarith
  have hh := mul_le_mul_of_nonneg_left (h u hu (T ∪ R) hs) hN.le
  rw [mul_sum] at hh
  have h₁ (i) (hi : i ∈ (T ∪ R)ᶜ) : (n:ℝ)*⟪V i,u⟫^2 ≤ (η/2)^2 := by
    have ht' : ‖X i‖ ≤ rowCutoff δ := le_of_not_gt fun ht' =>
      mem_compl.mp hi (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,ht'⟩))
    have hr' : |⟪X i,u⟫| < η/2 := lt_of_not_ge fun hr' =>
      mem_compl.mp hi (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,ht',hr'⟩))
    have ha := pow_le_pow_left₀ (abs_nonneg _) hr'.le 2
    rw [sq_abs,show X i = √(n:ℝ) • V i by rfl,real_inner_smul_left,mul_pow,sq_sqrt hN.le] at ha
    exact ha
  have h₂ := hh.trans ((sum_le_sum h₁).trans (sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _))
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h₂
  linarith [mul_pos hN (sq_pos_of_pos hη)]

theorem row_transfer {x u v : Vec r} (hK : 0 < K) (hx : ‖x‖ ≤ K)
    (hu : η/2 ≤ |⟪x,u⟫|) (hv : ‖v-u‖ ≤ η/(4*K)) :
    η/4 ≤ |⟪x,v⟫| := by
  have h₁ := (abs_real_inner_le_norm x (v-u)).trans
    (mul_le_mul hx hv (norm_nonneg _) hK.le)
  rw [inner_sub_right,show K*(η/(4*K)) = η/4 by field_simp,abs_sub_comm] at h₁
  linarith [abs_sub_abs_le_abs_sub ⟪x,u⟫ ⟪x,v⟫]
end TwoPoint
