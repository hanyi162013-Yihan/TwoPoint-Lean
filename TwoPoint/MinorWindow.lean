import TwoPoint.ColumnSetup

/-! Changing dimension without changing the physical location. -/
noncomputable section
open Real MeasureTheory Filter
namespace TwoPoint
variable {B K L c d n m x y : ℝ}

theorem lower_dimension_err (hc : 0 < c) (h : m+1 = n) (hm : 1 ≤ m) :
    err c m ≤ err (c/2) n :=
  exp_le_exp.mpr (by nlinarith)

theorem comparable_roots (hm : 1 ≤ m) (hn : m+1 = n) : √n/√m ≤ 2 := by
  have hp : 0 < m := by linarith
  rw [div_le_iff₀ (sqrt_pos.mpr hp)]
  apply sqrt_le_iff.mpr
  rw [mul_pow,sq_sqrt hp.le]
  exact ⟨by positivity,by linarith⟩

theorem shrink_window (hK : 0 < K) (_hm : 1 ≤ m) (hn : m+1 = n)
    (hL : K/(L-K) ≤ m) (hlt : K < L) (hx : |√n*x| ≤ K*n) : |√m*x| ≤ L*m := by
  have h' := (div_le_iff₀ (sub_pos.mpr hlt)).mp hL
  have hh : m ≤ n := by linarith
  rw [abs_mul,abs_of_nonneg (sqrt_nonneg _)] at hx ⊢
  exact ((mul_le_mul_of_nonneg_right (sqrt_le_sqrt hh) (abs_nonneg x)).trans hx).trans
    (by nlinarith)

theorem shrink_sep (hm : 1 ≤ m) (hn : m+1 = n) (hne : √n*x ≠ √n*y) :
    √m*x ≠ √m*y ∧ (sep (√m*x) (√m*y))⁻¹ ≤ 2*(sep (√n*x) (√n*y))⁻¹ := by
  have hp : 0 < m := by linarith
  have hu := sqrt_pos.mpr hp
  have hxy : x ≠ y := fun h => hne (congrArg (√n * ·) h)
  have hd : √m*x ≠ √m*y := (mul_right_injective₀ hu.ne').ne hxy
  refine ⟨hd,?_⟩
  have h : sep (√n*x) (√n*y) ≤ 2*sep (√m*x) (√m*y) := by
    unfold sep
    rw [← mul_sub,← mul_sub,abs_mul,abs_mul,abs_of_nonneg (sqrt_nonneg _),abs_of_pos hu,
      mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2)]
    apply le_min
    · exact (min_le_left _ _).trans (by norm_num)
    · rw [← mul_assoc]
      exact (min_le_right _ _).trans (mul_le_mul_of_nonneg_right
        ((div_le_iff₀ hu).mp (comparable_roots hm hn)) (abs_nonneg _))
  rw [← one_div,← div_eq_mul_inv,div_le_div_iff₀ (sep_pos hd) (sep_pos hne),one_mul]
  exact h

namespace Sample
variable (s : Sample B)

theorem smaller (hn : 2 ≤ s.N) :
    ∃ m : Sample B, m.n+1 = s.n ∧ m.law = s.law ∧ m.N+1 = s.N := by
  have h : 2 ≤ s.n := by exact_mod_cast hn
  refine ⟨⟨s.n-1,by omega,s.law⟩,Nat.sub_add_cancel s.pos,rfl,?_⟩
  change ((s.n-1 : ℕ):ℝ)+1 = _
  rw [Nat.cast_sub s.pos,Nat.cast_one,sub_add_cancel]
end Sample

theorem tested_mono {m : Sample B} {p p' z z' A A' : ℝ}
    (h : Tested m p z A) (hp : p' ≤ p) (hz : z ≤ z') (hA : A ≤ A') :
    Tested m p' z' A' := by
  obtain ⟨F,U,W,hF,hU,hu,hp',hw⟩ := h
  refine ⟨F,U,W,hF,hU,hu.trans hA,hp.trans hp',fun ω => ?_⟩
  obtain ⟨hu',hw',h₁,h₂⟩ := hw ω
  exact ⟨hu',hw',h₁.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hz (by positivity)) hu'),h₂⟩

theorem room_shift (B : ℝ) (p : Tolerances) :
    ∀ᶠ n : ℝ in atTop, frequencyRoom B p (n-1) :=
  by
    obtain ⟨M,hM⟩ := eventually_atTop.mp (room_eventually B p)
    filter_upwards [eventually_ge_atTop (M+1)] with n hn
    exact hM _ (by linarith)
end TwoPoint
