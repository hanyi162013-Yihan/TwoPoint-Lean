import TwoPoint.Residual

/-! Fixed coefficient estimate in Lemma 10.1. -/
noncomputable section
open Real MeasureTheory Finset
namespace TwoPoint
variable {B : ℝ}

theorem small_fraction {A b : ℝ} (ha : 0 < A) (hb : 0 < b) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/4 ∧ A^2 * √(2*δ) ≤ b^2/4 := by
  let x := b^2/4 / A^2
  have hx : 0 < x := by unfold x; positivity
  refine ⟨min (1/4) (x^2/2),by positivity,min_le_left _ _,?_⟩
  rw [mul_comm,← le_div_iff₀ (by positivity)]
  change √(2*min (1/4) (x^2/2)) ≤ x
  exact Real.sqrt_le_iff.mpr ⟨hx.le,by linarith [min_le_right (1/4:ℝ) (x^2/2)]⟩

namespace Sample
variable (s : Sample B) (I : Finset (Fin s.n))

theorem second_block_tail (w : Vec s.n) (a b : ℝ)
    (hi : 0 < I.card) (hy : 1/2 ≤ ‖cut Iᶜ w‖)
    (hx : (2*threshold B)^2 * ‖cut I w‖ ≤ (blockRate B)^2/4) :
    s.μ.real {ω | ‖residual (s.normalized ω) w a b‖ ≤
      (blockRate B)^2/4 * ((I.card:ℝ)/s.N)} ≤ 5*err (blockRate B) I.card := by
  let A := 2*threshold B
  let c := blockRate B
  let r := (I.card:ℝ)/s.N
  have hA : 0 < A := by unfold A threshold; positivity
  have hc : 0 < c := blockRate_pos B
  have hr : 0 < r := div_pos (by positivity) s.positive
  have hy' : 0 < ‖cut Iᶜ w‖ := by linarith
  let t := c*√r*‖cut Iᶜ w‖
  have ht : 0 < t := by unfold t; positivity
  let L := fun ω => ‖linearPart s.N (cut I w) (cut Iᶜ w) a (s.rect I ω)‖
  let O := {ω | A*√r < ‖s.diagOp I ω‖}
  let F := {ω | L ω ≤ t}
  let E := {ω | t ≤ L ω ∧ ‖s.leading I w a b ω‖ ≤ c*√r*t}
  have hs : {ω | ‖residual (s.normalized ω) w a b‖ ≤ c^2/4*r} ⊆ O ∪ (F ∪ E) := by
    intro ω hω
    by_cases ho : ω ∈ O
    · exact Or.inl ho
    right
    by_cases hf : ω ∈ F
    · exact Or.inl hf
    refine Or.inr ⟨le_of_not_ge (show ¬ L ω ≤ t from hf),?_⟩
    have hu : ‖s.diagOp I ω‖ ≤ A*√r := le_of_not_gt ho
    let T := s.diagOp I ω
    have hT : ∀ z, ‖T z‖ ≤ A*√r*‖z‖ := fun z =>
      (T.le_opNorm z).trans (mul_le_mul_of_nonneg_right hu (norm_nonneg z))
    have hq : ‖T (T (cut I w))‖ ≤ c^2/4*r := by
      apply (hT _).trans
      apply (mul_le_mul_of_nonneg_left (hT _) (by positivity)).trans
      rw [show A*√r*(A*√r*‖cut I w‖) = A^2*‖cut I w‖*(√r)^2 by ring,
        sq_sqrt hr.le]
      exact mul_le_mul_of_nonneg_right hx hr.le
    have hres := (cut_le I _).trans (show ‖residual (s.normalized ω) w a b‖ ≤ c^2/4*r from hω)
    rw [s.residual_eq] at hres
    have ht' : c^2*r/2 ≤ c*√r*t := by
      unfold t
      rw [← mul_assoc,← sq,mul_pow,sq_sqrt hr.le]
      linarith [mul_le_mul_of_nonneg_left hy (show 0 ≤ c^2*r by positivity)]
    have hh := norm_sub_le (s.leading I w a b ω + T (T (cut I w))) (T (T (cut I w)))
    rw [add_sub_cancel_right] at hh
    unfold T at hh hq
    linarith
  have h4 : c ≤ 4 := by unfold c blockRate; linarith [(smallConst_bounds B).2]
  have ho : s.μ.real O ≤ 2*err c I.card :=
    (s.lemma92 I (card_pos.mp hi)).trans (mul_le_mul_of_nonneg_left
      (err_mono h4 (by positivity)) (by norm_num))
  have hf : s.μ.real F ≤ err c I.card := s.first_block_tail I w a (norm_pos_iff.mp hy')
  have he : s.μ.real E ≤ 2*err c I.card := s.leading_tail I hi w a b ht
  apply (measureReal_mono hs (measure_ne_top _ _)).trans
  apply (measureReal_union_le _ _).trans
  apply (add_le_add ho ((measureReal_union_le _ _).trans (add_le_add hf he))).trans
  change _ ≤ 5*err c I.card
  exact le_of_eq (by ring)
end Sample

theorem fixed_residual (B : ℝ) :
    ∃ ρ : ℝ, 0 < ρ ∧ Bound B fun s p z => ∃ (w : Vec s.n) (a b : ℝ), ‖w‖ = 1 ∧
      p = s.μ.real {ω | ‖residual (s.normalized ω) w a b‖ ≤ ρ} ∧ z = 0 := by
  let A := 2*threshold B
  let c := blockRate B
  have hA : 0 < A := by unfold A threshold; positivity
  have hc : 0 < c := blockRate_pos B
  obtain ⟨δ,hd,hd',hx⟩ := small_fraction hA hc
  refine ⟨c^2/4*(δ/2),by positivity,?_⟩
  refine bound_large (C := 5) (c := c*(δ/2)) (by norm_num) (by positivity) ?_ ?_
  · rintro s _ _ ⟨_,_,_,_,rfl,rfl⟩
    exact ⟨measureReal_le_one,le_rfl⟩
  filter_upwards [Filter.eventually_ge_atTop (2/δ)] with n hn
  rintro s rfl _ _ ⟨w,a,b,hw,rfl,rfl⟩
  have hp := s.positive
  obtain ⟨k,hk,hk',hl,hu⟩ := light_scale (n := s.n) hd hd'
    (by rw [mul_comm]; exact (div_le_iff₀ hd).mp hn)
  obtain ⟨I,hI,hm⟩ := light_block hw s.pos hk'
  have hsmall : ‖cut I w‖^2 ≤ 2*δ := by
    rw [cut_sq]
    exact hm.trans ((div_le_iff₀ hp).mpr (by linarith))
  have hy : 1/2 ≤ ‖cut Iᶜ w‖ := by
    have h := cut_compl I w
    rw [hw] at h
    nlinarith [norm_nonneg (cut Iᶜ w)]
  have hx' : A^2*‖cut I w‖ ≤ c^2/4 :=
    (mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le hsmall) (sq_nonneg _)).trans hx
  have ht := s.second_block_tail I w a b (by omega) hy hx'
  rw [hI] at ht
  rw [zero_add]
  apply le_trans _ (ht.trans (mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (show -c*(k:ℝ) ≤ -(c*(δ/2))*s.N by nlinarith)) (by norm_num)))
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro ω hω
  exact le_trans hω (mul_le_mul_of_nonneg_left ((le_div_iff₀ hp).mpr
    (by linarith : δ/2*s.N ≤ k)) (by positivity : 0 ≤ c^2/4))
end TwoPoint
