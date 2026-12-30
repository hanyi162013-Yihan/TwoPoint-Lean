import TwoPoint.WeightedProfile
/-! With no quadratic component the same event controls every selected
eigenbasis projection, without having to choose resolvent parameters. -/
noncomputable section
open Real MeasureTheory Filter Finset
open scoped RealInnerProductSpace
namespace TwoPoint.Uniform.Fresnel
variable {B D c a b h U : ℝ} {p : ℕ} {z : ℂ} {m : Sample B} {W : m.Ω}
  {F : Col m.n → ℂ} {A S : Finset (Fin m.n)} {i : Fin m.n}
variable {T : Operator m.n} {g d r C L : ℝ}
variable {q n : ℕ}

def LinearMinor (m : Sample B) (W : m.Ω) (q : ℕ) (b c a : ℝ) :=
  ∀ A : Finset (Fin m.n), A.card ≤ q → Joint m W A 0 b c a

theorem linear_minor (B : ℝ) (q : ℕ) :
    ∃ b c C a : ℝ, 0 < b ∧ 0 < c ∧ 1 ≤ C ∧ 0 < a ∧
    ∀ m : Sample B, ∃ E : Set m.Ω, m.μ.real E ≤ C*err a m.N ∧
      ∀ W ∉ E, LinearMinor m W q b c a := by
  have ht : 0 ≤ 2*threshold B := by unfold threshold; positivity
  have hs := (smallConst_bounds B).1
  obtain ⟨b,c,C,a,hb,hc,hC,ha,h⟩ := uniform_robust (weighted_restriction B q ht
    (by positivity) zero_lt_one (by unfold upperScale; positivity))
  refine ⟨b/2,c,C+2,min a 4,by positivity,hc,by linarith,by positivity,?_⟩
  intro m
  obtain ⟨E,hE,he⟩ := h m
  refine ⟨E ∪ {W | 2*threshold B*√m.N < ‖m.op W‖},?_,?_⟩
  · apply (measureReal_union_le _ _).trans
    rw [add_mul]
    exact add_le_add (hE.trans (mul_le_mul_of_nonneg_left
      (err_mono (min_le_left _ _) m.positive.le) (by linarith)))
      ((op_tail m).trans (mul_le_mul_of_nonneg_left
        (err_mono (min_le_right _ _) m.positive.le) (by norm_num)))
  intro W hW A hA v hv hn u R hu
  have ho : ‖m.op W‖ ≤ 2*threshold B*√m.N := le_of_not_gt fun h => hW (Or.inr h)
  have hd : Accessible m W (2*threshold B) q b 0 v := by
    intro w _
    simp only [LinearMap.zero_apply,zero_add]
    exact ⟨subset_closure (short_mono ht hA (support_span m W ho hv w)),
      hn.trans_lt (exp_lt_exp.mpr (by nlinarith [mul_pos hb m.positive]))⟩
  apply (he W (fun h => hW (Or.inl h)) 0 v (by simp) rfl hd u R hu).trans
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (err_mono (min_le_left _ _) m.positive.le) (by norm_num))) (sqrt_nonneg _)

theorem damping_zero (ν : EntryLaw B) (n : ℕ) (c : ℝ) :
    sumDamping ν (0 : Operator n) c = 1 := by
  simp [sumDamping,probReal_univ]

end TwoPoint.Uniform.Fresnel
