import TwoPoint.SumGaussian
noncomputable section
open Real MeasureTheory Filter Finset
open scoped RealInnerProductSpace
namespace TwoPoint.Uniform.Fresnel
variable {B D c a b h U : ℝ} {m : Sample B} {W : m.Ω}
  {A S : Finset (Fin m.n)} {i : Fin m.n}
variable {g d r C L : ℝ} {q n : ℕ}

theorem projection_damping (hA : A.card ≤ q) (hr : 0 < r) (hC : 1 ≤ C)
    (H : ∀ S ⊆ A, Control m W S (fun _ => ((1:ℝ):ℂ)) r C (C*err r m.N))
    (hd : 0 < d) (w : Fin m.n → ℝ) :
    (∫ z, sumBell m W A d w z ∂m.law.twins m.n) ≤
      boxCost q C r*gaussianPrice d^q*((∏ i ∈ A, (1+|w i|)⁻¹)+err (resolution r q) m.N) := by
  let ε := err (resolution r q) m.N
  have he : 0 < ε := err_pos _ _
  have he' : ε ≤ 1 := err_le_one (resolution_pos hr q).le m.positive.le
  obtain ⟨S,u,hs,hu,hut,hw⟩ := clip (A := A) (t := fun i => gaussianWidth d (w i))
    (fun _ _ => width_nonneg _ _) he he'
  have hd' : 1 ≤ 2/ε := (one_le_div he).mpr (by linarith)
  have hs' := (card_le_card hs).trans hA
  have hv := boxCost_pos q (zero_lt_one.trans_le hC) r
  have hp := price_large hd
  have hi := sumBell_int m W A hd w
  rw [EntryLaw.twins,integral_prod_symm _ hi]
  apply le_trans (integral_mono hi.integral_prod_right (integrable_const
    (boxCost q C r*gaussianPrice d^q*((∏ i ∈ A, (1+|w i|)⁻¹)+ε))) ?_)
  · simp [ε]
  intro Y
  obtain ⟨hj,hb⟩ := (H S hs).bell_bound (f := fun _ => 1) hr hd' hu
    (fun i => -pick (m.basis W i) Y)
  apply (integral_mono_of_nonneg (Eventually.of_forall fun _ => (exp_pos _).le) hj
    (Eventually.of_forall fun X => by
      simp only [one_mul]; exact sumBell_le w u hd hs (fun i hi => ⟨(hu i hi).1,hut i hi⟩) X Y)).trans
  apply hb.trans
  have hh := box_cost m.positive.le hr hC hs'
  have hk := factor_one r
  have hk' := factor_one 1
  have hx := err_pos r m.N
  apply (mul_le_mul ((le_mul_of_one_le_left (by positivity)
    (one_le_exp_iff.mpr (Nat.cast_nonneg S.card))).trans hh) hw
    (prod_nonneg fun i hi => inv_nonneg.mpr (zero_le_one.trans (hu i hi).1)) hv.le).trans
  rw [mul_assoc, mul_add (gaussianPrice d^q)]
  exact mul_le_mul_of_nonneg_left (add_le_add (widths_bound hd w hA)
    (le_mul_of_one_le_left he.le (one_le_pow₀ hp))) hv.le

theorem equation34 (B : ℝ) (q : ℕ) :
    ∃ C a : ℝ, 1 ≤ C ∧ 0 < a ∧ ∃ E : (m : Sample B) → Set m.Ω,
      (∀ m : Sample B, m.μ.real (E m) ≤ C*err a m.N) ∧
      ∀ d : ℝ, 0 < d → ∃ D r : ℝ, 0 < D ∧ 0 < r ∧
        ∀ (m : Sample B) (W : m.Ω), W ∉ E m → ∀ A : Finset (Fin m.n), A.card ≤ q →
        ∀ w : Fin m.n → ℝ, (∫ z, sumBell m W A d w z ∂m.law.twins m.n) ≤
          D*((∏ i ∈ A, (1+|w i|)⁻¹)+err r m.N) := by
  obtain ⟨b,c,C,a,hb,hc,hC,ha,h⟩ := linear_minor B q
  choose E hE he using h
  refine ⟨C,a,hC,ha,E,hE,?_⟩
  intro d hd
  let r := speed b c a 1
  have hr : 0 < r := speed_pos hb hc ha zero_lt_one
  obtain ⟨D,hD,hw⟩ := weighted_control B 0
  have h₁ := boxCost_pos q (zero_lt_one.trans_le hD) r
  have h₂ := price_large hd
  refine ⟨boxCost q D r*gaussianPrice d^q,_,by positivity,resolution_pos hr q,?_⟩
  intro m W hW A hA w
  apply projection_damping hA hr hD _ hd
  intro S hs
  have hh := hw le_rfl hr (show ((2^0:ℕ):ℝ)*r ≤ speed b c a 1 by simp [r])
    (le_refl 0) (he m W hW S ((card_le_card hs).trans hA)) (by simp [damping_zero])
    (power_monomial (m := m) (v := 0) (by simp) 0)
  simpa [power] using hh
end TwoPoint.Uniform.Fresnel
