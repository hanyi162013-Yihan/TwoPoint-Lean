import TwoPoint.BoxCost
/-! Real monomials of one projection. Choosing the power zero gives
the probability estimate with arbitrary centers. -/
noncomputable section
open Real MeasureTheory Filter Finset
open scoped RealInnerProductSpace
namespace TwoPoint.Uniform.Fresnel
variable {B D c a b h U : ℝ} {p : ℕ} {z : ℂ} {m : Sample B} {W : m.Ω}
  {F : Col m.n → ℂ} {A S : Finset (Fin m.n)} {i : Fin m.n}
variable {T : Operator m.n} {g d r C L : ℝ}
variable {q k P : ℕ}

def power {n : ℕ} (v : Vec n) (k : ℕ) (X : Col n) := (pick v X)^k

theorem power_monomial {v : Vec m.n} (hv : ‖v‖ ≤ 1) (k : ℕ) :
    Monomial (carrier (0 : Operator m.n)) k (fun X => (power v k X:ℂ)) := by
  induction k with
  | zero =>
    convert Monomial.base (F := carrier (0 : Operator m.n)) using 1
    ext X
    simp [power,carrier,wave,phase]
  | succ k ih =>
    convert ih.step hv using 1
    ext X
    simp [power,times,pow_succ,mul_comm]

def powerRate (b c a : ℝ) (P : ℕ) := speed b c a 1/((2^P:ℕ):ℝ)
theorem powerRate_pos (hb : 0 < b) (hc : 0 < c) (ha : 0 < a) (P : ℕ) :
    0 < powerRate b c a P :=
  div_pos (speed_pos hb hc ha zero_lt_one) (by positivity)

theorem power_box (B : ℝ) (q P : ℕ) (hb : 0 < b) (hc : 0 < c) (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ m : Sample B, ∀ W, LinearMinor m W q b c a →
    ∀ A : Finset (Fin m.n), A.card ≤ q → ∀ y t, (∀ i ∈ A, 0 ≤ t i) →
    ∀ v : Vec m.n, ‖v‖ ≤ 1 → ∀ k : ℕ, 2*k ≤ P →
      Integrable (power v (2*k)) (m.law.cols m.n) ∧
      (∫ X in projBox m W A y t, power v (2*k) X ∂m.law.cols m.n) ≤
        C*(widths A t+err (resolution (powerRate b c a P) q) m.N) := by
  let r := powerRate b c a P
  have hr : 0 < r := powerRate_pos hb hc ha P
  obtain ⟨C,hC,h⟩ := weighted_control B P
  refine ⟨boxCost q C r,boxCost_pos q (by linarith) r,?_⟩
  intro m W hW A hA y t ht v hv k hk
  have hm := power_monomial (m := m) hv (2*k)
  have hi : Integrable (power v (2*k)) (m.law.cols m.n) := by
    simpa using (hm.moment_bound (carrier_unit _) m.law).1.re
  refine ⟨hi,box_control hA hr hC hi (fun X => ?_) ?_ y t ht⟩
  · rw [power,pow_mul]
    exact pow_nonneg (sq_nonneg _) _
  intro S hs
  have h₁ := h hk hr (show ((2^P:ℕ):ℝ)*r ≤ speed b c a 1 from
    (mul_div_cancel₀ _ (show ((2^P:ℕ):ℝ) ≠ 0 by positivity)).le)
    (le_refl 0) (hW S ((card_le_card hs).trans hA)) (by simp [damping_zero]) hm
  simpa only [mul_zero,exp_zero,mul_one] using h₁
end TwoPoint.Uniform.Fresnel
