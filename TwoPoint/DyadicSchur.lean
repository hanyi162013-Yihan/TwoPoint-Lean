import TwoPoint.FrequencyEllipses
/-! Integrating the decay from Proposition 4.2. The dyadic cutoff
is shared by all centers and minors at a given dimension. -/
noncomputable section
open Real MeasureTheory Set Filter
namespace TwoPoint.Uniform
variable {B A d C N R x y h r : ℝ} {m : Sample B} {W : m.Ω} {J : ℕ}

def FourierBox (R r : ℝ) := phaseBand (price R*r) ×ˢ phaseBand (price R*r)

def OffEllipses (S : Selection m W N x y) (J : ℕ) (A d C R r : ℝ)
    (f : ℝ × ℝ → ℝ) :=
  (∀ θ ∈ FourierBox R r, f θ ≤ C/S.P+C*r^2) ∧
  ∀ j : ℕ, 1 ≤ j → j ≤ J → ∀ θ ∈ FourierBox R r, θ ∉ S.exceptionalSet A d (2^j) →
    f θ ≤ C/S.P*((1/2:ℝ)^60)^j+C*r^2

def fourierCost (A d C : ℝ) := max C (Selection.areaConstant A d*C*2^20)

theorem dyadic_shells (S : Selection m W N x y) {f : ℝ × ℝ → ℝ}
    (ha : 0 < A) (hd : 0 < d) (hc : 1 ≤ C)
    (hJ : ((1/2:ℝ)^60)^J ≤ r^2) (H : OffEllipses S J A d C R r f) :
    Nonempty (DecayShells volume (FourierBox R r) f
      (fourierCost A d C*kStar m N x y W^(20:ℕ)) (fourierCost A d C*r^2)) := by
  have hC := zero_lt_one.trans_le hc
  have hP := zero_lt_one.trans_le S.P_one
  have hk : 0 < kStar m N x y W := lt_of_lt_of_le (by norm_num) (kStar_bounds m N x y W).1
  have ht := Selection.area_pos ha hd
  have hE := mul_le_mul_of_nonneg_right (show C ≤ fourierCost A d C from le_max_left _ _)
    (sq_nonneg r)
  refine ⟨⟨J,2^20,(1/2)^60,Selection.areaConstant A d*S.P*kStar m N x y W^(20:ℕ),
    C/S.P,(fun j => S.exceptionalSet A d (2^j)),by norm_num,by positivity,by norm_num,
    by positivity,by positivity,?_,?_,?_,?_,?_⟩⟩
  · apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (show 0 ≤ kStar m N x y W^(20:ℕ) by positivity))
    exact le_of_eq (by field_simp)
  · exact (mul_le_mul (div_le_self hC.le S.P_one) hJ (by positivity) hC.le).trans hE
  · exact fun θ hθ => (H.1 θ hθ).trans (add_le_add le_rfl hE)
  · intro j _
    rw [← pow_mul, Nat.mul_comm 20 j,pow_mul]
    exact S.area hd (by positivity)
  intro j hj θ hθ hn
  cases j with
  | zero => simpa only [pow_zero,mul_one] using (H.1 θ hθ).trans (add_le_add le_rfl hE)
  | succ j => exact (H.2 _ (by omega) hj θ hθ hn).trans (add_le_add le_rfl hE)

def DecayInput (B : ℝ) := ∀ K R : ℝ, 1 ≤ K → 1 ≤ R →
  ∃ α C A d : ℝ, 0 < α ∧ 1 ≤ C ∧ 0 < A ∧ 0 < d ∧
  ∀ᶠ N : ℝ in atTop, ∃ J : ℕ, ((1/2:ℝ)^60)^J ≤ (err (4*α) N)^2 ∧
  ∀ m : Sample B, m.N+1 = N → ∃ E : Set m.Ω,
    m.μ.real E ≤ C*(err (4*α) N)^2 ∧ ∀ W ∉ E, ∀ x y : ℝ, |x| ≤ K*N → |y| ≤ K*N →
    away m W N x (err α N) → away m W N y (err α N) →
    ∃ (S : Selection m W N x y) (ν : Measure (Col m.n)), IsFiniteMeasure ν ∧
      (∀ U, (m.law.cols m.n).real (gramRegion m W N R x y ∩ U) ≤ ν.real U) ∧
      OffEllipses S J A d C R (err (4*α) N) (char2 ν (Q m W N x) (Q m W N y))

theorem fourier_of_decay (H : DecayInput B) : FourierInput B := by
  intro K R hK hR
  obtain ⟨α,C,A,d,hα,hC,hA,hd,h⟩ := H K R hK hR
  have hL : C ≤ fourierCost A d C := le_max_left _ _
  refine ⟨α,_,hα,hC.trans hL,?_⟩
  filter_upwards [h] with N hN
  obtain ⟨J,hJ,g⟩ := hN
  intro m hm
  obtain ⟨E,hE,H⟩ := g m hm
  refine ⟨E,hE.trans (mul_le_mul_of_nonneg_right hL (sq_nonneg _)),?_⟩
  intro W hw x y hx hy h₁ h₂
  obtain ⟨S,ν,hν,hu,hf⟩ := H W hw x y hx hy h₁ h₂
  exact ⟨ν,hν,hu,dyadic_shells S hA hd hC hJ hf⟩

theorem windows_of_decay (H : DecayInput B) : DisjointWindows B :=
  windows_of_regular (regular_values_of_fourier (fourier_of_decay H))

theorem factorial_of_decay (H : DecayInput B) : Nonempty (FactorialBound B) :=
  factorial_of_windows (windows_of_decay H)
end TwoPoint.Uniform
