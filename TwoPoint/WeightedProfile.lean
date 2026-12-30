import TwoPoint.LinearProfile
/-! Uniform weighted estimates on any fixed number of selected
directions. Frequencies past the exponential cutoff are paid for by
the linear growth permitted in the error envelope. -/
noncomputable section
open Real MeasureTheory Filter Finset
open scoped RealInnerProductSpace
namespace TwoPoint.Uniform.Fresnel
variable {B D c a b h U : ℝ} {p : ℕ} {z : ℂ} {m : Sample B} {W : m.Ω}
  {F : Col m.n → ℂ} {A S : Finset (Fin m.n)} {i : Fin m.n}
variable {T : Operator m.n} {g d r C L : ℝ}

def speed (b c a g : ℝ) := min b (min (c/2/(2*π)^2) (min a (g/2)))
theorem speed_pos (hb : 0 < b) (hc : 0 < c) (ha : 0 < a) (hg : 0 < g) :
    0 < speed b c a g := by unfold speed; positivity

theorem split_power {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hL : 0 ≤ L)
    (h : ((2^p:ℕ):ℝ)*r ≤ speed b c a g) :
    exp (-(c/2/(2*π)^2)*x)*exp (-(g/2)*L)+3*err a y ≤
      4*(exp (-r*L)*exp (-r*x)+err r y)^(2^p) := by
  have hh := (le_min_iff.mp h).2
  obtain ⟨hc,h'⟩ := le_min_iff.mp hh
  obtain ⟨ha,hg⟩ := le_min_iff.mp h'
  have h₁ : exp (-(c/2/(2*π)^2)*x)*exp (-(g/2)*L) ≤
      (exp (-r*L)*exp (-r*x))^(2^p) := by
    rw [← exp_add,← exp_add,← exp_nat_mul,exp_le_exp]
    linarith [mul_le_mul_of_nonneg_right hc hx,mul_le_mul_of_nonneg_right hg hL]
  have h₂ : err a y ≤ err r y^(2^p) := by
    rw [err,err,← exp_nat_mul,exp_le_exp]
    linarith [mul_le_mul_of_nonneg_right ha hy]
  have ht := err_pos r y
  have hs : 0 ≤ exp (-r*L)*exp (-r*x) := by positivity
  linarith [h₁.trans (pow_le_pow_left₀ hs (le_add_of_nonneg_right ht.le) (2^p)),
    h₂.trans (pow_le_pow_left₀ ht.le (le_add_of_nonneg_left hs) (2^p))]

theorem mixed_constant (B : ℝ) (p : ℕ) : ∃ C : ℝ, 1 ≤ C ∧ moment B p ≤ C ∧
    ∀ {n : ℕ} (ν : EntryLaw B) (F H : Col n → ℂ), Unitary F →
      Monomial F p H → ∀ (v : Vec n) (s : ℝ), 0 < s →
        (∀ u : Vec n, ‖u‖ ≤ p → ‖corr (ν.cols n) F (v+u)‖ ≤
          √(penalty B p)*4*s^(2^p)) → ‖corr (ν.cols n) H v‖ ≤ C*s := by
  obtain ⟨C,hC,h⟩ := mixed_weight B p (√(penalty B p)*4)
  refine ⟨max C (moment B p),hC.trans (le_max_left _ _),le_max_right _ _,?_⟩
  intro n ν F H hf hm v s hs hh
  exact (h ν F H hf hm v s hs hh).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hs.le)

theorem weighted_control (B : ℝ) (P : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {p : ℕ}, p ≤ P → ∀ {b c a g L r : ℝ}, 0 < r →
    ((2^P:ℕ):ℝ)*r ≤ speed b c a g → 0 ≤ L →
    ∀ {m : Sample B} {W : m.Ω} {A : Finset (Fin m.n)} {T : Operator m.n} {F : Col m.n → ℂ},
    Joint m W A T b c a → sumDamping m.law T c ≤ exp (-g*L) →
    Monomial (carrier T) p F →
    Control m W A F r (C*exp (-r*L)) (C*err r m.N) := by
  choose D hD hm hd using mixed_constant B
  obtain ⟨i,_,hi⟩ := exists_max_image (range (P+1)) D (by simp)
  refine ⟨D i,hD i,?_⟩
  intro p hp b c a g L r hr hs hL m W A T F H hT hF
  have hh := hi p (mem_range.mpr (Nat.lt_succ_of_le hp))
  have hn := m.positive
  have hC := hD i
  have he := err_pos r m.N
  have h₀ : ((2^p:ℕ):ℝ)*r ≤ speed b c a g := by
    apply le_trans _ hs
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) hp) hr.le
  obtain ⟨hi',hm'⟩ := hF.moment_bound (carrier_unit _) m.law
  refine ⟨hi',by positivity,by positivity,?_⟩
  intro v hv
  unfold profile
  rcases le_total ‖v‖ (exp (b*m.N)) with hv'|hv'
  · let s := exp (-r*L)*exp (-r*‖v‖^2)+err r m.N
    have ht : 0 < s := by unfold s; positivity
    apply le_trans (b := D p*s)
    · apply hd p _ _ _ (carrier_unit _) hF v s ht
      intro u hu
      apply (H.corr_bound hv hv' hT hu).trans
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (split_power (sq_nonneg _) hn.le hL h₀) (sqrt_nonneg _)
    apply (mul_le_mul_of_nonneg_right hh ht.le).trans
    unfold s
    linarith [show 0 ≤ D i*err r m.N*‖v‖ by positivity]
  have hb : r ≤ b := (le_mul_of_one_le_left hr.le (by
    exact_mod_cast (one_le_pow₀ (by norm_num : (1:ℕ) ≤ 2) (n := p)))).trans
    (h₀.trans (min_le_left _ _))
  have ht : 1 ≤ err r m.N*(1+‖v‖) := by
    rw [err,neg_mul,exp_neg,inv_mul_eq_div,le_div_iff₀ (exp_pos _),one_mul]
    exact ((exp_le_exp.mpr (mul_le_mul_of_nonneg_right hb hn.le)).trans hv').trans
      (le_add_of_nonneg_left zero_le_one)
  unfold corr
  apply (norm_integral_le_integral_norm _).trans
  simp only [norm_mul,wave_norm,mul_one]
  apply (hm'.trans ((hm _).trans hh)).trans
  rw [mul_assoc (D i) (err r m.N)]
  exact le_add_of_nonneg_of_le (by positivity) (le_mul_of_one_le_right (by linarith) ht)
end TwoPoint.Uniform.Fresnel
