import TwoPoint.Price

/-! A pointwise instance of the averaged estimate and its deduction
from the conditional cost, including exponentially small pole distances. -/
noncomputable section
open MeasureTheory Real Filter
namespace TwoPoint
variable {B L A H b c C p d P Q : ℝ} {j : ℕ} {J : Family B}

def AverageAt (J : Family B) (s : Sample B) (p d P A b : ℝ) :=
  p ≤ A*err b s.N ∨ ∃ (m : Sample B) (D E F Z : m.Ω → ℝ),
    m.n+1 = s.n ∧ m.law = s.law ∧ Measurable D ∧ Measurable E ∧
    Rectangles J m P D E ∧ Integrable F m.μ ∧ Moment m.μ Z A ∧
    (∀ ω, 0 ≤ F ω ∧ F ω ≤ 1) ∧
    (∀ ω, 0 < F ω → err 1 s.N < D ω ∧ D ω ≤ 1 ∧ err 1 s.N < E ω ∧ E ω ≤ 1 ∧
      exp (7/4)*F ω ≤ d*P^6*(D ω*E ω)^(-7/8:ℝ)*Z ω) ∧
    p ≤ A*err b s.N + A*(∫ ω, F ω ∂m.μ)

theorem AverageAt.double {s : Sample B} (h : AverageAt (single B L j) s p d P A b) :
    AverageAt (TwoPoint.double B L j) s p d P A b := by
  rcases h with h|⟨m,D,E,F,Z,hm,hl,hd,he,hr,h⟩
  · exact Or.inl h
  refine Or.inr ⟨m,D,E,F,Z,hm,hl,hd,he,?_,h⟩
  intro i k
  obtain ⟨h₁,h₂,h₃⟩ := hr i k
  refine ⟨h₁,h₂,h₃.imp id ?_⟩
  rintro ⟨p,d,Q,hp,hq⟩
  exact ⟨p,d,Q,Or.inl hp,hq⟩

def ClippedAt (m : Sample B) (D : m.Ω → ℝ) (n H b : ℝ) :=
  Measurable D ∧ (∀ ω, D ω ≤ 1) ∧
  m.μ.real {ω | D ω ≤ err 1 n} ≤ H*err b n

theorem average_price (s m : Sample B) (hn : m.n+1 = s.n) (hlaw : m.law = s.law)
    (hm : m.N+1 = s.N) {S : Set m.Data} (hS : MeasurableSet S)
    {D E : m.Ω → ℝ} (hd : 0 ≤ d) (hQ : 0 ≤ Q) (hP : Q ≤ 2*P)
    (hD : ClippedAt m D s.N H b) (hE : ClippedAt m E s.N H b)
    (hR : Rectangles J m P D E) (h : m.Priced S D E d Q C c)
    (hc : 0 < c) (hb : b ≤ c/2) (hC : 1 ≤ C) (hH : 1 ≤ H)
    (hA : 8*(C+H) ≤ A) (hZ : exp (7/4)*64*C ≤ A)
    (hp : p ≤ C*err c s.N+4/3*m.dataLaw.real S) : AverageAt J s p d P A b := by
  obtain ⟨X,Z,hX,hz,hu⟩ := h
  let Y := X ∪ ({ω | D ω ≤ err 1 s.N} ∪ {ω | E ω ≤ err 1 s.N})
  have hY : m.μ.real Y ≤ C*err c m.N+(H*err b s.N+H*err b s.N) :=
    (measureReal_union_le _ _).trans (add_le_add hX
      ((measureReal_union_le _ _).trans (add_le_add hD.2.2 hE.2.2)))
  have ha : 0 < C := zero_lt_one.trans_le hC
  have hg : 0 ≤ C*err c m.N := (mul_pos ha (err_pos _ _)).le
  obtain ⟨F,hF,hf,hμ,hf'⟩ := fiber_residual m hS Y (integrable_const (C*err c m.N))
    (fun _ => hg)
  refine Or.inr ⟨m,D,E,F,_,hn,hlaw,hD.1,hE.1,hR,hF,
    hz.scale (by positivity) hZ,hf,?_,?_⟩
  · intro ω hω
    have hgood : ω ∉ Y := fun hy => hω.not_ge
      (hf' ω 0 le_rfl (fun hnot => False.elim (hnot hy)))
    have h₁ : err 1 s.N < D ω := lt_of_not_ge fun h => hgood (Or.inr (Or.inl h))
    have h₂ : err 1 s.N < E ω := lt_of_not_ge fun h => hgood (Or.inr (Or.inr h))
    refine ⟨h₁,hD.2.1 ω,h₂,hE.2.1 ω,?_⟩
    have h₃ := (err_pos _ _).trans h₁
    have h₄ := (err_pos _ _).trans h₂
    have h₅ := hz.nonneg ω
    have h₆ := hf' ω _ (by positivity)
      (fun _ => hu ω (fun hh => hgood (Or.inl hh)) h₃ h₄)
    apply (mul_le_mul_of_nonneg_left h₆ (exp_pos (7/4)).le).trans
    apply le_trans (b := exp (7/4)*(d*(2*P)^6*(D ω*E ω)^(-7/8:ℝ)*Z ω)) (by gcongr)
    exact le_of_eq (by ring)
  · rw [integral_const,probReal_univ,one_smul] at hμ
    have hr := err_pos b s.N
    have hmm := (lower_dimension_err hc hm m.one).trans (err_mono hb s.positive.le)
    have hss : err c s.N ≤ err b s.N := err_mono (by linarith) s.positive.le
    have hfi : 0 ≤ ∫ ω, F ω ∂m.μ := integral_nonneg fun ω => (hf ω).1
    have h₁ := mul_le_mul_of_nonneg_left hmm ha.le
    have h₂ := mul_le_mul_of_nonneg_left hss ha.le
    have h₃ := mul_le_mul_of_nonneg_right hA hr.le
    have h₄ := mul_le_mul_of_nonneg_right (show 4/3 ≤ A by linarith) hfi
    linarith only [hp,hμ,hY,h₁,h₂,h₃,h₄,mul_pos ha hr,
      mul_pos (zero_lt_one.trans_le hH) hr]
end TwoPoint
