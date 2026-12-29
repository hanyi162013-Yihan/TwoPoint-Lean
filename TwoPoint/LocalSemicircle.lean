import TwoPoint.ComplexDescent
import TwoPoint.Original

/-! Equation (4.2) in the paper's normalization, with arbitrary fixed
positive accuracy and uniform constants throughout a fixed bulk interval. -/
noncomputable section
open Real MeasureTheory Finset
namespace TwoPoint.Paper
variable {B : ℝ} (s : Sample B)

/-- Normalized trace of the resolvent of A/√n. -/
def stieltjes (ω : s.Ω) (z : ℂ) : ℂ :=
  (s.N : ℂ)⁻¹ * ∑ i, (((eigen s ω i / √s.N : ℝ) : ℂ) - z)⁻¹

theorem stieltjes_eq (ω : s.Ω) (E : ℝ) {v : ℝ} (hv : 0 < v) :
    stieltjes s ω (E+v*Complex.I) = s.stieltjes ω (E*s.N) (v*s.N) := by
  unfold stieltjes Sample.stieltjes transform
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  let t := s.levels ω √s.N (E*s.N) i
  have ht : s.N*(eigen s ω i / √s.N - E) = t := by
    unfold t Sample.levels
    change s.N * (s.ev ω i / √s.N - E) = _
    rw [mul_sub,mul_comm s.N E]
    congr 1
    have hp := sqrt_pos.mpr s.positive
    field_simp
    rw [sq_sqrt s.positive.le,mul_comm]
  have hz : (s.N : ℂ) * (((eigen s ω i / √s.N : ℝ) : ℂ) - (E+v*Complex.I)) =
      (t : ℂ) - ↑(v*s.N)*Complex.I := by
    rw [← ht,Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_mul]
    ring
  rw [← mul_inv, hz]
  exact (eq_inv_of_mul_eq_one_right (green_mul t (mul_pos hv s.positive))).symm

theorem local_semicircle (B : ℝ) {κ ε : ℝ} (hκ : 0 < κ) (hk : κ < 2) (hε : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ c : ℝ, 0 < c ∧ ∀ (s : Sample B) (E v : ℝ),
    |E| ≤ 2-κ → C/s.N ≤ v → v ≤ 1 →
    s.μ.real {ω | ε < ‖stieltjes s ω (E+v*Complex.I) - semicircle (E+v*Complex.I)‖} ≤
      C*exp (-c*(s.N*v)) := by
  obtain ⟨r,δ,a,P,hδ⟩ := precise_interior (by linarith : 0 < 2-κ) (by linarith) hε
  let c := rowRate B 4 a
  let D := (12/(r*δ/6))/(1-exp (-c))
  let C := max (startHeight B a) D
  have hc : 0 < c := rowRate_pos B (by norm_num) P.threshold
  have hC : 1 ≤ C := (by norm_num : (1:ℝ) ≤ 2).trans
    ((le_max_left _ _).trans (le_max_left _ _))
  refine ⟨C,hC,c,hc,?_⟩
  intro s E v he hv hu
  have hv' := (div_le_iff₀ s.positive).mp hv
  have hp : 0 < v := lt_of_lt_of_le (div_pos (by linarith) s.positive) hv
  have hx : |E*s.N| ≤ (2-κ)*s.N := by
    rw [abs_mul,abs_of_pos s.positive]
    exact mul_le_mul_of_nonneg_right he s.positive.le
  have hh := s.complex_descent P hδ (by linarith) hx ((le_max_left _ _).trans hv')
    (mul_le_of_le_one_left s.positive.le hu)
  have hz : spectralPoint s.N (E*s.N) (v*s.N) = E+v*Complex.I := by
    apply Complex.ext <;> simp [spectralPoint,mul_div_cancel_right₀ _ s.positive.ne']
  rw [mul_comm s.N v]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (show D ≤ C from le_max_right _ _)
    (exp_pos _).le)
  apply le_trans _ hh
  apply measureReal_mono _ (measure_ne_top _ _)
  intro ω h hpass
  have ht := hpass.2
  rw [hz,← stieltjes_eq s ω E hp] at ht
  exact not_lt.mpr ht h

end TwoPoint.Paper
