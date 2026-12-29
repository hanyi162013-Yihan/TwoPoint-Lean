import TwoPoint.LocalCounts
import TwoPoint.StructuralReduction

/-! Lemma 4.1 in the paper's normalization and the reduction of all
six statements to the sole remaining arithmetic hypothesis. -/
noncomputable section
open Real MeasureTheory Finset
namespace TwoPoint
variable {B : ℝ}

namespace Paper
def normalizedCount (s : Sample B) (ω : s.Ω) (E η : ℝ) : ℕ :=
  (univ.filter (fun i => |s.ev ω i / √s.N - E| ≤ η)).card

theorem normalizedCount_eq (s : Sample B) (ω : s.Ω) (E η : ℝ) :
    normalizedCount s ω E η = pointCount (s.eig ω) (E*s.N) (η*s.N) := by
  unfold normalizedCount pointCount
  congr 1
  apply filter_congr
  intro i _
  have hn := s.positive
  have he : (s.ev ω i / √s.N - E)*s.N = s.eig ω i-E*s.N := by
    rw [sub_mul]
    congr 1
    change s.ev ω i/√s.N*s.N = √s.N*s.ev ω i
    have hp := sqrt_pos.mpr hn
    field_simp
    rw [sq_sqrt hn.le]
  rw [← he,abs_mul,abs_of_pos hn,mul_le_mul_iff_left₀ hn]

theorem lemma41 (B : ℝ) {κ : ℝ} (hκ : 0 < κ) (hκ' : κ < 2) :
    ∃ η₀ c C : ℝ, 0 < η₀ ∧ 0 < c ∧ 1 ≤ C ∧
      ∀ (s : Sample B) (E η : ℝ), |E| ≤ 2-κ → C/s.N ≤ η → η ≤ η₀ →
        s.μ.real {ω | ¬ (c*s.N*η ≤ (normalizedCount s ω E η:ℝ) ∧
          (normalizedCount s ω E η:ℝ) ≤ C*s.N*η)} ≤ C*err c (s.N*η) := by
  obtain ⟨u,c,C,hu,hc,hC,H⟩ := TwoPoint.lemma41 B (2-κ) (by linarith) (by linarith)
  refine ⟨u,c,C,hu,hc,hC,?_⟩
  intro s E η he hη hη'
  have hn := s.positive
  have ht : 0 < η*s.N := lt_of_lt_of_le (by linarith : 0 < C) ((div_le_iff₀ hn).mp hη)
  have hx : |E*s.N| ≤ (2-κ)*s.N := by
    rw [abs_mul,abs_of_pos hn]
    exact mul_le_mul_of_nonneg_right he hn.le
  simp_rw [normalizedCount_eq,show c*s.N*η = c*(η*s.N) by ring,
    show C*s.N*η = C*(η*s.N) by ring]
  rw [mul_comm s.N η]
  exact H s _ _ hx ht (mul_le_mul_of_nonneg_right hη' hn.le)

theorem from_arithmetic (H : ArithmeticInput B) : Statements B :=
  from_structure H (TwoPoint.lemma41 B)
end Paper

theorem from_arithmetic (H : ArithmeticInput B) : Results B :=
  from_structure H (lemma41 B)
end TwoPoint
