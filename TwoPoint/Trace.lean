import TwoPoint.SquareTail
import TwoPoint.NormBound

/-! §5.2. Spectral moments for the symmetric product model. -/
noncomputable section
open MeasureTheory Real Finset Matrix Unitary
namespace TwoPoint
variable {B : ℝ}

theorem trace_square {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) :
    (A*A).trace = ∑ i, (hA.eigenvalues i)^2 := by
  conv_lhs =>
    rw [hA.spectral_theorem,← map_mul,diagonal_mul_diagonal,conjStarAlgAut_apply,
        trace_mul_cycle,coe_star_mul_self,one_mul,trace_diagonal]
  simp [sq]

namespace Sample
variable (s : Sample B)

def mult (ij : Fin s.n × Fin s.n) : ℝ :=
  (if ij.1 ≤ ij.2 then 1 else 0) + (if ij.1 < ij.2 then 1 else 0)

theorem mult_range (ij : Fin s.n × Fin s.n) : 0 ≤ s.mult ij ∧ s.mult ij ≤ 2 := by
  unfold mult
  split_ifs <;> norm_num

theorem mult_sum (ω : s.Ω) :
    ∑ ij, s.mult ij * ω ij = ∑ i, ∑ j, s.matrix ω i j := by
  unfold mult
  simp only [add_mul,sum_add_distrib]
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type_right,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  rcases le_or_gt i j with h|h
  · simp [matrix,h,not_lt.mpr h]
  · simp [matrix,min_eq_right h.le,max_eq_left h.le,h,not_le.mpr h]

theorem mult_total : ∑ ij, s.mult ij = s.N^2 := by
  simpa [matrix,N,sq] using s.mult_sum (fun _ => 1)

def scaledEig (ω : s.Ω) (i : Fin s.n) := (s.hermitian ω).eigenvalues i / √s.N

theorem energy_eq (ω : s.Ω) :
    ∑ i, (s.scaledEig ω i)^2 = (∑ ij, s.mult ij * (ω ij)^2) / s.N := by
  unfold scaledEig
  simp only [div_pow,sq_sqrt s.positive.le,← sum_div]
  rw [← trace_square (s.hermitian ω),s.mult_sum (fun ij => (ω ij)^2)]
  congr 1
  rw [Matrix.trace]
  apply sum_congr rfl
  intro i _
  rw [Matrix.diag_apply,Matrix.mul_apply]
  apply sum_congr rfl
  intro j _
  simp [matrix,min_comm,max_comm,sq]

theorem energy_tail :
    s.μ.real {ω | ∑ i, (s.scaledEig ω i)^2 < s.N/2} ≤
      err (squareRate B/4) (s.N^2) := by
  have h := square_lower s.law s.mult s.mult_range
  rw [s.mult_total] at h
  apply le_trans _ h
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro ω hω
  change ∑ i, (s.scaledEig ω i)^2 < s.N/2 at hω
  rw [s.energy_eq,div_lt_iff₀ s.positive] at hω
  change ∑ ij, s.mult ij * (ω ij)^2 ≤ s.N^2/2
  linarith

def diagWeight (ij : Fin s.n × Fin s.n) := if ij.1 = ij.2 then (√s.N)⁻¹ else 0

theorem diag_energy : ∑ ij, (s.diagWeight ij)^2 ≤ 4 := by
  have hp := s.positive
  rw [Fintype.sum_prod_type]
  simp only [diagWeight,ite_pow,zero_pow (by decide : 2 ≠ 0),sum_ite_eq,
    mem_univ,ite_true,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    inv_pow,sq_sqrt hp.le]
  change s.N*s.N⁻¹ ≤ 4
  rw [mul_inv_cancel₀ hp.ne']
  norm_num

theorem normalized_trace (ω : s.Ω) :
    ∑ i, s.scaledEig ω i = ∑ ij, s.diagWeight ij * ω ij := by
  have ht : (s.matrix ω).trace = ∑ i, (s.hermitian ω).eigenvalues i := by
    simpa using (s.hermitian ω).trace_eq_sum_eigenvalues
  unfold scaledEig
  rw [← sum_div,← ht,Fintype.sum_prod_type]
  simp [trace,diagWeight,matrix,div_eq_mul_inv,Finset.mul_sum,mul_comm]

theorem trace_tail {A : ℝ} (hA : 0 < A) :
    s.μ.real {ω | s.N/(4*A) < |∑ i, s.scaledEig ω i|} ≤
      2*err (20/(4*A*threshold B)^2) (s.N^2) := by
  have ht : 0 < threshold B := by unfold threshold; positivity
  have hp := s.positive
  let M := s.N/(4*A*threshold B)
  have hM : 0 < M := by unfold M; positivity
  have h := linear_abs s.law _ s.diag_energy (sq_nonneg M)
  rw [sqrt_sq hM.le,show threshold B*M = s.N/(4*A) by unfold M; field_simp] at h
  have he : err 20 (M^2) = err (20/(4*A*threshold B)^2) (s.N^2) := by
    unfold err M
    rw [div_pow]
    congr 1
    ring
  rw [he] at h
  apply le_trans _ h
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro ω hω
  change s.N/(4*A) < |∑ i, s.scaledEig ω i| at hω
  rw [normalized_trace] at hω
  exact hω.le

end Sample
end TwoPoint
