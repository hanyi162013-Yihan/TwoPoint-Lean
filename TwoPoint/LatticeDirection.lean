import TwoPoint.LargeLevel
import TwoPoint.LatticeBall

/-! The first column at a small threshold, §13.2, step 4. -/
noncomputable section
open Real Finset
namespace TwoPoint
variable {n k : ℕ} {R a t : ℝ} {v : Vec n} {I : Finset (Fin n)}

def CloseToGrid (I : Finset (Fin n)) (a R : ℝ) (v : Vec n) :=
  0 < partNorm I v ∧ ∃ u : ℝ, R ≤ u ∧ u ≤ 2*R ∧
    √(∑ i ∈ I, tor (u*v i/partNorm I v)^2) ≤ a*√(n:ℝ)

def integerVector (p : Fin k → ℤ) := column (fun i => (p i:ℝ))
def integerDirection (p : Fin k → ℤ) := ‖integerVector p‖⁻¹ • integerVector p

theorem round_projection (I : Finset (Fin n)) (v : Vec n) (u : ℝ) :
    ∃ p : Fin I.card → ℤ, ‖u • ((partNorm I v)⁻¹ • cut I v) - integerVector p‖ =
      √(∑ i ∈ I, tor (u*v i/partNorm I v)^2) := by
  let p := fun i => round (u*v (idx I i)/partNorm I v)
  refine ⟨p,?_⟩
  rw [← Real.sqrt_sq (norm_nonneg _),← coord_energy,
    ← idx_sum I (fun i => tor (u*v i/partNorm I v)^2)]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [tor,sq_abs]
  change (u*((partNorm I v)⁻¹*v (idx I i))-(p i:ℝ))^2 = _
  rw [show u*((partNorm I v)⁻¹*v (idx I i)) = u*v (idx I i)/partNorm I v by ring]

theorem projection_code (hn : 0 < n) (ha : 0 < a) (hR : 0 < R)
    (hI : (n:ℝ) ≤ 2*I.card) (ht : t = a*√(n:ℝ)/R) (ht' : t ≤ 1/10)
    (hv : ‖v‖ = 1) (h : CloseToGrid I a R v) :
    ∃ p ∈ latticeBall (Fin I.card) (6*a/t), ‖integerDirection p‖ = 1 ∧
      ‖cut I v - partNorm I v • integerDirection p‖ ≤ 2*t := by
  obtain ⟨hp,u,hu,hu',hg⟩ := h
  obtain ⟨p,he⟩ := round_projection I v u
  have h₀ : 0 < (n:ℝ) := by positivity
  have hq : partNorm I v ≤ 1 := by rw [partNorm_eq]; exact (cut_le I v).trans hv.le
  have hz : ‖(partNorm I v)⁻¹ • cut I v‖ = 1 := by
    rw [norm_smul,Real.norm_of_nonneg (by positivity),← partNorm_eq,inv_mul_cancel₀ hp.ne']
  have hd : a*√(n:ℝ) ≤ u/10 := by
    rw [ht] at ht'
    linarith [(div_le_iff₀ hR).mp ht']
  obtain ⟨hp',hb,hc⟩ := normalize_approximation hz hR hu hu' hd (he.le.trans hg)
  refine ⟨p,?_,?_,?_⟩
  · rw [mem_latticeBall,Fintype.card_fin]
    change ∑ i, (integerVector p i)^2 ≤ _
    rw [coord_energy]
    apply (pow_le_pow_left₀ (norm_nonneg _) hb 2).trans
    rw [ht,show 6*a/(a*√(n:ℝ)/R) = 6*R/√(n:ℝ) by field_simp,div_pow,sq_sqrt h₀.le,
      ← mul_div_assoc,le_div_iff₀ h₀]
    nlinarith [mul_le_mul_of_nonneg_right hI (sq_nonneg R)]
  · rw [integerDirection,norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ hp'.ne']
  · have hh := mul_le_mul_of_nonneg_left hc hp.le
    rw [← Real.norm_of_nonneg hp.le,← norm_smul,smul_sub,Real.norm_of_nonneg hp.le,smul_inv_smul₀ hp.ne'] at hh
    apply hh.trans
    rw [ht]
    apply (mul_le_of_le_one_left (by positivity) hq).trans
    exact le_of_eq (by ring)
end TwoPoint
