import TwoPoint.SymmetricRows

/-! The two norm statements of (9.4), with one common constant. -/
noncomputable section
open MeasureTheory Real Finset
open scoped Matrix
namespace TwoPoint
variable {B : ℝ} {p l : ℕ}

def blockRate (B : ℝ) := smallConst B/96

theorem blockRate_pos (B : ℝ) : 0 < blockRate B := div_pos (smallConst_bounds B).1 (by norm_num)

theorem coord_energy (u : Vec p) : ∑ i, (u i)^2 = ‖u‖^2 := by
  simpa [Real.norm_eq_abs] using (PiLp.norm_sq_eq_of_L2 (fun _ : Fin p => ℝ) u).symm

def scaledBlock (n : ℝ) (X : Fin l → Fin p → ℝ) : Vec p →ₗ[ℝ] Vec l :=
  (√n)⁻¹ • (Matrix.of X).toEuclideanLin

theorem block_small {n : ℝ} (hn : 0 < n) (X : Fin l → Fin p → ℝ) (u : Vec p) (y : Vec l)
    (h : ‖scaledBlock n X u - y‖ ≤ blockRate B * √((l:ℝ)/n) * ‖u‖) :
    rowEnergy u (fun i => √n*y i) X ≤ blockRate B * l * ∑ i, (u i)^2 := by
  have hz := Real.sqrt_pos.mpr hn
  have he : ∀ i, √n*(scaledBlock n X u-y) i = rowForm u (X i) - √n*y i := by
    intro i
    change √n*((√n)⁻¹*((Matrix.of X *ᵥ u.ofLp) i) - y i) = _
    rw [mul_sub, mul_inv_cancel_left₀ hz.ne']
    simp [Matrix.mulVec,dotProduct,rowForm,mul_comm]
  have he' : rowEnergy u (fun i => √n*y i) X = n*‖scaledBlock n X u-y‖^2 := by
    unfold rowEnergy
    simp_rw [← he,mul_pow,sq_sqrt hn.le,← mul_sum,coord_energy]
  have h1 : blockRate B ≤ 1 := by unfold blockRate; linarith [(smallConst_bounds B).2]
  have h0 := blockRate_pos B
  rw [he',coord_energy]
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h 2) hn.le).trans
  rw [mul_pow,mul_pow,sq_sqrt (by positivity),show n*(blockRate B^2*((l:ℝ)/n)*‖u‖^2) =
    blockRate B^2*l*‖u‖^2 by field_simp]
  gcongr
  nlinarith

theorem lemma94_rectangular (ν : EntryLaw B) {n : ℝ} (hn : 0 < n) {u : Vec p}
    (hu : u ≠ 0) (y : Vec l) :
    (rows ν (Fin l) (Fin p)).real {X |
      ‖scaledBlock n X u-y‖ ≤ blockRate B*√((l:ℝ)/n)*‖u‖} ≤ err (blockRate B) l := by
  have hc := (smallConst_bounds B).1
  have he : 0 < ∑ i, (u i)^2 := by rw [coord_energy]; positivity
  have h := independent_rows ν he (fun i => √n*y i)
  rw [Fintype.card_fin] at h
  apply le_trans _ (h.trans (err_mono (by unfold blockRate; linarith) (by positivity)))
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro X hX
  apply (block_small (B := B) hn X u y hX).trans
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (by unfold blockRate; linarith) (by positivity)) he.le

theorem lemma94_symmetric (s : Sample B) {n : ℝ} (hn : 0 < n) {u : Vec s.n}
    (hu : u ≠ 0) (y : Vec s.n) :
    s.μ.real {ω | ‖scaledBlock n (s.matrix ω) u-y‖ ≤ blockRate B*√(s.N/n)*‖u‖} ≤
    2*err (blockRate B) s.N := by
  have hc := (smallConst_bounds B).1
  have he : 0 < ∑ i, (u i)^2 := by rw [coord_energy]; positivity
  have h := symmetric_rows s he (fun i => √n*y i)
  apply le_trans _ (h.trans (mul_le_mul_of_nonneg_left
    (err_mono (by unfold blockRate; linarith) s.positive.le) (by norm_num)))
  exact measureReal_mono (fun ω hω => block_small (B := B) hn (s.matrix ω) u y hω) (measure_ne_top _ _)

theorem fixed_vector (s : Sample B) {u : Vec s.n} (hu : ‖u‖ = 1) (y : Vec s.n) :
    s.μ.real {ω | ‖s.normalized ω u-y‖ ≤ blockRate B} ≤ 2*err (blockRate B) s.N := by
  have h := lemma94_symmetric s s.positive (norm_ne_zero_iff.mp (by rw [hu]; norm_num)) y
  rw [div_self s.positive.ne',sqrt_one,hu,mul_one,mul_one] at h
  exact h
end TwoPoint
