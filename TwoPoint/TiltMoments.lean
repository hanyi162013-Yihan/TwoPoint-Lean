import TwoPoint.Shuffle

/-! The first, second and fourth moments of the exponential weight,
with a common bound independent of the mask. -/
noncomputable section
open MeasureTheory Real Finset
open scoped RealInnerProductSpace
namespace TwoPoint
variable {B : ℝ} {n : ℕ}
def blockTilt (v : Vec n) (j : Bits n) (x : Col n) : ℂ := ↑(exp ⟪v,slice j x⟫)
def tiltBound (B : ℝ) := exp (64*B^2)
theorem tiltBound_pos (B : ℝ) : 0 < tiltBound B := exp_pos _

theorem tilt_norm (v : Vec n) (j : Bits n) (x : Col n) :
    ‖blockTilt v j x‖ = exp ⟪v,slice j x⟫ := by
  rw [blockTilt,Complex.norm_real,Real.norm_of_nonneg (exp_pos _).le]

theorem tilt_continuous (v : Vec n) (j : Bits n) : Continuous (blockTilt v j) :=
  Complex.continuous_ofReal.comp ((continuous_const.inner (𝕜 := ℝ) (slice_continuous j)).rexp)

theorem slice_inner (v : Vec n) (j : Bits n) (x : Col n) :
    ⟪v,slice j x⟫ = ∑ i, (slice j v.ofLp) i*x i := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct,Pi.star_apply,star_trivial]
  apply sum_congr rfl
  intro i _
  cases h : j i <;> simp [slice,h,mul_comm]

theorem slice_le (v : Vec n) (j : Bits n) : ∑ i, (slice j v.ofLp i)^2 ≤ ‖v‖^2 := by
  rw [← coord_energy]
  apply sum_le_sum
  intro i _
  cases h : j i <;> simp [slice,h,sq_nonneg]

variable (ν : EntryLaw B) (v : Vec n) (j : Bits n)
theorem tilt_integrable : Integrable (fun x => ‖blockTilt v j x‖) (ν.cols n) := by
  simp_rw [tilt_norm,slice_inner]
  simpa only [one_mul] using (linear_mgf ν (slice j v.ofLp).ofLp 1).1

theorem tilt_power (k : ℕ) :
    Integrable (fun x => ‖blockTilt v j x‖^k) (ν.cols n) ∧
      (∫ x, ‖blockTilt v j x‖^k ∂ν.cols n) ≤ exp (4*B^2*(k:ℝ)^2*‖v‖^2) := by
  simp_rw [tilt_norm,slice_inner,← Real.exp_nat_mul]
  obtain ⟨hi,he⟩ := linear_mgf ν (slice j v.ofLp).ofLp (k:ℝ)
  exact ⟨hi,he.trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (slice_le v j) (by positivity)))⟩

theorem tilt_memLp : MemLp (blockTilt v j) 2 (ν.cols n) :=
  (memLp_two_iff_integrable_sq_norm (tilt_continuous v j).aestronglyMeasurable).mpr
    (tilt_power ν v j 2).1

theorem tilt_moment (hv : ‖v‖ ≤ 1) {k : ℕ} (hk : k ≤ 4) :
    (∫ x, ‖blockTilt v j x‖^k ∂ν.cols n) ≤ tiltBound B := by
  have hk' : (k:ℝ) ≤ 4 := by exact_mod_cast hk
  apply (tilt_power ν v j k).2.trans
  apply exp_le_exp.mpr
  have h₁ := pow_le_pow_left₀ (norm_nonneg _) hv 2
  have h₂ := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) k) hk' 2
  nlinarith [mul_le_mul_of_nonneg_left (mul_le_mul h₂ h₁ (sq_nonneg _) (by norm_num)) (sq_nonneg B)]

def doubleTilt (v : Vec n) (j : Bits n) (z : Col n × Col n) :=
  ‖blockTilt v j z.1‖ * ‖blockTilt v j z.2‖

theorem doubleTilt_integrable : Integrable (doubleTilt v j) (ν.twins n) :=
  (tilt_integrable ν v j).mul_prod (tilt_integrable ν v j)

theorem doubleTilt_four (hv : ‖v‖ ≤ 1) :
    Integrable (fun z => (doubleTilt v j z)^4) (ν.twins n) ∧
    (∫ z, (doubleTilt v j z)^4 ∂ν.twins n) ≤ (tiltBound B)^2 := by
  simp only [doubleTilt,mul_pow]
  have hi := (tilt_power ν v j 4).1
  refine ⟨hi.mul_prod hi,?_⟩
  unfold EntryLaw.twins
  rw [integral_prod_mul (fun x => ‖blockTilt v j x‖^4) (fun x => ‖blockTilt v j x‖^4),← sq]
  exact pow_le_pow_left₀ (integral_nonneg fun _ => by positivity)
    (tilt_moment ν v j hv le_rfl) _
end TwoPoint
