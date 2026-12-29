import TwoPoint.LazyMoments

/-! Orthogonal projections as Bessel families on the coordinate space.
This proves the exponential damping needed in (5.8) directly, without
invoking an external quadratic-form concentration theorem. -/
noncomputable section
open MeasureTheory Real Finset
open scoped RealInnerProductSpace
namespace TwoPoint
variable {n : ℕ} {B q d : ℝ}
variable (e : OrthonormalBasis (Fin n) ℝ (Vec n)) (J : Finset (Fin n))

theorem sum_coord (z : Fin n → Vec n) (i : Fin n) :
    (∑ j, z j) i = ∑ j, z j i := by
  let f : Vec n →ₗ[ℝ] ℝ :=
    { toFun := fun x => x i
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact map_sum f z univ

def projected (i : Fin n) : Vec n := WithLp.toLp 2
  (fun j => if j ∈ J then e j i else 0)
def maskedVector (J : Finset (Fin n)) (y : Vec n) : Vec n :=
  WithLp.toLp 2 (fun j => if j ∈ J then y j else 0)

theorem projected_inner (i : Fin n) (y : Vec n) :
    ⟪projected e J i,y⟫ = e.repr.symm (maskedVector J y) i := by
  rw [← e.sum_repr_symm,EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct,Pi.star_apply,star_trivial]
  rw [sum_coord]
  apply sum_congr rfl
  intro j _
  change y j*(if j ∈ J then e j i else 0) = (if j ∈ J then y j else 0)*e j i
  split <;> simp

theorem projected_bessel : BesselFamily (projected e J) := by
  intro y
  simp_rw [projected_inner,coord_energy,e.repr.symm.norm_map]
  rw [← coord_energy,← coord_energy]
  apply sum_le_sum
  intro j _
  by_cases h : j ∈ J <;> simp [maskedVector,h,sq_nonneg]

theorem projected_energy : energy (projected e J) = (J.card:ℝ) := by
  unfold energy
  simp_rw [← coord_energy]
  rw [sum_comm]
  have he : ∀ j, (∑ i, (projected e J i j)^2) = if j ∈ J then (1:ℝ) else 0 := by
    intro j
    by_cases hj : j ∈ J
    · simp only [projected,WithLp.ofLp_toLp,ite_eq_left hj]
      exact unit_mass (e.norm_eq_one j)
    · simp [projected,hj]
  simp_rw [he]
  simp

theorem projection_sq (x : Col n) :
    ‖synthesis (projected e J) x‖^2 = ∑ j ∈ J, ⟪e j,column x⟫^2 := by
  rw [← coord_energy]
  have he : ∀ j, synthesis (projected e J) x j = if j ∈ J then ⟪e j,column x⟫ else 0 := by
    intro j
    rw [synthesis,sum_coord,EuclideanSpace.inner_eq_star_dotProduct]
    by_cases hj : j ∈ J <;> simp [projected,column,hj,dotProduct]
  simp_rw [he]
  simp [ite_pow]

def projectionScale (B : ℝ) := (1+64*B^2)⁻¹
theorem projectionScale_pos (B : ℝ) : 0 < projectionScale B := by
  unfold projectionScale
  positivity

theorem EntryLaw.lazy_damping (ν : EntryLaw B) (hq : 0 < q) (hq' : q ≤ 1)
    (hd : 0 < d) (hd' : d ≤ projectionScale B) :
    DampingLaw (ν.lazyLaw q) d (q*smallConst B*d/8) := by
  have hc := (smallConst_bounds B).1
  have h₁ : d ≤ 1 := hd'.trans (inv_le_one_of_one_le₀ (by linarith [sq_nonneg B]))
  let := mask_probability hq.le hq'
  let := ν.lazy_probability hq.le hq'
  refine ⟨hd,by positivity,?_,fun _ ha ha' =>
    diagonal_damping _ (ν.lazy_away hq.le hq') hd.le h₁ ha ha'⟩
  intro t
  obtain ⟨hi,he⟩ := ν.lazy_mgf hq.le hq' (-4*d*t)
  refine ⟨hi,he.trans (exp_le_exp.mpr ?_)⟩
  unfold projectionScale at hd'
  rw [← one_div,le_div_iff₀ (by positivity)] at hd'
  have h₂ : 64*B^2*d ≤ 1 := by linarith
  linarith [mul_le_mul_of_nonneg_right h₂ (show 0 ≤ d*t^2 by positivity)]

theorem projection_damping (ν : EntryLaw B) (hq : 0 < q) (hq' : q ≤ 1)
    (hd : 0 < d) (hd' : d ≤ projectionScale B) :
    (∫ x, exp (-d*∑ j ∈ J, ⟪e j,column x⟫^2) ∂productLaw (ν.lazyLaw q) (Fin n)) ≤
      err (q*smallConst B*d/8/3) J.card := by
  let := ν.lazy_probability hq.le hq'
  have h := (ν.lazy_damping hq hq' hd hd').bessel _ (projected_bessel e J)
  simp_rw [projected_energy,projection_sq] at h
  exact h
end TwoPoint
