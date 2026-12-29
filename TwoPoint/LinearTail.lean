import TwoPoint.EntryMGF
import TwoPoint.Nets

/-! Scalar exponential tensors and the upper-triangular bilinear form.
All probability estimates in this file use only the entry law (1.1). -/
noncomputable section
open MeasureTheory Real Filter Finset
open scoped RealInnerProductSpace Matrix
namespace TwoPoint
variable {B : ℝ} {ι : Type*} [Fintype ι]

abbrev iid (ν : EntryLaw B) (ι : Type*) [Fintype ι] :=
  Measure.pi (fun _ : ι => ν.μ)

theorem linear_mgf (ν : EntryLaw B) (a : ι → ℝ) (t : ℝ) :
    Integrable (fun ω => exp (t*∑ i, a i*ω i)) (iid ν ι) ∧
    (∫ ω, exp (t*∑ i, a i*ω i) ∂iid ν ι) ≤ exp (4*B^2*t^2*∑ i, a i^2) := by
  let f := fun i (x : ℝ) => exp (t*a i*x)
  have he : (fun ω : ι → ℝ => exp (t*∑ i, a i*ω i)) =
      (fun ω => ∏ i, f i (ω i)) := by
    funext ω
    simp only [f,mul_sum,← mul_assoc,exp_sum]
  rw [he]
  refine ⟨Integrable.fintype_prod fun i => (ν.exp_integral (t*a i)).1,?_⟩
  unfold iid
  rw [integral_fintype_prod_eq_prod f,mul_sum,exp_sum]
  refine prod_le_prod₀ (fun _ _ => integral_nonneg fun _ => (exp_pos _).le) ?_
  intro i _
  apply (ν.exp_integral (t*a i)).2.trans
  exact le_of_eq (by congr 1; ring)

theorem linear_upper (ν : EntryLaw B) (a : ι → ℝ) {t L : ℝ} (ht : 0 ≤ t) :
    (iid ν ι).real {ω | L ≤ ∑ i, a i*ω i} ≤
      exp (4*B^2*t^2*(∑ i, a i^2)-t*L) := by
  obtain ⟨hi,he⟩ := linear_mgf ν a t
  have h := mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun _ => (exp_pos _).le) hi (exp (t*L))
  rw [exp_sub,le_div_iff₀ (exp_pos _),mul_comm]
  apply le_trans _ (h.trans he)
  refine mul_le_mul_of_nonneg_left (measureReal_mono ?_ (measure_ne_top _ _)) (exp_pos _).le
  intro ω hω
  exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left hω ht)

def threshold (B : ℝ) := 16*B^2+20

theorem linear_abs (ν : EntryLaw B) (a : ι → ℝ) (ha : ∑ i, a i^2 ≤ 4)
    {n : ℝ} (hn : 0 ≤ n) :
    (iid ν ι).real {ω | threshold B * √n ≤ |∑ i, a i*ω i|} ≤ 2*err 20 n := by
  let L := threshold B * √n
  have hu : ∀ b : ι → ℝ, (∑ i, b i^2) ≤ 4 →
      (iid ν ι).real {ω | L ≤ ∑ i, b i*ω i} ≤ err 20 n := by
    intro b hb
    apply (linear_upper ν b (sqrt_nonneg n)).trans
    apply exp_le_exp.mpr
    unfold L threshold
    rw [sq_sqrt hn, mul_left_comm (√n), Real.mul_self_sqrt hn]
    linarith [mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 4*B^2*n)]
  let E := fun b : ι → ℝ => {ω : ι → ℝ | L ≤ ∑ i, b i*ω i}
  have hs : {ω : ι → ℝ | L ≤ |∑ i, a i*ω i|} ⊆ E a ∪ E (-a) := by
    intro ω hw
    change L ≤ |∑ i, a i*ω i| at hw
    rcases le_abs.mp hw with h|h
    · exact Or.inl h
    · right
      simp only [E,Set.mem_ofPred_eq,Pi.neg_apply,neg_mul,sum_neg_distrib]
      linarith
  refine (measureReal_mono hs (measure_ne_top _ _)).trans ((measureReal_union_le _ _).trans ?_)
  rw [two_mul]
  exact add_le_add (hu a ha) (hu (-a) (by simpa using ha))

variable {n : ℕ}

def triWeight (x y : Vec n) (ij : Fin n × Fin n) :=
  (if ij.1 ≤ ij.2 then x ij.1*y ij.2 else 0) +
  (if ij.1 < ij.2 then x ij.2*y ij.1 else 0)

theorem unit_mass {x : Vec n} (hx : ‖x‖ = 1) : ∑ i, (x i)^2 = 1 := by
  have h := PiLp.norm_sq_eq_of_L2 (fun _ : Fin n => ℝ) x
  rw [hx] at h
  simpa [Real.norm_eq_abs] using h.symm

theorem tri_energy {x y : Vec n} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ∑ ij, (triWeight x y ij)^2 ≤ 4 := by
  have h : ∀ u v : Vec n, ‖u‖ = 1 → ‖v‖ = 1 →
      (∑ ij : Fin n × Fin n, ((u ij.1)*(v ij.2))^2) = 1 := by
    intro u v hu hv
    rw [Fintype.sum_prod_type]
    simp only [mul_pow, ← mul_sum,unit_mass hv,mul_one,unit_mass hu]
  calc
    _ ≤ ∑ ij : Fin n × Fin n, (2*((x ij.1)*(y ij.2))^2+2*((y ij.1)*(x ij.2))^2) := by
      apply sum_le_sum
      intro ij _
      unfold triWeight
      split_ifs <;> nlinarith [sq_nonneg (x ij.1*y ij.2 - y ij.1*x ij.2),
        sq_nonneg (x ij.1*y ij.2),sq_nonneg (y ij.1*x ij.2)]
    _ = 4 := by rw [sum_add_distrib,← mul_sum,← mul_sum,h x y hx hy,h y x hy hx]; norm_num

theorem tri_representation (s : Sample B) (ω : s.Ω) (x y : Vec s.n) :
    ⟪x,(s.matrix ω).toEuclideanLin y⟫ = ∑ ij, triWeight x y ij * ω ij := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  change (s.matrix ω *ᵥ y.ofLp) ⬝ᵥ star x.ofLp = _
  simp only [dotProduct,Matrix.mulVec,Pi.star_apply,star_trivial,sum_mul]
  unfold triWeight
  simp only [add_mul,sum_add_distrib]
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type_right,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  rcases le_or_gt i j with hij|hij
  · simp [Sample.matrix,hij,not_lt.mpr hij]
    ring
  · simp [Sample.matrix,min_eq_right hij.le,max_eq_left hij.le,hij,not_le.mpr hij]
    ring

theorem bilinear_tail (s : Sample B) {x y : Vec s.n} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    s.μ.real {ω | threshold B * √s.N ≤ |⟪x,(s.matrix ω).toEuclideanLin y⟫|} ≤
      2*err 20 s.N := by
  simp_rw [tri_representation]
  exact linear_abs s.law _ (tri_energy hx hy) s.positive.le

end TwoPoint
