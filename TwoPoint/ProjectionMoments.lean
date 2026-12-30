import TwoPoint.AxisIteration
/-! Products of possibly repeated linear projections. Individual
coordinates need not be independent after rotation. -/
noncomputable section
open Real MeasureTheory Filter Finset
open scoped RealInnerProductSpace
namespace TwoPoint.Uniform.Fresnel
variable {n p : ℕ} {B D c a b h U : ℝ} {z : ℂ} {μ : Measure (Col n)}
  {v w : Vec n} {F : Col n → ℂ}
variable {H : Col n → ℂ}

def times (w : Vec n) (F : Col n → ℂ) (X : Col n) := (pick w X:ℂ)*F X

inductive Monomial (F : Col n → ℂ) : ℕ → (Col n → ℂ) → Prop
  | base : Monomial F 0 F
  | step {p : ℕ} {G : Col n → ℂ} {w : Vec n} :
      Monomial F p G → ‖w‖ ≤ 1 → Monomial F (p+1) (times w G)

def Unitary (F : Col n → ℂ) := Continuous F ∧ ∀ X, ‖F X‖ = 1

theorem Monomial.cont (h : Monomial F p H) (hf : Unitary F) : Continuous H := by
  induction h with
  | base => exact hf.1
  | @step p G w _ _ ih => exact (Complex.continuous_ofReal.comp (pick_cont w)).mul ih

theorem pick_add (v w : Vec n) (X : Col n) :
    pick (v+w) X = pick v X+pick w X := inner_add_left _ _ _

theorem pick_exp (ν : EntryLaw B) (v : Vec n) :
    Integrable (fun X => exp (pick v X)) (ν.cols n) ∧
      (∫ X, exp (pick v X) ∂ν.cols n) ≤ exp (4*B^2*‖v‖^2) := by
  have h := linear_mgf ν v.ofLp 1
  have he (X : Col n) : pick v X = ∑ i, v i*X i := by
    rw [pick,EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct,column,mul_comm]
  simp_rw [he]
  simpa only [one_mul,one_pow,mul_one,coord_energy] using h

def moment (B : ℝ) (p : ℕ) := (2:ℝ)^p*exp (4*B^2*(p:ℝ)^2)
theorem moment_pos (B : ℝ) (p : ℕ) : 0 < moment B p := by unfold moment; positivity

theorem Monomial.tilt (h : Monomial F p H) (hf : Unitary F) (ν : EntryLaw B)
    (v : Vec n) (a : ℝ) (ha : ‖v‖+p ≤ a) :
    Integrable (fun X => ‖H X‖*exp (pick v X)) (ν.cols n) ∧
      (∫ X, ‖H X‖*exp (pick v X) ∂ν.cols n) ≤ 2^p*exp (4*B^2*a^2) := by
  induction h generalizing v with
  | base =>
    simp_rw [hf.2,one_mul,pow_zero,one_mul]
    obtain ⟨hi,he⟩ := pick_exp ν v
    refine ⟨hi,he.trans (exp_le_exp.mpr ?_)⟩
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (by simpa using ha) 2)
      (by positivity)
  | @step p G w hg hw ih =>
    push_cast at ha
    obtain ⟨hi,h₁⟩ := ih (v+w) (by linarith [norm_add_le v w])
    obtain ⟨hj,h₂⟩ := ih (v-w) (by linarith [norm_sub_le v w])
    have ht (X : Col n) : ‖times w G X‖*exp (pick v X) ≤
        ‖G X‖*exp (pick (v+w) X)+‖G X‖*exp (pick (v-w) X) := by
      rw [times,norm_mul,Complex.norm_real,Real.norm_eq_abs,pick_add,exp_add,
        show pick (v-w) X = pick v X + -pick w X by unfold pick; rw [inner_sub_left,sub_eq_add_neg],
        exp_add]
      have hh : |pick w X| ≤ exp (pick w X)+exp (-pick w X) := by
        rw [abs_le]
        constructor <;> linarith [add_one_le_exp (pick w X),add_one_le_exp (-pick w X),
          exp_pos (pick w X),exp_pos (-pick w X)]
      linarith [mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ ‖G X‖*exp (pick v X))]
    have hG := (hg.step hw).cont hf
    have hv := pick_cont v
    have hh : Integrable (fun X => ‖times w G X‖*exp (pick v X)) (ν.cols n) :=
      (hi.add hj).mono' (by fun_prop) (Eventually.of_forall fun X => by
        rw [Real.norm_of_nonneg (by positivity)]; exact ht X)
    refine ⟨hh,(integral_mono hh (hi.add hj) ht).trans ?_⟩
    rw [integral_add' hi hj,pow_succ]
    linarith

theorem Monomial.moment_bound (h : Monomial F p H) (hf : Unitary F) (ν : EntryLaw B) :
    Integrable H (ν.cols n) ∧ (∫ X, ‖H X‖ ∂ν.cols n) ≤ moment B p := by
  have hh := h.tilt hf ν 0 p (by simp)
  simp only [pick,inner_zero_left,exp_zero,mul_one] at hh
  exact ⟨(integrable_norm_iff (h.cont hf).aestronglyMeasurable).mp hh.1,hh.2⟩

end TwoPoint.Uniform.Fresnel
