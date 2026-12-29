import TwoPoint.QuadraticIntegral

/-! The Hanson–Wright exponential moment, by induction on dimension. -/
noncomputable section
open MeasureTheory Real Finset
namespace TwoPoint.RealForm
variable {B : ℝ} {n : ℕ} (ν : EntryLaw B)

theorem quad_mgf (A : RealForm n) (ha : Symm A) (h : Contract A (hwRadius B)) :
    (∫ x, exp (quad A x) ∂iid ν (Fin n)) ≤ exp (trace A+hwCost B*weight A) := by
  induction n with
  | zero => simp [quad,rowForm,trace,weight]
  | succ n ih =>
    let k := hwCost B
    let T := update A k
    let d := A 0 0+k*(A 0 0)^2
    let μ := iid ν (Fin n)
    let F := fun z : ℝ × Col n => exp (A 0 0*z.1^2+2*rowForm (first A) z.2*z.1+
      quad (block A) z.2)
    have hk : 0 < k := hwCost_pos _
    have hr := hwRadius_pos B
    have hkr : k*hwRadius B ≤ 1/4 := (hw_small B).le
    have ht : Contract T (hwRadius B) := h.update hr hk (by linarith) ha
    have hs : Symm T := ha.update k
    have hi := quad_integrable ν ht
    rw [split_integral ν ha]
    by_cases hf : Integrable F (ν.μ.prod μ)
    · rw [integral_prod_symm F hf]
      have hb (x : Col n) : (∫ t, F (t,x) ∂ν.μ) ≤ exp d*exp (quad T x) := by
        have hc := ν.hw_coordinate (h.entry hr ha) (rowForm (first A) x)
        unfold F
        simp only
        simp_rw [exp_add (_ + _) (quad (block A) x)]
        rw [integral_mul_const]
        apply (mul_le_mul_of_nonneg_right hc (exp_pos _).le).trans
        rw [← exp_add,← exp_add]
        unfold T d k
        rw [quad_update]
        exact le_of_eq (by ring_nf)
      apply (integral_mono hf.integral_prod_right (hi.const_mul (exp d)) hb).trans
      rw [integral_const_mul]
      apply (mul_le_mul_of_nonneg_left (ih T hs ht) (exp_pos d).le).trans
      rw [← exp_add,exp_le_exp]
      have h₁ := weight_drop hr hk hkr h ha
      have h₂ := trace_update A k
      change d+(trace T+k*weight T) ≤ trace A+k*weight A
      unfold T d
      linarith [mul_le_mul_of_nonneg_left h₁ hk.le]
    · rw [integral_undef hf]
      exact (exp_pos _).le

theorem quad_upper (A : RealForm n) (ha : Symm A) (h : Contract A (hwRadius B)) (u : ℝ) :
    (iid ν (Fin n)).real {x | u ≤ quad A x-trace A} ≤
      exp (hwCost B*weight A-u) := by
  have hi := quad_integrable ν h
  have hm := mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall fun _ => (exp_pos _).le) hi (exp (u+trace A))
  rw [show hwCost B*weight A-u = trace A+hwCost B*weight A-(u+trace A) by ring,
    exp_sub,le_div_iff₀ (exp_pos _),mul_comm]
  apply le_trans _ (hm.trans (quad_mgf ν A ha h))
  exact mul_le_mul_of_nonneg_left (measureReal_mono
    (fun _ hx => exp_le_exp.mpr (le_sub_iff_add_le.mp hx)) (measure_ne_top _ _)) (exp_pos _).le
end TwoPoint.RealForm
